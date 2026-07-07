import { createServer } from 'http';
import { createReadStream, createWriteStream, writeFileSync } from 'fs';
import { mkdir, readFile, readdir, rm, stat, writeFile, copyFile } from 'fs/promises';
import path from 'path';
import { fileURLToPath } from 'url';
import { spawn } from 'child_process';
import { cpus } from 'os';
import { createRequire } from 'module';
import crypto from 'crypto';
import JSZip from 'jszip';
import initSqlJs from 'sql.js';
import { build } from 'vite';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const require = createRequire(import.meta.url);
const sqlJsEntry = require.resolve('sql.js/dist/sql-wasm.js');
const sqlJsDir = path.dirname(sqlJsEntry);

const port = Number(process.env.PORT || 4173);
const rootDir = __dirname;
const distDir = path.join(rootDir, 'dist');
const storageDir = path.join(rootDir, 'storage');
const jobsDir = path.join(storageDir, 'jobs');
const dbPath = path.join(storageDir, 'jobs.sqlite');

// ---------- auto-clear storage config ----------
// Jaga-jaga kalau sinyal cleanup dari browser tidak sampai (tab crash, koneksi putus, dsb):
// job yang sudah selesai/gagal akan tetap disapu otomatis setelah TTL ini walau heartbeat tidak pernah masuk.
const FINISHED_JOB_TTL_MS = Number(process.env.JOB_TTL_MINUTES || 20) * 60 * 1000;
// Upload yang tidak pernah lanjut ke tahap processing (mis. user menutup tab saat upload, tanpa heartbeat) juga disapu.
const ABANDONED_UPLOAD_TTL_MS = Number(process.env.UPLOAD_TTL_MINUTES || 30) * 60 * 1000;
// Selama tab masih terbuka, frontend mengirim heartbeat berkala ke job yang sedang dilihat/diproses.
// Kalau heartbeat berhenti lebih lama dari nilai ini, job dianggap ditinggal (tab ditutup) dan boleh dihapus,
// meski job tersebut belum melewati TTL "hard limit" di atas. Refresh halaman TIDAK memicu ini karena
// heartbeat langsung lanjut lagi begitu halaman baru selesai dimuat.
const TAB_ALIVE_GRACE_MS = Number(process.env.TAB_GRACE_SECONDS || 25) * 1000;
const CLEANUP_INTERVAL_MS = 30 * 1000;

// ---------- kecepatan mode presisi ----------
// Sebelumnya mode presisi memproses 1 segmen per waktu dengan -threads 1 (sengaja dibatasi),
// jadi CPU multi-core hampir tidak terpakai. Sekarang beberapa segmen diproses BERSAMAAN,
// dan tiap proses ffmpeg diberi jatah thread yang wajar supaya total pemakaian CPU tetap
// masuk akal (tidak oversubscribed). Kualitas video TIDAK berubah -crf tetap sama persis;
// yang berubah hanya cara kerja dibagi ke CPU.
const CPU_COUNT = Math.max(1, cpus().length);
// Sisakan sedikit kapasitas CPU untuk server (upload, sqlite, dsb), maksimal 4 segmen paralel
// secara default (bisa dinaikkan lewat env var kalau mesin punya banyak core & RAM/disk kuat).
const PRECISE_CONCURRENCY = Math.max(1, Number(process.env.PRECISE_CONCURRENCY) || Math.min(4, Math.max(1, CPU_COUNT - 1)));
const PRECISE_THREADS_PER_JOB = Math.max(1, Math.floor(CPU_COUNT / PRECISE_CONCURRENCY));
// Preset x264 default tetap 'medium' (sama seperti sebelumnya) supaya hasil identik.
// Bisa dipercepat lagi lewat env var PRECISE_PRESET=faster/veryfast (ukuran file jadi sedikit
// lebih besar di CRF yang sama, tapi kualitas visual pada CRF yang sama praktis tidak berubah).
const PRECISE_PRESET = process.env.PRECISE_PRESET || 'medium';

// ---------- preset kualitas hasil potongan ----------
// Dipakai saat user mengubah kualitas SEMUA bagian hasil potongan sekaligus (lewat POST /api/jobs/:id/quality).
// 'original' tidak me-render ulang sama sekali (cukup salin file master apa adanya, tanpa kehilangan kualitas).
// Preset lain selalu di-render ulang dari file MASTER (hasil potongan pertama kali), bukan dari hasil kualitas
// sebelumnya, supaya kualitas tidak menurun berlapis-lapis setiap kali user gonta-ganti pilihan.
const QUALITY_PRESETS = {
  original: {label: 'Asli', height: null, crf: null},
  high: {label: 'Tinggi (1080p)', height: 1080, crf: 20},
  medium: {label: 'Sedang (720p)', height: 720, crf: 23},
  low: {label: 'Rendah (480p)', height: 480, crf: 28},
};

const MIME_TYPES = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.webp': 'image/webp',
  '.wasm': 'application/wasm',
  '.zip': 'application/zip',
  '.mp4': 'video/mp4',
  '.mov': 'video/quicktime',
  '.mkv': 'video/x-matroska',
  '.webm': 'video/webm',
  '.avi': 'video/x-msvideo',
};

let SQL;
let db;
let queue = [];
let queueRunning = false;

function nowIso(){
  return new Date().toISOString();
}

function safeName(name){
  return path.basename(String(name || 'video'))
    .replace(/[^\w.\-() ]+/g, '_')
    .trim() || 'video';
}

function jobPath(jobId){
  return path.join(jobsDir, jobId);
}

function jobSourcePath(jobId, filename){
  return path.join(jobPath(jobId), 'source' + (path.extname(filename || '.mp4') || '.mp4'));
}

function jobOutputDir(jobId){
  return path.join(jobPath(jobId), 'segments');
}

// Folder terpisah untuk menampung hasil re-encode kualitas terkini. jobOutputDir() di atas selalu berisi
// file MASTER (hasil potongan pertama kali) yang tidak pernah ditimpa lagi, supaya ganti kualitas berkali-kali
// tidak membuat video makin buruk karena di-render ulang dari file yang sudah terkompresi sebelumnya.
function jobQualityDir(jobId){
  return path.join(jobPath(jobId), 'quality_output');
}

function jobZipPath(jobId){
  return path.join(jobPath(jobId), 'segments.zip');
}

async function ensureDirs(){
  await mkdir(storageDir, {recursive: true});
  await mkdir(jobsDir, {recursive: true});
}

async function saveDatabase(){
  const data = db.export();
  writeFileSync(dbPath, Buffer.from(data));
}

async function initDatabase(){
  await ensureDirs();
  SQL = await initSqlJs({
    locateFile: file => path.join(sqlJsDir, file),
  });

  if(await exists(dbPath)){
    const bytes = await readFile(dbPath);
    db = new SQL.Database(new Uint8Array(bytes));
  } else {
    db = new SQL.Database();
  }

  db.exec(`
    CREATE TABLE IF NOT EXISTS jobs (
      id TEXT PRIMARY KEY,
      filename TEXT NOT NULL,
      source_ext TEXT NOT NULL,
      mode TEXT NOT NULL,
      segment_seconds INTEGER NOT NULL,
      split_points TEXT NOT NULL DEFAULT '',
      status TEXT NOT NULL,
      stage TEXT NOT NULL,
      progress REAL NOT NULL DEFAULT 0,
      message TEXT NOT NULL DEFAULT '',
      source_path TEXT NOT NULL DEFAULT '',
      output_dir TEXT NOT NULL DEFAULT '',
      zip_path TEXT NOT NULL DEFAULT '',
      duration_seconds REAL NOT NULL DEFAULT 0,
      segment_count INTEGER NOT NULL DEFAULT 0,
      error TEXT NOT NULL DEFAULT '',
      quality TEXT NOT NULL DEFAULT 'original',
      created_at TEXT NOT NULL,
      updated_at TEXT NOT NULL
    );

    CREATE TABLE IF NOT EXISTS segments (
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      job_id TEXT NOT NULL,
      segment_index INTEGER NOT NULL,
      filename TEXT NOT NULL,
      file_path TEXT NOT NULL,
      size INTEGER NOT NULL,
      start_seconds REAL NOT NULL,
      end_seconds REAL NOT NULL,
      quality TEXT NOT NULL DEFAULT 'original',
      created_at TEXT NOT NULL,
      FOREIGN KEY(job_id) REFERENCES jobs(id)
    );
  `);

  // Migrasi ringan: kolom last_seen_at dipakai untuk mekanisme heartbeat (deteksi tab masih terbuka atau sudah ditutup).
  // Dibungkus try/catch karena SQLite melempar error kalau kolomnya sudah ada di database lama.
  try {
    db.exec(`ALTER TABLE jobs ADD COLUMN last_seen_at TEXT NOT NULL DEFAULT '';`);
  } catch (_err) {
    // kolom sudah ada, abaikan
  }

  // Migrasi ringan: kolom quality dipakai untuk fitur "ubah kualitas semua bagian sekaligus".
  try {
    db.exec(`ALTER TABLE jobs ADD COLUMN quality TEXT NOT NULL DEFAULT 'original';`);
  } catch (_err) {
    // kolom sudah ada, abaikan
  }
  try {
    db.exec(`ALTER TABLE segments ADD COLUMN quality TEXT NOT NULL DEFAULT 'original';`);
  } catch (_err) {
    // kolom sudah ada, abaikan
  }

  // Migrasi ringan: kolom split_points dipakai untuk fitur "tentukan sendiri titik potong"
  // (menyimpan array detik titik potong kustom sebagai JSON, kosong berarti mode otomatis).
  try {
    db.exec(`ALTER TABLE jobs ADD COLUMN split_points TEXT NOT NULL DEFAULT '';`);
  } catch (_err) {
    // kolom sudah ada, abaikan
  }

  await saveDatabase();
}

async function exists(filePath){
  try {
    await stat(filePath);
    return true;
  } catch {
    return false;
  }
}

function runStatement(sql, params = []){
  const stmt = db.prepare(sql);
  try {
    stmt.bind(params);
    while(stmt.step()){}
  } finally {
    stmt.free();
  }
}

function allRows(sql, params = []){
  const stmt = db.prepare(sql);
  const rows = [];
  try {
    stmt.bind(params);
    while(stmt.step()){
      rows.push(stmt.getAsObject());
    }
  } finally {
    stmt.free();
  }
  return rows;
}

function oneRow(sql, params = []){
  return allRows(sql, params)[0] || null;
}

async function dbExec(sql, params = []){
  runStatement(sql, params);
  await saveDatabase();
}

async function dbAll(sql, params = []){
  return allRows(sql, params);
}

async function dbOne(sql, params = []){
  return oneRow(sql, params);
}

async function removeDir(dirPath){
  if(await exists(dirPath)){
    await rm(dirPath, {recursive: true, force: true});
  }
}

function json(res, status, payload){
  const body = JSON.stringify(payload);
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Content-Length': Buffer.byteLength(body),
    'Cache-Control': 'no-store',
    'Cross-Origin-Opener-Policy': 'same-origin',
    'Cross-Origin-Embedder-Policy': 'require-corp',
  });
  res.end(body);
}

function text(res, status, body){
  res.writeHead(status, {
    'Content-Type': 'text/plain; charset=utf-8',
    'Content-Length': Buffer.byteLength(body),
    'Cross-Origin-Opener-Policy': 'same-origin',
    'Cross-Origin-Embedder-Policy': 'require-corp',
  });
  res.end(body);
}

async function sendFile(res, filePath, fileName, download = false, method = 'GET'){
  const ext = path.extname(filePath).toLowerCase();
  const headers = {
    'Content-Type': MIME_TYPES[ext] || 'application/octet-stream',
    'Cache-Control': 'no-store',
    'Cross-Origin-Opener-Policy': 'same-origin',
    'Cross-Origin-Embedder-Policy': 'require-corp',
  };
  if(download){
    headers['Content-Disposition'] = `attachment; filename="${fileName || path.basename(filePath)}"`;
  }
  try {
    const fileStats = await stat(filePath);
    headers['Content-Length'] = fileStats.size;
  } catch (_err) {
    // biarkan tanpa Content-Length kalau stat gagal, browser masih bisa memuat via streaming
  }
  res.writeHead(200, headers);
  if(method === 'HEAD'){
    res.end();
    return;
  }
  createReadStream(filePath).pipe(res);
}

async function readJson(req){
  const chunks = [];
  for await (const chunk of req){
    chunks.push(chunk);
  }
  const body = Buffer.concat(chunks).toString('utf8');
  return body ? JSON.parse(body) : {};
}

function spawnProcess(command, args, {cwd, onProgress} = {}){
  return new Promise((resolve, reject) => {
    const proc = spawn(command, args, {
      cwd,
      windowsHide: true,
      stdio: ['ignore', 'pipe', 'pipe'],
    });

    let stderr = '';
    let progressBuffer = '';

    proc.stdout.setEncoding('utf8');
    proc.stderr.setEncoding('utf8');

    proc.stdout.on('data', chunk => {
      progressBuffer += chunk;
      let newlineIndex = progressBuffer.indexOf('\n');
      while(newlineIndex !== -1){
        const line = progressBuffer.slice(0, newlineIndex).trim();
        progressBuffer = progressBuffer.slice(newlineIndex + 1);
        if(line){
          const [key, rawValue = ''] = line.split('=', 2);
          if((key === 'out_time_ms' || key === 'out_time_us') && onProgress){
            const microseconds = Number(rawValue);
            if(Number.isFinite(microseconds)){
              onProgress(microseconds / 1000000);
            }
          }
        }
        newlineIndex = progressBuffer.indexOf('\n');
      }
    });

    proc.stderr.on('data', chunk => {
      stderr += chunk;
    });

    proc.on('error', reject);
    proc.on('close', code => {
      if(code === 0){
        resolve();
      } else {
        reject(new Error(stderr.trim() || `Command failed with exit code ${code}`));
      }
    });
  });
}

async function probeDuration(filePath){
  const proc = spawn('ffprobe', [
    '-v', 'error',
    '-show_entries', 'format=duration',
    '-of', 'json',
    filePath,
  ], {windowsHide: true, stdio: ['ignore', 'pipe', 'pipe']});

  let stdout = '';
  let stderr = '';
  proc.stdout.setEncoding('utf8');
  proc.stderr.setEncoding('utf8');
  proc.stdout.on('data', chunk => { stdout += chunk; });
  proc.stderr.on('data', chunk => { stderr += chunk; });

  const code = await new Promise((resolve, reject) => {
    proc.on('error', reject);
    proc.on('close', resolve);
  });

  if(code !== 0){
    throw new Error(stderr.trim() || 'Gagal membaca durasi video.');
  }

  const parsed = JSON.parse(stdout);
  const duration = Number(parsed?.format?.duration);
  if(!Number.isFinite(duration) || duration <= 0){
    throw new Error('Durasi video tidak valid.');
  }
  return duration;
}

async function updateJob(jobId, fields){
  const keys = Object.keys(fields);
  if(!keys.length) return;
  const assignments = keys.map(key => `${key} = ?`).join(', ');
  const values = keys.map(key => fields[key]);
  values.push(nowIso(), jobId);
  runStatement(`UPDATE jobs SET ${assignments}, updated_at = ? WHERE id = ?`, values);
  await saveDatabase();
}

async function loadJob(jobId){
  return dbOne(`SELECT * FROM jobs WHERE id = ?`, [jobId]);
}

async function loadSegments(jobId){
  return dbAll(`SELECT * FROM segments WHERE job_id = ? ORDER BY segment_index ASC`, [jobId]);
}

function serializeJob(job, segments = []){
  if(!job) return null;
  const jobQuality = job.quality || 'original';
  return {
    id: job.id,
    filename: job.filename,
    mode: job.mode,
    segmentSeconds: Number(job.segment_seconds),
    splitPoints: (() => {
      try {
        const parsed = job.split_points ? JSON.parse(job.split_points) : [];
        return Array.isArray(parsed) ? parsed : [];
      } catch (_err) {
        return [];
      }
    })(),
    status: job.status,
    stage: job.stage,
    progress: Number(job.progress),
    message: job.message,
    duration: Number(job.duration_seconds),
    segmentCount: Number(job.segment_count),
    error: job.error || '',
    quality: jobQuality,
    qualityLabel: (QUALITY_PRESETS[jobQuality] || QUALITY_PRESETS.original).label,
    createdAt: job.created_at,
    updatedAt: job.updated_at,
    downloadZipUrl: `/api/jobs/${job.id}/download.zip`,
    segments: segments.map(seg => {
      const segQuality = seg.quality || 'original';
      return {
        index: Number(seg.segment_index),
        name: seg.filename,
        size: Number(seg.size),
        start: Number(seg.start_seconds),
        end: Number(seg.end_seconds),
        quality: segQuality,
        qualityLabel: (QUALITY_PRESETS[segQuality] || QUALITY_PRESETS.original).label,
        url: `/api/jobs/${job.id}/segments/${encodeURIComponent(seg.filename)}`,
      };
    }),
  };
}

async function createJob(record){
  const job = {
    id: crypto.randomUUID(),
    filename: safeName(record.filename),
    source_ext: (path.extname(record.filename || '') || '.mp4').replace('.', '').toLowerCase() || 'mp4',
    mode: record.mode === 'precise' ? 'precise' : 'fast',
    segment_seconds: Number(record.segmentSeconds) || 0,
    split_points: JSON.stringify(
      Array.isArray(record.splitPoints)
        ? record.splitPoints.map(Number).filter(n => Number.isFinite(n) && n > 0)
        : []
    ),
    status: 'waiting_upload',
    stage: 'Menunggu file diunggah',
    progress: 0,
    message: '',
    source_path: '',
    output_dir: '',
    zip_path: '',
    duration_seconds: 0,
    segment_count: 0,
    error: '',
    created_at: nowIso(),
    updated_at: nowIso(),
    last_seen_at: nowIso(),
  };

  const dir = jobPath(job.id);
  await mkdir(dir, {recursive: true});
  await mkdir(jobOutputDir(job.id), {recursive: true});

  runStatement(`
    INSERT INTO jobs (
      id, filename, source_ext, mode, segment_seconds, split_points, status, stage, progress, message,
      source_path, output_dir, zip_path, duration_seconds, segment_count, error, created_at, updated_at, last_seen_at
    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
  `, [
    job.id,
    job.filename,
    job.source_ext,
    job.mode,
    job.segment_seconds,
    job.split_points,
    job.status,
    job.stage,
    job.progress,
    job.message,
    job.source_path,
    job.output_dir,
    job.zip_path,
    job.duration_seconds,
    job.segment_count,
    job.error,
    job.created_at,
    job.updated_at,
    job.last_seen_at,
  ]);
  await saveDatabase();
  return job;
}

async function receiveUpload(req, res, jobId){
  const job = await loadJob(jobId);
  if(!job){
    text(res, 404, 'Job tidak ditemukan.');
    return;
  }
  if(job.status !== 'waiting_upload'){
    text(res, 409, 'Job sudah pernah diupload.');
    return;
  }

  const outputDir = jobOutputDir(jobId);
  const sourcePath = jobSourcePath(jobId, job.filename);
  await mkdir(outputDir, {recursive: true});

  const writer = createWriteStream(sourcePath);
  let receivedBytes = 0;

  await new Promise((resolve, reject) => {
    req.on('data', chunk => {
      receivedBytes += chunk.length;
    });
    req.on('error', reject);
    writer.on('error', reject);
    writer.on('finish', resolve);
    req.pipe(writer);
  });

  await updateJob(jobId, {
    status: 'queued',
    stage: 'Menunggu diproses server',
    progress: 0,
    source_path: sourcePath,
    output_dir: outputDir,
    message: `Upload selesai (${Math.round(receivedBytes / 1024 / 1024)} MB).`,
  });

  enqueueJob(jobId);
  json(res, 202, {ok: true, jobId});
}

function enqueueJob(jobId){
  queue.push(jobId);
  void drainQueue();
}

async function drainQueue(){
  if(queueRunning) return;
  queueRunning = true;
  try {
    while(queue.length){
      const jobId = queue.shift();
      try {
        await processJob(jobId);
      } catch (err) {
        console.error('Job failed:', jobId, err);
      }
    }
  } finally {
    queueRunning = false;
  }
}

async function processJob(jobId){
  const job = await loadJob(jobId);
  if(!job || !job.source_path || !(await exists(job.source_path))){
    await updateJob(jobId, {
      status: 'failed',
      stage: 'File sumber tidak ditemukan',
      progress: 0,
      error: 'File sumber tidak ditemukan.',
    });
    return;
  }

  try {
    activeProcessingJobs.add(jobId);
    await runJobPipeline(jobId, job);
  } catch (err) {
    console.error('Job failed:', jobId, err);
    await updateJob(jobId, {
      status: 'failed',
      stage: 'Gagal memotong video',
      error: describeFfmpegError(err),
    }).catch(updateErr => {
      console.error('Failed to persist job failure:', jobId, updateErr);
    });
  } finally {
    activeProcessingJobs.delete(jobId);
  }
}

function describeFfmpegError(err){
  const message = String(err && err.message ? err.message : err || '').trim();
  if(!message){
    return 'Terjadi kesalahan tak dikenal saat memproses video di server.';
  }
  // Ambil baris stderr ffmpeg yang paling relevan (biasanya baris terakhir berisi alasan asli)
  const lines = message.split('\n').map(l => l.trim()).filter(Boolean);
  const relevant = lines[lines.length - 1] || message;

  if(/no such file|not found/i.test(relevant)){
    return 'File sumber tidak ditemukan atau rusak saat diproses.';
  }
  if(/invalid data|moov atom not found|could not find codec|unsupported/i.test(relevant)){
    return 'Format atau codec video tidak didukung / file kemungkinan rusak.';
  }
  if(/permission denied/i.test(relevant)){
    return 'Server tidak memiliki izin menulis file hasil potongan.';
  }
  if(/no space left/i.test(relevant)){
    return 'Ruang penyimpanan server penuh, tidak bisa menulis hasil potongan.';
  }
  return `ffmpeg gagal memproses video: ${relevant}`;
}

async function runJobPipeline(jobId, job){
  const sourcePath = job.source_path;
  const outputDir = job.output_dir || jobOutputDir(jobId);
  await mkdir(outputDir, {recursive: true});
  await updateJob(jobId, {
    status: 'processing',
    stage: 'Membaca metadata video',
    progress: 0,
    error: '',
  });

  const duration = await probeDuration(sourcePath);

  // Titik potong kustom (kalau ada): array detik yang disimpan sebagai JSON saat job dibuat.
  // Dibersihkan dulu (angka valid, di dalam rentang durasi, terurut) sebelum dipakai.
  let customSplitPoints = [];
  try {
    const parsed = job.split_points ? JSON.parse(job.split_points) : [];
    customSplitPoints = Array.isArray(parsed) ? parsed : [];
  } catch (_err) {
    customSplitPoints = [];
  }
  customSplitPoints = customSplitPoints
    .map(Number)
    .filter(n => Number.isFinite(n) && n > 0 && n < duration)
    .sort((a, b) => a - b);
  const useCustomSplit = customSplitPoints.length > 0;

  // segmentSeconds tetap dihitung untuk mode otomatis (dan sebagai fallback bila titik
  // kustom ternyata kosong/tidak valid setelah dibersihkan terhadap durasi asli).
  const segmentSeconds = Math.max(1, Number(job.segment_seconds) || 1);

  // "ranges" adalah daftar rentang {start, end} tiap bagian, dihitung dari titik potong
  // kustom kalau tersedia, kalau tidak dari panjang tiap bagian yang tetap (mode otomatis).
  const ranges = useCustomSplit
    ? (() => {
        const bounds = [0, ...customSplitPoints, duration];
        const out = [];
        for(let i = 0; i < bounds.length - 1; i += 1){
          if(bounds[i + 1] - bounds[i] > 0.05){
            out.push({start: bounds[i], end: bounds[i + 1]});
          }
        }
        return out;
      })()
    : (() => {
        const count = Math.max(1, Math.ceil(duration / segmentSeconds));
        const out = [];
        for(let i = 0; i < count; i += 1){
          out.push({start: i * segmentSeconds, end: Math.min((i + 1) * segmentSeconds, duration)});
        }
        return out;
      })();

  if(ranges.length === 0){
    // Jaga-jaga: kalau semua titik potong ternyata tidak valid setelah dibersihkan,
    // perlakukan sebagai satu bagian utuh alih-alih gagal total.
    ranges.push({start: 0, end: duration});
  }
  const segmentCount = ranges.length;
  const sourceExt = (job.source_ext || 'mp4').toLowerCase();
  const outputExt = job.mode === 'precise' ? 'mp4' : sourceExt;

  await updateJob(jobId, {
    duration_seconds: duration,
    segment_count: segmentCount,
  });

  await removeDir(outputDir);
  await mkdir(outputDir, {recursive: true});

  const segmentRows = [];

  if(job.mode === 'fast'){
    await updateJob(jobId, {
      stage: 'Memotong video secara cepat',
      message: 'Server memproses video tanpa render ulang.',
    });

    const outPattern = path.join(outputDir, `part_%03d.${outputExt}`);
    const segmentTimingArgs = useCustomSplit
      ? ['-segment_times', customSplitPoints.join(',')]
      : ['-segment_time', String(segmentSeconds)];
    let lastProgressUpdate = 0;
    await spawnProcess('ffmpeg', [
      '-y',
      '-hide_banner',
      '-loglevel', 'error',
      '-progress', 'pipe:1',
      '-nostats',
      '-i', sourcePath,
      '-map', '0',
      '-f', 'segment',
      ...segmentTimingArgs,
      '-reset_timestamps', '1',
      '-c', 'copy',
      outPattern,
    ], {
      cwd: outputDir,
      onProgress: outSeconds => {
        const now = Date.now();
        if(now - lastProgressUpdate < 400){
          return;
        }
        lastProgressUpdate = now;
        const progress = Math.min(1, outSeconds / duration);
        void updateJob(jobId, {
          progress,
          stage: 'Memotong video secara cepat',
          message: `Progress ${Math.round(progress * 100)}%`,
        });
      },
    });
  } else {
    await updateJob(jobId, {
      stage: 'Memproses video secara optimal',
      message: `Mode optimal aktif. Memproses hingga ${Math.min(PRECISE_CONCURRENCY, segmentCount)} segmen sekaligus secara paralel.`,
    });

    // Detik yang sudah selesai diproses per segmen, dipakai untuk menghitung progress gabungan
    // karena sekarang beberapa segmen berjalan bersamaan (bukan satu-satu berurutan lagi).
    const segmentDone = new Array(segmentCount).fill(0);
    let lastProgressUpdate = 0;

    const reportProgress = ()=>{
      const now = Date.now();
      if(now - lastProgressUpdate < 400) return;
      lastProgressUpdate = now;
      const doneSeconds = segmentDone.reduce((a, b) => a + b, 0);
      const progress = Math.min(1, doneSeconds / duration);
      void updateJob(jobId, {
        progress,
        stage: 'Memproses video secara optimal',
        message: `Progress ${Math.round(progress * 100)}% • ${Math.min(PRECISE_CONCURRENCY, segmentCount)} segmen paralel`,
      });
    };

    const processSegment = async (index)=>{
      const {start, end} = ranges[index];
      const durationForSegment = end - start;
      const outputName = `part_${String(index + 1).padStart(3, '0')}.mp4`;
      const outputPath = path.join(outputDir, outputName);

      await spawnProcess('ffmpeg', [
        '-y',
        '-hide_banner',
        '-loglevel', 'error',
        '-progress', 'pipe:1',
        '-nostats',
        '-ss', String(start),
        '-t', String(durationForSegment),
        '-i', sourcePath,
        '-map', '0:v:0',
        '-map', '0:a?',
        '-map_metadata', '-1',
        '-map_chapters', '-1',
        '-sn',
        '-dn',
        '-c:v', 'libx264',
        '-preset', PRECISE_PRESET,
        '-crf', '22',
        '-threads', String(PRECISE_THREADS_PER_JOB),
        '-pix_fmt', 'yuv420p',
        '-c:a', 'aac',
        '-movflags', '+faststart',
        outputPath,
      ], {
        onProgress: outSeconds => {
          segmentDone[index] = Math.min(outSeconds, durationForSegment);
          reportProgress();
        },
      });

      segmentDone[index] = durationForSegment;
      reportProgress();
    };

    // Worker pool sederhana: sejumlah "pekerja" narik nomor segmen berikutnya dari antrean
    // sampai habis, jadi selalu ada PRECISE_CONCURRENCY proses ffmpeg berjalan bersamaan
    // (bukan menunggu satu proses selesai baru mulai yang berikutnya).
    let nextIndex = 0;
    async function worker(){
      while(nextIndex < segmentCount){
        const current = nextIndex;
        nextIndex += 1;
        await processSegment(current);
      }
    }
    const workerCount = Math.min(PRECISE_CONCURRENCY, segmentCount);
    await Promise.all(Array.from({length: workerCount}, () => worker()));
  }

  const files = (await readdir(outputDir, {withFileTypes: true}))
    .filter(entry => entry.isFile() && entry.name.startsWith('part_'))
    .sort((a, b) => a.name.localeCompare(b.name));

  await dbExec('DELETE FROM segments WHERE job_id = ?', [jobId]);

  for(let i = 0; i < files.length; i += 1){
    const fileName = files[i].name;
    const filePath = path.join(outputDir, fileName);
    const fileStats = await stat(filePath);
    const start = ranges[i] ? ranges[i].start : i * segmentSeconds;
    const end = ranges[i] ? ranges[i].end : Math.min((i + 1) * segmentSeconds, duration);

    runStatement(`
      INSERT INTO segments (
        job_id, segment_index, filename, file_path, size, start_seconds, end_seconds, created_at
      ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
    `, [
      jobId,
      i + 1,
      fileName,
      filePath,
      fileStats.size,
      start,
      end,
      nowIso(),
    ]);

    segmentRows.push({
      segment_index: i + 1,
      filename: fileName,
      file_path: filePath,
      size: fileStats.size,
      start_seconds: start,
      end_seconds: end,
    });
  }
  await saveDatabase();

  await updateJob(jobId, {
    status: 'completed',
    stage: 'Selesai',
    progress: 1,
    message: 'Video berhasil diproses.',
    zip_path: '',
    error: '',
    quality: 'original',
  });
}

async function buildZip(jobId){
  const job = await loadJob(jobId);
  if(!job) throw new Error('Job tidak ditemukan.');
  const segments = await loadSegments(jobId);
  if(!segments.length) throw new Error('Belum ada hasil potongan.');

  const zipPath = jobZipPath(jobId);
  if(await exists(zipPath)){
    return zipPath;
  }

  const zip = new JSZip();
  for(const segment of segments){
    const data = await readFile(segment.file_path);
    zip.file(segment.filename, data);
  }

  const buffer = await zip.generateAsync({type: 'nodebuffer', compression: 'DEFLATE'});
  await writeFile(zipPath, buffer);
  await updateJob(jobId, {zip_path: zipPath});
  return zipPath;
}

// Mengubah kualitas SEMUA bagian hasil potongan sekaligus. Selalu me-render ulang dari file MASTER
// (folder jobOutputDir, hasil potongan pertama kali) supaya kualitas tidak menurun berlapis-lapis
// setiap kali user gonta-ganti pilihan kualitas. Untuk kualitas 'original', file master cukup disalin
// apa adanya (tanpa render ulang, tanpa kehilangan kualitas).
async function applyQuality(jobId, qualityKey){
  const preset = QUALITY_PRESETS[qualityKey];
  if(!preset) throw new Error('Kualitas tidak dikenal.');

  const job = await loadJob(jobId);
  if(!job) throw new Error('Job tidak ditemukan.');

  const masterDir = job.output_dir || jobOutputDir(jobId);
  const masterFiles = (await readdir(masterDir, {withFileTypes: true}))
    .filter(entry => entry.isFile() && entry.name.startsWith('part_'))
    .sort((a, b) => a.name.localeCompare(b.name));
  if(!masterFiles.length){
    throw new Error('Bagian hasil potongan tidak ditemukan di server.');
  }

  activeProcessingJobs.add(jobId);
  try {
    await updateJob(jobId, {
      status: 'processing',
      stage: `Mengubah kualitas ke ${preset.label}`,
      progress: 0,
      message: 'Menyiapkan ulang seluruh bagian video...',
      error: '',
    });

    const qualityDir = jobQualityDir(jobId);
    await removeDir(qualityDir);
    await mkdir(qualityDir, {recursive: true});

    const total = masterFiles.length;
    let doneCount = 0;
    let lastProgressUpdate = 0;
    const reportProgress = ()=>{
      const now = Date.now();
      if(now - lastProgressUpdate < 400 && doneCount < total) return;
      lastProgressUpdate = now;
      const progress = Math.min(1, doneCount / total);
      void updateJob(jobId, {
        progress,
        stage: `Mengubah kualitas ke ${preset.label}`,
        message: `Memproses ${doneCount}/${total} bagian...`,
      });
    };

    const processOne = async (entry)=>{
      const srcPath = path.join(masterDir, entry.name);
      const destExt = qualityKey === 'original' ? path.extname(entry.name) : '.mp4';
      const destName = path.basename(entry.name, path.extname(entry.name)) + destExt;
      const destPath = path.join(qualityDir, destName);

      if(qualityKey === 'original'){
        await copyFile(srcPath, destPath);
      } else {
        await spawnProcess('ffmpeg', [
          '-y',
          '-hide_banner',
          '-loglevel', 'error',
          '-i', srcPath,
          '-map', '0:v:0',
          '-map', '0:a?',
          '-vf', `scale=-2:min(${preset.height}\\,ih)`,
          '-c:v', 'libx264',
          '-preset', PRECISE_PRESET,
          '-crf', String(preset.crf),
          '-pix_fmt', 'yuv420p',
          '-c:a', 'aac',
          '-movflags', '+faststart',
          destPath,
        ], {cwd: qualityDir});
      }
      doneCount += 1;
      reportProgress();
    };

    let nextIndex = 0;
    async function worker(){
      while(nextIndex < masterFiles.length){
        const current = masterFiles[nextIndex];
        nextIndex += 1;
        await processOne(current);
      }
    }
    const workerCount = Math.max(1, Math.min(PRECISE_CONCURRENCY, total));
    await Promise.all(Array.from({length: workerCount}, () => worker()));

    // Cocokkan file hasil kualitas baru dengan baris segments (urutan sudah sama-sama terurut nama).
    const segmentRows = await loadSegments(jobId);
    const newFiles = (await readdir(qualityDir, {withFileTypes: true}))
      .filter(entry => entry.isFile())
      .sort((a, b) => a.name.localeCompare(b.name));

    for(let i = 0; i < segmentRows.length && i < newFiles.length; i += 1){
      const seg = segmentRows[i];
      const newPath = path.join(qualityDir, newFiles[i].name);
      const fileStats = await stat(newPath);
      runStatement(`
        UPDATE segments SET filename = ?, file_path = ?, size = ?, quality = ? WHERE id = ?
      `, [newFiles[i].name, newPath, fileStats.size, qualityKey, seg.id]);
    }
    await saveDatabase();

    // Isi zip lama sudah tidak berlaku (video berubah) -> hapus supaya diregenerasi saat diminta lagi.
    const zipPath = jobZipPath(jobId);
    if(await exists(zipPath)){
      await rm(zipPath, {force: true});
    }

    await updateJob(jobId, {
      status: 'completed',
      stage: 'Selesai',
      progress: 1,
      message: `Kualitas berhasil diubah ke ${preset.label}.`,
      quality: qualityKey,
      zip_path: '',
      error: '',
    });
  } catch (err) {
    await updateJob(jobId, {
      status: 'failed',
      stage: 'Gagal mengubah kualitas video',
      error: describeFfmpegError(err),
    }).catch(updateErr => {
      console.error('Failed to persist quality failure:', jobId, updateErr);
    });
    throw err;
  } finally {
    activeProcessingJobs.delete(jobId);
  }
}

// ---------- auto-clear storage ----------

// Set job yang sedang aktif diproses ffmpeg, supaya tidak pernah terhapus di tengah jalan.
const activeProcessingJobs = new Set();

async function deleteJobRecord(jobId, {force = false} = {}){
  const job = await loadJob(jobId);
  if(!job){
    return {deleted: false, reason: 'not_found'};
  }
  if(!force && (job.status === 'processing' || activeProcessingJobs.has(jobId))){
    // Jangan hapus job yang masih diproses ffmpeg, biarkan selesai/gagal dulu.
    return {deleted: false, reason: 'in_progress'};
  }

  await removeDir(jobPath(jobId));
  runStatement('DELETE FROM segments WHERE job_id = ?', [jobId]);
  runStatement('DELETE FROM jobs WHERE id = ?', [jobId]);
  await saveDatabase();
  return {deleted: true};
}

async function touchHeartbeat(jobId){
  const job = await loadJob(jobId);
  if(!job){
    return {ok: false};
  }
  await updateJob(jobId, {last_seen_at: nowIso()});
  return {ok: true};
}

async function cleanupStorage(){
  try {
    await ensureDirs();
    const now = Date.now();

    const jobs = await dbAll('SELECT id, status, updated_at, created_at, last_seen_at FROM jobs');
    const knownIds = new Set(jobs.map(j => j.id));

    for(const job of jobs){
      if(activeProcessingJobs.has(job.id) || job.status === 'processing'){
        // Tidak pernah menghapus job yang sedang aktif diproses ffmpeg, apapun status heartbeat-nya.
        continue;
      }

      const isFinished = job.status === 'completed' || job.status === 'failed';
      const isAbandonedUpload = job.status === 'waiting_upload' || job.status === 'queued';
      if(!isFinished && !isAbandonedUpload){
        continue;
      }

      const hasHeartbeat = Boolean(job.last_seen_at);
      const referenceTime = hasHeartbeat
        ? new Date(job.last_seen_at).getTime()
        : new Date(job.updated_at || job.created_at).getTime();

      // Kalau tab masih aktif, heartbeat terus memperbarui referenceTime -> grace period pendek (tab tertutup = cepat disapu).
      // Kalau tidak pernah ada heartbeat sama sekali (mis. klien lama / JS gagal), pakai TTL keras sebagai jaring pengaman.
      const graceMs = hasHeartbeat
        ? TAB_ALIVE_GRACE_MS
        : (isFinished ? FINISHED_JOB_TTL_MS : ABANDONED_UPLOAD_TTL_MS);

      if(now - referenceTime > graceMs){
        await deleteJobRecord(job.id, {force: true});
      }
    }

    // Sapu folder yatim di storage/jobs yang tidak lagi tercatat di database
    // (misalnya sisa dari proses yang mati sebelum sempat tercatat).
    if(await exists(jobsDir)){
      const entries = await readdir(jobsDir, {withFileTypes: true});
      for(const entry of entries){
        if(!entry.isDirectory()) continue;
        if(knownIds.has(entry.name)) continue;
        if(activeProcessingJobs.has(entry.name)) continue;
        await removeDir(path.join(jobsDir, entry.name));
      }
    }
  } catch (err) {
    console.error('Auto-clear storage gagal:', err);
  }
}

async function handleJobRequest(req, res, jobId, tailSegments){
  const job = await loadJob(jobId);
  if(!job){
    json(res, 404, {error: 'Job tidak ditemukan.'});
    return;
  }

  if(tailSegments.length === 0){
    const segments = await loadSegments(jobId);
    json(res, 200, serializeJob(job, segments));
    return;
  }

  if(tailSegments[0] === 'source'){
    if(job.source_path && await exists(job.source_path)){
      await sendFile(res, job.source_path, job.filename, false, req.method);
      return;
    }
    json(res, 404, {error: 'File sumber tidak ditemukan.'});
    return;
  }

  if(tailSegments[0] === 'download.zip'){
    if(job.status !== 'completed'){
      json(res, 409, {error: 'Job belum selesai.'});
      return;
    }
    const zipPath = await buildZip(jobId);
    await sendFile(res, zipPath, `${safeName(job.filename).replace(/\.[^.]+$/, '')}_segments.zip`, true, req.method);
    return;
  }

  if(tailSegments[0] === 'segments' && tailSegments[1]){
    const fileName = decodeURIComponent(tailSegments[1]);
    const segments = await loadSegments(jobId);
    const segment = segments.find(item => item.filename === fileName);
    if(!segment || !(await exists(segment.file_path))){
      json(res, 404, {error: 'Segmen tidak ditemukan.'});
      return;
    }
    await sendFile(res, segment.file_path, segment.filename, false, req.method);
    return;
  }

  json(res, 404, {error: 'Rute tidak ditemukan.'});
}

async function serveStatic(req, res, pathname){
  const requestPath = pathname === '/' ? '/index.html' : pathname;
  const safePath = path.normalize(requestPath).replace(/^(\.\.[/\\])+/, '');
  const filePath = path.join(distDir, safePath);

  try {
    const fileStats = await stat(filePath);
    if(fileStats.isDirectory()){
      const indexPath = path.join(filePath, 'index.html');
      if(await exists(indexPath)){
        await sendFile(res, indexPath, undefined, false, req.method);
        return;
      }
    } else {
      await sendFile(res, filePath, undefined, false, req.method);
      return;
    }
  } catch {
    const indexPath = path.join(distDir, 'index.html');
    if(await exists(indexPath)){
      await sendFile(res, indexPath, undefined, false, req.method);
      return;
    }
  }

  text(res, 404, 'Not found');
}

async function ensureFrontend(){
  await build({
    logLevel: 'info',
    clearScreen: false,
  });
}

async function route(req, res){
  const url = new URL(req.url, `http://${req.headers.host || 'localhost'}`);
  const {pathname} = url;

  if(req.method === 'GET' && pathname === '/api/health'){
    json(res, 200, {ok: true});
    return;
  }

  if(req.method === 'POST' && pathname === '/api/jobs'){
    try {
      const payload = await readJson(req);
      const hasCustomSplit = Array.isArray(payload.splitPoints) && payload.splitPoints.length > 0;
      if(!payload.filename || (!payload.segmentSeconds && !hasCustomSplit)){
        json(res, 400, {error: 'filename wajib diisi, beserta segmentSeconds atau splitPoints.'});
        return;
      }

      const job = await createJob(payload);
      json(res, 201, {
        jobId: job.id,
        uploadUrl: `/api/jobs/${job.id}/source`,
      });
    } catch (error) {
      json(res, 400, {error: error.message || 'Payload tidak valid.'});
    }
    return;
  }

  if(req.method === 'PUT' && pathname.startsWith('/api/jobs/') && pathname.endsWith('/source')){
    const parts = pathname.split('/').filter(Boolean);
    const jobId = parts[2];
    await receiveUpload(req, res, jobId);
    return;
  }

  if((req.method === 'GET' || req.method === 'HEAD') && pathname.startsWith('/api/jobs/')){
    const parts = pathname.split('/').filter(Boolean);
    const jobId = parts[2];
    const tail = parts.slice(3);
    await handleJobRequest(req, res, jobId, tail);
    return;
  }

  // Mengubah kualitas SEMUA bagian hasil potongan sekaligus. Job harus sudah 'completed'
  // (tidak sedang diupload/diproses) sebelum kualitasnya bisa diubah.
  if(req.method === 'POST' && pathname.startsWith('/api/jobs/') && pathname.endsWith('/quality')){
    const parts = pathname.split('/').filter(Boolean);
    const jobId = parts[2];
    try {
      const payload = await readJson(req);
      const qualityKey = payload.quality;
      if(!QUALITY_PRESETS[qualityKey]){
        json(res, 400, {error: 'Kualitas tidak dikenal.'});
        return;
      }
      const job = await loadJob(jobId);
      if(!job){
        json(res, 404, {error: 'Job tidak ditemukan.'});
        return;
      }
      if(job.status !== 'completed'){
        json(res, 409, {error: 'Job belum selesai diproses, tunggu sampai selesai dahulu.'});
        return;
      }
      json(res, 202, {ok: true});
      void applyQuality(jobId, qualityKey).catch(err => {
        console.error('Gagal mengubah kualitas:', jobId, err);
      });
    } catch (error) {
      json(res, 400, {error: error.message || 'Payload tidak valid.'});
    }
    return;
  }

  // Heartbeat: dipanggil berkala oleh frontend selama tab masih terbuka, supaya job
  // yang sedang berjalan/baru selesai tidak dianggap "ditinggal" oleh auto-clear.
  if(req.method === 'POST' && pathname.startsWith('/api/jobs/') && pathname.endsWith('/heartbeat')){
    const parts = pathname.split('/').filter(Boolean);
    const jobId = parts[2];
    const result = await touchHeartbeat(jobId);
    if(!result.ok){
      json(res, 404, {error: 'Job tidak ditemukan.'});
      return;
    }
    json(res, 200, {ok: true});
    return;
  }

  // Dipanggil frontend saat user mulai video baru, atau saat menutup tab (via fetch keepalive / sendBeacon).
  if(
    (req.method === 'DELETE' && pathname.startsWith('/api/jobs/')) ||
    (req.method === 'POST' && pathname.startsWith('/api/jobs/') && pathname.endsWith('/cleanup'))
  ){
    const parts = pathname.split('/').filter(Boolean);
    const jobId = parts[2];
    const result = await deleteJobRecord(jobId);
    if(!result.deleted && result.reason === 'not_found'){
      json(res, 404, {error: 'Job tidak ditemukan.'});
      return;
    }
    if(!result.deleted && result.reason === 'in_progress'){
      json(res, 409, {error: 'Job masih diproses, tidak bisa dihapus sekarang.'});
      return;
    }
    json(res, 200, {ok: true, deleted: true});
    return;
  }

  if(pathname.startsWith('/api/')){
    json(res, 404, {error: 'API tidak ditemukan.'});
    return;
  }

  await serveStatic(req, res, pathname);
}

async function main(){
  await ensureFrontend();
  await initDatabase();

  const server = createServer((req, res) => {
    void route(req, res).catch(error => {
      console.error(error);
      if(!res.headersSent){
        json(res, 500, {error: error.message || 'Internal server error'});
      } else {
        res.end();
      }
    });
  });

  server.on('error', error => {
    if(error?.code === 'EADDRINUSE'){
      console.error(`Port ${port} is already in use. Stop the other process, or set PORT manually.`);
      process.exit(1);
    }

    throw error;
  });

  server.listen(port, () => {
    console.log(`Iris server running at http://localhost:${port}`);
  });

  // Auto-clear: sapu storage/jobs basi saat startup, lalu ulangi secara berkala.
  void cleanupStorage();
  setInterval(() => void cleanupStorage(), CLEANUP_INTERVAL_MS);
}

await main();
