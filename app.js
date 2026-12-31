/* HWP 5 연간시간운영계획 시간표 읽기 — browser and node */
const HWPTT = (() => {
  const u16 = (d, o) => d[o] | (d[o + 1] << 8);
  const u32 = (d, o) => (d[o] | (d[o + 1] << 8) | (d[o + 2] << 16) | (d[o + 3] << 24)) >>> 0;
  const END = 0xFFFFFFFA;
  function cfb(d){
    const sig = [0xD0,0xCF,0x11,0xE0,0xA1,0xB1,0x1A,0xE1];
    if (!sig.every((b, i) => d[i] === b)) throw new Error('not-hwp');
    const ss = 1 << u16(d, 30), mss = 1 << u16(d, 32);
    const nfat = u32(d, 44), dirStart = u32(d, 48), cutoff = u32(d, 56), mfStart = u32(d, 60);
    let difStart = u32(d, 68); const ndif = u32(d, 72);
    const difat = []; for (let i = 0; i < 109; i++) difat.push(u32(d, 76 + i * 4));
    const sec = i => d.subarray((i + 1) * ss, (i + 2) * ss);
    for (let k = 0; k < ndif; k++){ const b = sec(difStart); for (let i = 0; i < ss / 4 - 1; i++) difat.push(u32(b, i * 4)); difStart = u32(b, ss - 4); }
    const fat = [];
    for (let k = 0; k < nfat; k++){ const b = sec(difat[k]); for (let i = 0; i < ss / 4; i++) fat.push(u32(b, i * 4)); }
    const chain = st => { const out = []; let g = 0; while (st < END && g++ < 1e6){ out.push(st); st = fat[st]; } return out; };
    const cat = parts => { const n = parts.reduce((a, p) => a + p.length, 0); const o = new Uint8Array(n); let p = 0; parts.forEach(x => { o.set(x, p); p += x.length; }); return o; };
    const dir = cat(chain(dirStart).map(sec));
    const ents = [];
    for (let i = 0; i * 128 < dir.length; i++){
      const e = dir.subarray(i * 128, i * 128 + 128);
      const nl = u16(e, 64); let name = '';
      for (let j = 0; j + 1 < Math.max(0, nl - 2); j += 2) name += String.fromCharCode(u16(e, j));
      ents.push({name, typ:e[66], left:u32(e, 68), right:u32(e, 72), child:u32(e, 76), start:u32(e, 116), size:u32(e, 120)});
    }
    const root = ents[0];
    const mini = root.start < END ? cat(chain(root.start).map(sec)) : new Uint8Array(0);
    const minifat = []; if (mfStart < END) chain(mfStart).forEach(s => { const b = sec(s); for (let i = 0; i < ss / 4; i++) minifat.push(u32(b, i * 4)); });
    const read = e => {
      if (e.size < cutoff){ const parts = []; let st = e.start, g = 0; while (st < END && g++ < 1e6){ parts.push(mini.subarray(st * mss, (st + 1) * mss)); st = minifat[st]; } return cat(parts).subarray(0, e.size); }
      return cat(chain(e.start).map(sec)).subarray(0, e.size);
    };
    const files = {};
    const walk = (idx, prefix, depth) => {
      if (idx === 0xFFFFFFFF || idx >= ents.length || depth > 64) return;
      const e = ents[idx]; walk(e.left, prefix, depth + 1); walk(e.right, prefix, depth + 1);
      if (e.typ === 2) files[prefix + e.name] = e; else if (e.typ === 1) walk(e.child, prefix + e.name + '/', depth + 1);
    };
    walk(root.child, '', 0);
    return {names:Object.keys(files), read:n => read(files[n])};
  }
  async function inflateRaw(bytes){
    const ds = new DecompressionStream('deflate-raw');
    const stream = new Blob([bytes]).stream().pipeThrough(ds);
    return new Uint8Array(await new Response(stream).arrayBuffer());
  }
  function paraText(b){
    let s = '', i = 0; const n = b.length >> 1;
    while (i < n){
      const c = u16(b, i * 2);
      if (c < 32){
        if (c === 0 || c === 10 || c === 13 || (c >= 24 && c <= 31)){ if (c === 10 || c === 13) s += '\n'; i += 1; }
        else { if (c === 9) s += '\t'; i += 8; }
      } else { s += String.fromCharCode(c); i += 1; }
    }
    return s;
  }
  function tablesOf(data){
    const tables = []; let cur = null, cell = null, i = 0;
    while (i + 4 <= data.length){
      const h = u32(data, i); i += 4;
      const tag = h & 0x3FF; let size = h >>> 20;
      if (size === 0xFFF){ size = u32(data, i); i += 4; }
      const b = data.subarray(i, i + size); i += size;
      if (tag === 77 && b.length >= 8){ cur = {rows:u16(b, 4), cols:u16(b, 6), cells:[]}; tables.push(cur); cell = null; }
      else if (tag === 72 && cur && b.length >= 16){ cell = {c:u16(b, 8), r:u16(b, 10), cs:u16(b, 12), rs:u16(b, 14), t:''}; cur.cells.push(cell); }
      else if (tag === 67 && cell) cell.t += paraText(b);
    }
    return tables;
  }
  const SUBJ_CH = '국수사과영체음미도자동진융봉창통실';
  const pad = n => String(n).padStart(2, '0');
  const ymd = d => `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`;
  function interpret(t){
    const at = {}; t.cells.forEach(c => { at[c.r + ',' + c.c] = c; });
    const txt = (r, c) => { const x = at[r + ',' + c]; return x ? x.t.replace(/\r/g, '').trim() : ''; };
    const all = t.cells.map(c => c.t).join(' ');
    const ym = all.match(/(\d{4})\s*학년도\s*(\d)\s*학기/); if (!ym) return null;
    const year = +ym[1], term = +ym[2];
    const hdr = t.cells.find(c => c.t.trim() === '월'); if (!hdr) return null;
    const h = hdr.r;
    const dayCols = ['월','화','수','목','금'].map(w => t.cells.find(c => c.r === h && c.t.trim() === w));
    if (dayCols.some(x => !x)) return null;
    const noteCell = t.cells.find(c => c.r === h && /비\s*고/.test(c.t));
    const rangeCell = t.cells.find(c => c.r === h && /기\s*간/.test(c.t));
    const weekCell = t.cells.find(c => c.r === h && c.t.trim() === '주');
    const prow = t.cells.filter(c => c.r === h + 1).sort((a, b) => a.c - b.c);
    const periods = dayCols.map(dc => prow.filter(p => p.c >= dc.c && p.c < dc.c + dc.cs));
    const titleCell = t.cells.find(c => /학년.*반/.test(c.t) && c.r < h);
    const weeks = [];
    for (let r = h + 2; r < t.rows; r++){
      const range = rangeCell ? txt(r, rangeCell.c) : '';
      const m = range.match(/(\d{1,2})\s*\.\s*(\d{1,2})/); if (!m) continue;
      const mo = +m[1], da = +m[2];
      let d = new Date(mo >= 3 ? year : year + 1, mo - 1, da);
      if (d.getDay() === 6) d.setDate(d.getDate() + 2); else if (d.getDay() === 0) d.setDate(d.getDate() + 1);
      else d.setDate(d.getDate() - (d.getDay() - 1));
      const days = periods.map(ps => {
        const s = ps.map(p => txt(r, p.c).replace(/\s+/g, ''));
        const joined = s.join('');
        if (joined && [...joined].some(ch => !SUBJ_CH.includes(ch)) && s.every(x => x.length <= 1)) return {off:joined};
        while (s.length < 6) s.push('');
        return {s};
      });
      const note = noteCell ? txt(r, noteCell.c) : '';
      const events = [];
      note.split('\n').forEach(line => {
        const em = line.trim().match(/^(\d{1,2})\.\s*(\d{1,2})\s*(?:\([^)]*\))?\s*(.+)$/);
        if (em){ const eM = +em[1]; events.push({date:ymd(new Date(eM >= 3 ? year : year + 1, eM - 1, +em[2])), text:em[3].trim()}); }
      });
      weeks.push({no:weekCell ? (+txt(r, weekCell.c) || weeks.length + 1) : weeks.length + 1, mon:ymd(d), range:range.replace(/\s+/g, ' ').trim(), days, note, events});
    }
    if (!weeks.length) return null;
    return {key:`${year}-${term}`, label:`${year}학년도 ${term}학기`, title:titleCell ? titleCell.t.trim() : '', weeks};
  }
  async function parse(bytes){
    const f = cfb(bytes);
    const head = f.read('FileHeader');
    if (!head || head.length < 40) throw new Error('not-hwp');
    if (u32(head, 36) & 2) throw new Error('password');
    const compressed = u32(head, 36) & 1;
    const secs = f.names.filter(n => /^BodyText\/Section\d+$/.test(n)).sort((a, b) => +a.match(/\d+$/)[0] - +b.match(/\d+$/)[0]);
    if (!secs.length) throw new Error('no-body');
    const terms = [];
    for (const n of secs){
      let raw = f.read(n);
      if (compressed) raw = await inflateRaw(raw);
      tablesOf(raw).forEach(t => { const x = interpret(t); if (x) terms.push(x); });
    }
    if (!terms.length) throw new Error('no-timetable');
    return terms;
  }
  return {parse};
})();

(() => {
var BUD = {}, ROS = {};
const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => [...r.querySelectorAll(s)];
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const pad = n => String(n).padStart(2, '0');
const ymd = d => `${d.getFullYear()}-${pad(d.getMonth()+1)}-${pad(d.getDate())}`;
const fromYmd = s => { const [y,m,d] = s.split('-').map(Number); return new Date(y, m-1, d); };
const addDays = (d, n) => { const x = new Date(d); x.setDate(x.getDate()+n); return x; };
const today = () => { const d = new Date(); d.setHours(0,0,0,0); return d; };
const WD = '일월화수목금토';
const fmtMD = s => { const d = fromYmd(s); return `${d.getMonth()+1}/${d.getDate()} (${WD[d.getDay()]})`; };
const fmtLong = s => { const d = fromYmd(s); return `${d.getMonth()+1}월 ${d.getDate()}일 ${WD[d.getDay()]}요일`; };
const dayDiff = s => Math.round((fromYmd(s) - today()) / 86400000);
const byTime = (a, b) => (a.time || '99') < (b.time || '99') ? -1 : (a.time || '99') > (b.time || '99') ? 1 : (a.createdAt || 0) - (b.createdAt || 0);

const HOLIDAYS = {
  '2026-01-01':'신정','2026-02-16':'설날 연휴','2026-02-17':'설날','2026-02-18':'설날 연휴','2026-03-01':'삼일절','2026-03-02':'대체공휴일',
  '2026-05-05':'어린이날','2026-05-24':'부처님오신날','2026-05-25':'대체공휴일','2026-06-03':'지방선거','2026-06-06':'현충일',
  '2026-08-15':'광복절','2026-08-17':'대체공휴일','2026-09-24':'추석 연휴','2026-09-25':'추석','2026-09-26':'추석 연휴',
  '2026-07-17':'제헌절','2026-10-03':'개천절','2026-10-05':'대체공휴일','2026-10-09':'한글날','2026-12-25':'성탄절',
  '2027-01-01':'신정','2027-02-06':'설날 연휴','2027-02-07':'설날','2027-02-08':'설날 연휴','2027-02-09':'대체공휴일','2027-03-01':'삼일절',
  '2027-05-05':'어린이날','2027-05-13':'부처님오신날','2027-06-06':'현충일','2027-07-17':'제헌절','2027-08-15':'광복절','2027-08-16':'대체공휴일',
  '2027-09-14':'추석 연휴','2027-09-15':'추석','2027-09-16':'추석 연휴','2027-10-03':'개천절','2027-10-04':'대체공휴일',
  '2027-10-09':'한글날','2027-10-11':'대체공휴일','2027-12-25':'성탄절','2027-12-27':'대체공휴일'
};
const CATS = ['출결','상담','생활','행발','학부모','수업','할일','메모'];
const CATVAR = {'출결':'--c-att','상담':'--c-cns','생활':'--c-life','학부모':'--c-par','수업':'--c-cls','할일':'--c-todo','메모':'--c-memo','행발':'--c-hb'};
const catStyle = c => `style="--c:var(${CATVAR[c] || '--c-memo'})"`;

const S = {
  space:'grade', db:null, user:null, dl:null, uid:null, canWrite:true, privateOk:false,
  settings:{gradeName:(() => { try { return localStorage.getItem('gyomu.gradeName') || ''; } catch (e){ return ''; } })(), classCount:4, lunchAfter:3},
  events:[], tasks:[], notices:[], links:[], daily:null,
  profile:{myClass:'', roster:[]}, journal:[], sheet:{items:[], values:{}},
  month:(() => { const d = today(); return new Date(d.getFullYear(), d.getMonth(), 1); })(),
  selDate:ymd(today()), taskFilter:'open', meTab:'day', jDate:ymd(today()), selStu:null, onlyMissing:false,
  jForced:null, gaType:'event', armed:null, editTask:null, editEntry:null, dailyDirty:false,
  pending:new Set(), unsubDaily:null, unsubDay:null, dailyToday:null,
  notes:{items:[]}, day:{}, tdSrc:'all', tdHigh:false, cnsF:'all',
  stage:{notice:[], j:[], cns:[], stu:[]}, dailyImgs:[], dailyDrops:[], editImgs:[], editDrops:[], assets:null,
  ttplan:{terms:[]}, ttIdx:{}, ttMon:null, ttTerm:null, ttCal:null, ttCalOpen:false,
  route:'grade', page:'main', tabs:[], rows:[], tabId:null, unsubRows:null, focusRow:null, editCols:null, newTpl:'blank'
};

/* ---------- parsing ---------- */
function mkDate(m, d, base){
  let dt = new Date(base.getFullYear(), m-1, d);
  if (dt < addDays(base, -180)) dt = new Date(base.getFullYear()+1, m-1, d);
  else if (dt > addDays(base, 185)) dt = new Date(base.getFullYear()-1, m-1, d);
  return dt;
}
/* 명부 이름으로 학생 찾기: 성까지 쓴 이름, 그리고 반에서 겹치지 않는 이름(성 뺀 것) */
/* 행발: 학생으로 읽힌 이름은 내용에서 빼요 ("김하늘은 친구를…" → "친구를…") */
function hbStrip(text, nos){
  const ro = S.profile.roster || [];
  let t = ' ' + String(text || '') + ' ';
  nos.forEach(no => {
    const r = ro.find(x => x.no === no); if (!r || !r.name || r.name.length < 2) return;
    const alts = [r.name]; if (r.name.length >= 3 && !ro.some(x => x !== r && x.name && x.name.slice(1) === r.name.slice(1))) alts.push(r.name.slice(1));
    alts.forEach(n => { t = t.replace(new RegExp('(^|[^가-힣])' + n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&') + '(이)?(은|는|이|가|의|도|를|을|에게|한테)?(?=[^가-힣]|$)', 'g'), '$1'); });
  });
  return t.replace(/\s*,\s*(,\s*)+/g, ', ').replace(/^[\s,·:]+/, '').replace(/\s{2,}/g, ' ').trim();
}
function namesIn(s){
  const ro = (S.profile.roster || []).filter(r => r.name && r.name.length >= 2);
  const out = [];
  ro.forEach(r => { if (s.includes(r.name)) out.push(r.no); });
  const given = {};
  ro.forEach(r => { if (r.name.length >= 3){ const g = r.name.slice(1); given[g] = given[g] ? -1 : r.no; } });
  Object.entries(given).forEach(([g, no]) => {
    if (no === -1 || out.includes(no)) return;
    const full = ro.find(r => r.no === no).name;
    const t = s.split(full).join(' ');
    if (new RegExp('(^|[^가-힣])' + g).test(t)) out.push(no);
  });
  return out;
}
function parseLine(raw, opts = {}){
  const base = today();
  let s = ' ' + raw + ' ';
  let date = null, time = null, end = null, every = null, eom = false;
  s = s.replace(/#?매\s*주(마다)?/, () => { every = 'w'; return ' '; });
  if (!every) s = s.replace(/#?매\s*(월|달)(마다)?/, () => { every = 'm'; return ' '; });
  if (every === 'm'){
    s = s.replace(/말\s*일/, () => { eom = true; return ' '; });
    s = s.replace(/(?<![\d\/.월])\s(\d{1,2})\s*일(?![요])/, (all, d) => { const t = new Date(base.getFullYear(), base.getMonth(), +d); date = t < new Date(base.getFullYear(), base.getMonth(), base.getDate()) ? new Date(base.getFullYear(), base.getMonth() + 1, +d) : t; return ' '; });
    if (eom){ date = new Date(base.getFullYear(), base.getMonth() + 1, 0); }
  }
  s = s.replace(/20\d\d\s*(?:[.\/-]|년)\s*(?=\d{1,2}\s*(?:[.\/-]|월))/g, ' ');
  const take = (re, fn) => { const m = s.match(re); if (m){ fn(m); s = s.replace(m[0], ' '); return true; } return false; };
  const mkEnd = (sm, sd, em, ed) => { const a = mkDate(sm, sd, base); let b = new Date(a.getFullYear(), (em || sm) - 1, ed); if (b < a) b = new Date(a.getFullYear() + 1, (em || sm) - 1, ed); return [a, b]; };
  take(/(\d{1,2})\s*월\s*(\d{1,2})\s*일\s*(?:\([^)]*\))?\s*[~∼～-]\s*(?:(\d{1,2})\s*월\s*)?(\d{1,2})\s*일(?:\s*\([^)]*\))?(\s*까지)?/, m => { [date, end] = mkEnd(+m[1], +m[2], m[3] && +m[3], +m[4]); }) ||
  take(/(?<![\d:])(\d{1,2})\s*[\/.]\s*(\d{1,2})\.?\s*(?:\([^)]*\))?\s*[~∼～-]\s*(?:(\d{1,2})\s*[\/.]\s*)?(\d{1,2})(?![\d:])\.?(?:\s*\([^)]*\))?(\s*까지)?/, m => { [date, end] = mkEnd(+m[1], +m[2], m[3] && +m[3], +m[4]); });
  date ||
  take(/(\d{1,2})\s*월\s*(\d{1,2})\s*일(?:\s*\([월화수목금토일]\))?(\s*까지)?/, m => { date = mkDate(+m[1], +m[2], base); }) ||
  take(/(?<![\d:])(\d{1,2})\s*[\/.]\s*(\d{1,2})(?![\d:])\.?(?:\s*\([월화수목금토일]\))?(\s*까지)?/, m => { date = mkDate(+m[1], +m[2], base); }) ||
  take(/(다다음\s*주|다음\s*주|담주|이번\s*주)?\s*([월화수목금토일])요일(\s*까지)?/, m => {
    const idx = WD.indexOf(m[2]);
    if (m[1]){
      const mon = addDays(base, -((base.getDay()+6) % 7));
      const off = (idx + 6) % 7;
      const wk = /다다음/.test(m[1]) ? 14 : /이번/.test(m[1]) ? 0 : 7;
      date = addDays(mon, off + wk);
    } else {
      date = addDays(base, (idx - base.getDay() + 7) % 7);
    }
  }) ||
  take(/(오늘|내일|모레|글피)(\s*까지)?/, m => { date = addDays(base, {'오늘':0,'내일':1,'모레':2,'글피':3}[m[1]]); });

  take(/(오전|오후|아침|낮|저녁|밤)?\s*(\d{1,2})\s*시(?!간)\s*(?:(\d{1,2})\s*분|(반))?/, m => {
    let h = +m[2]; const mi = m[3] ? +m[3] : (m[4] ? 30 : 0);
    if (/오후|낮|저녁|밤/.test(m[1] || '') && h < 12) h += 12;
    else if (!m[1] && h >= 1 && h <= 6) h += 12;
    if (h < 24 && mi < 60) time = `${pad(h)}:${pad(mi)}`;
  }) ||
  take(/(?<![\d.\/])(\d{1,2}):(\d{2})(?!\d)/, m => {
    let h = +m[1]; const mi = +m[2];
    if (h >= 1 && h <= 6) h += 12;
    if (h < 24 && mi < 60) time = `${pad(h)}:${pad(mi)}`;
  });

  let prio = null;
  s = s.replace(/!\s*(높음|중요|급함|보통|낮음)/, (_, t) => { prio = /높음|중요|급함/.test(t) ? '높음' : t; return ' '; });
  const tags = [];
  s = s.replace(/#(\S+)/g, (_, t) => { tags.push(t); return ' '; });
  if (!prio && tags.some(t => /^(중요|높음|급함)$/.test(t))) prio = '높음';
  let who = null;
  s = s.replace(/@\s*(전체|\d{1,2}\s*반?)/, (_, t) => { who = t === '전체' ? '전체' : parseInt(t, 10) + '반'; return ' '; });
  if (!who) s = s.replace(/@(\S+)/, (all, t) => { const c = clsCanon(t); if (c && c !== t || clsNames().includes(t)){ who = c; return ' '; } return all; });
  const students = [];
  if (opts.students){
    s = s.replace(/(\d{1,2})\s*번(?!째)/g, (_, n) => { const k = +n; if (!students.includes(k)) students.push(k); return ' '; });
    namesIn(s).forEach(k => { if (!students.includes(k)) students.push(k); });
  }
  let text = s.replace(/\s+/g, ' ').trim().replace(/^까지\s*/, '').replace(/^[,·]\s*/, '');
  const lead = text.match(/^(출결|상담|생활|행발|행동발달|학부모|수업|할일|할 일|메모)\s*[:·]?\s+/);
  if (lead){ const c = lead[1] === '행동발달' ? '행발' : lead[1] === '할 일' ? '할일' : lead[1]; tags.unshift(c); text = text.slice(lead[0].length); }
  if (tags.includes('행발') && students.length) text = hbStrip(text, students);
  if (end && date && end <= date) end = null;
  if (every && !date) date = new Date(base.getFullYear(), base.getMonth(), base.getDate());
  return { date: date ? ymd(date) : null, end: end ? ymd(end) : null, time, tags, who, students, text, prio,
           repeat: tags.some(t => /^(반복|매년)$/.test(t)), every, eom:eom || undefined };
}
/* 매주·매월 할 일: 끝내면 다음 차례를 새로 만들어요 */
const EVERY_NAME = {w:'매주', m:'매월'};
function nextDue(k, every, eom){
  const d = fromYmd(k);
  if (every === 'w') return ymd(addDays(d, 7));
  if (eom) return ymd(new Date(d.getFullYear(), d.getMonth() + 2, 0));
  const n = new Date(d.getFullYear(), d.getMonth() + 1, 1), last = new Date(n.getFullYear(), n.getMonth() + 1, 0).getDate();
  return ymd(new Date(n.getFullYear(), n.getMonth(), Math.min(d.getDate(), last)));
}
async function spawnNext(kind, x){
  if (!x || !x.every || x.spawned) return;
  const tk = ymd(today()); let n = nextDue((kind === 'task' ? x.due : x.date) || tk, x.every, x.eom);
  for (let i = 0; i < 60 && n < tk; i++) n = nextDue(n, x.every, x.eom);
  try {
    if (kind === 'task'){
      await S.db.collection('tasks').add({title:x.title, due:n, who:x.who || '전체', repeat:!!x.repeat, every:x.every, eom:!!x.eom, prio:x.prio || '보통', kind:x.kind || null, done:false, note:x.note || '', createdBy:S.uid, createdAt:Date.now()});
      await S.db.doc('tasks/' + x.id).update({spawned:true});
    } else {
      await S.db.doc(PROFILE()).collection('journal').add({date:n, end:null, time:x.time || null, cat:'할일', text:x.text, students:[], att:null, prio:x.prio || '보통', area:x.area || '', imgs:[], every:x.every, eom:!!x.eom, done:false, createdAt:Date.now()});
      await S.db.doc(PROFILE()).collection('journal').doc(x.id).update({spawned:true});
    }
    toast(`${EVERY_NAME[x.every]} 할 일이라 다음 차례(${fmtMD(n)})를 만들어 뒀어요.`);
  } catch (e){ wErr(e, kind === 'task'); }
}
/* 일정과 할 일 나누기: '~까지', 제출·수합처럼 내가 끝내야 하는 말이 있으면 할 일 */
const TASKY_RE = /까지|기한|마감|제출|수합|작성|입력|회신|올리기|올려야|보내기|내기|내야|등록|챙기기|준비하기|해야|하기$/;
function inferCat(text, tags, forced, hasStu){
  if (forced) return forced;
  for (const t of tags){ const n = t.replace(/\s/g, ''); if (CATS.includes(n)) return n; if (n === '할일' || n === '할것' || ['학급', '학년', '학교', '업무', '연수', '개인'].includes(n)) return '할일'; }
  if (/결석|지각|조퇴|결과|출석인정/.test(text) || (hasStu && /체험학습/.test(text))) return '출결';
  if (/상담/.test(text)) return '상담';
  if (/학부모|어머니|아버지|보호자|전화|문자|연락|하이톡|알림톡/.test(text)) return '학부모';
  if (/다툼|싸움|싸웠|칭찬|사과|화해|생활지도|다쳐|다침|보건실|울었|놀림/.test(text)) return '생활';
  if (!hasStu && TASKY_RE.test(text)) return '할일';
  if (/수업|단원|진도|평가|과제|숙제|받아쓰기/.test(text)) return '수업';
  return '메모';
}
/* "질병결석"·"출석인정 지각"처럼 종류를 적은 말 (사유에서는 빼요) */
const ATT_LABEL_RE = /(질병|미인정|무단|기타|출석\s*인정|인정)\s*(결석|지각|조퇴|결과)/;
/* 예전에 "질병결석 병원진료"처럼 들어간 출결 기록도 사유만 남게 한 번 정리해요 */
let attTidyDone = false;
function attTidySoon(){
  if (attTidyDone || !S.db || !S.uid) return; attTidyDone = true;
  setTimeout(async () => {
    for (const e of (S.journal || []).filter(x => x.cat === '출결' && x.att && ATT_LABEL_RE.test(x.text || ''))){
      const t = attClean(e.text); if (t === e.text) continue;
      try { await S.db.doc(PROFILE()).collection('journal').doc(e.id).update({text:t}); } catch (er){ break; }
    }
    /* 예전 행발 기록도 내용에 남은 학생 이름을 빼요 */
    for (const e of (S.journal || []).filter(x => x.cat === '행발' && (x.students || []).length && x.text)){
      const t = hbStrip(e.text, e.students); if (!t || t === e.text) continue;
      try { await S.db.doc(PROFILE()).collection('journal').doc(e.id).update({text:t}); } catch (er){ break; }
    }
  }, 1500);
}
function attClean(text){ return String(text || '').replace(new RegExp(ATT_LABEL_RE.source, 'g'), ' ').replace(/^\s*출결\s*[:·,-]?\s*/, '').replace(/\s{2,}/g, ' ').trim(); }
function inferAtt(text, hasStu = true){
  const lb = String(text || '').match(ATT_LABEL_RE);
  if (lb) return {kind:lb[2], reason:/질병/.test(lb[1]) ? '질병' : /미인정|무단/.test(lb[1]) ? '미인정' : /기타/.test(lb[1]) ? '기타' : '출석인정'};
  const k = (text.match(/결석|지각|조퇴|결과/) || [])[0] || (hasStu && /체험학습/.test(text) ? '결석' : null);
  if (!k) return null;
  let r = '기타';
  if (/질병|아파|아픔|아프|병원|열이|감기|장염|두통|복통|진료/.test(text)) r = '질병';
  else if (/미인정|무단/.test(text)) r = '미인정';
  else if (/체험학습|출석인정|인정\s*결석|학교장\s*허가|경조사|전염|감염/.test(text)) r = '출석인정';
  return { kind:k, reason:r };
}

/* ---------- helpers ---------- */
let toastTimer;
function toast(msg){ const t = $('#toast'); t.textContent = msg; t.hidden = false; clearTimeout(toastTimer); toastTimer = setTimeout(() => { t.hidden = true; }, 3200); }
function banner(msg){
  const w = window.__gasWho;
  if (!msg && w && w.deployOk === false) msg = w.note || '만든 선생님이 배포 설정을 "웹 앱에 액세스하는 사용자"로 바꿔야 열려요.';
  if (!msg && window.__gasWhoErr) msg = '교무수첩 서버에 연결하지 못했어요. ' + window.__gasWhoErr;
  if (!msg && w && w.email && w.sharedOk === false) msg = `지금 ${w.email} 계정으로는 열 수 있는 학년 공간이 없어요. 나의 공간은 그대로 쓸 수 있어요.`;
  $('#banner-text').textContent = msg || ''; $('#banner').hidden = !msg;
  const bg = $('#bn-grade'); if (bg) bg.hidden = !(w && w.email && w.sharedOk === false && w.deployOk !== false);
}
function stuName(no){ const r = (S.profile.roster || []).find(x => x.no === no); return r && r.name ? `${no}번 ${r.name}` : `${no}번`; }
/* 반 이름: 학교가 "사랑반·나눔반"처럼 이름을 쓰면 설정의 반 이름으로 보여 줘요. 안에서는 "1반, 2반…" 순서로 저장해요. */
const clsNames = () => (Array.isArray(S.settings.classNames) ? S.settings.classNames : []).map(x => String(x || '').trim());
function clsLabel(v){
  v = String(v || ''); const m = v.match(/^(\d{1,2})반$/);
  if (m){ const nm = clsNames()[+m[1] - 1]; if (nm) return nm; }
  return v;
}
function clsCanon(v){
  v = String(v || '').trim(); if (!v) return '';
  const i = clsNames().findIndex(x => x && (x === v || x.replace(/\s+/g, '') === v.replace(/\s+/g, '')));
  if (i >= 0) return (i + 1) + '반';
  const m = v.match(/^(\d{1,2})\s*반?$/); if (m) return (+m[1]) + '반';
  return v;
}
function classOptions(sel, withAll = true){
  const n = Math.max(1, Math.min(20, +S.settings.classCount || 4));
  let h = withAll ? `<option value="전체">학년 전체</option>` : `<option value="">고르기</option>`;
  for (let i = 1; i <= n; i++) h += `<option value="${i}반" ${sel === i+'반' ? 'selected' : ''}>${esc(clsLabel(i + '반'))}</option>`;
  if (sel && sel !== '전체' && !/^\d{1,2}반$/.test(sel)) h += `<option value="${esc(sel)}" selected>${esc(sel)}</option>`;
  return h;
}
function wErr(e, shared){
  const c = e && e.code;
  if (c === 'read_only'){ toast('지난 학년도 기록은 볼 수만 있어요.'); return; }
  if (c === 'quota_exceeded') toast('저장 공간이 가득 찼어요. 오래된 기록을 지운 뒤 다시 저장해 주세요.');
  else if (c === 'invalid_argument' && shared){ S.canWrite = false; document.body.classList.add('ro'); renderStrip(); renderTabPage(); toast('학년 공간을 고칠 권한이 없어요. 만든 선생님께 편집자로 초대해 달라고 해 주세요.'); }
  else if (c === 'invalid_argument') toast('저장하지 못했어요. 나의 공간에 쓰려면 이 페이지의 편집 권한이 필요해요.');
  else if (c === 'revoked') banner('접근 권한이 바뀌어 더 이상 저장할 수 없어요.');
  else toast('저장하지 못했어요. 잠시 뒤 다시 시도해 주세요.');
}
const writers = {};
function queueSet(path, dataFn, shared){
  if (S.arc){ toast('지난 학년도 기록은 볼 수만 있어요.'); return; }
  const w = writers[path] || (writers[path] = {busy:false, again:false});
  w.dataFn = dataFn;
  if (w.busy){ w.again = true; return; }
  const run = async () => {
    w.busy = true;
    try { await S.db.doc(path).set(w.dataFn()); } catch (e) { wErr(e, shared); }
    w.busy = false;
    if (w.again){ w.again = false; run(); }
  };
  run();
}
const busy = path => writers[path] && (writers[path].busy || writers[path].again);
async function resolveNames(){
  if (!S.user) return;
  const els = $$('[data-uid]'); const ids = [...new Set(els.map(e => e.dataset.uid).filter(Boolean))];
  if (!ids.length) return;
  const ps = await S.user.profiles(ids);
  els.forEach(e => { const p = ps[e.dataset.uid]; e.textContent = p && p.name ? p.name : (p && p.isMe ? '나' : '학년 선생님'); });
}
function author(uid){ return uid ? `<span data-uid="${esc(uid)}">…</span>` : '학년 시트에서 옮김'; }
function csv(rows){ return '\uFEFF' + rows.map(r => r.map(v => { const s = String(v ?? ''); return /[",\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s; }).join(',')).join('\r\n'); }
async function save(filename, data){
  if (!S.dl){ toast('이 화면에서는 파일을 받을 수 없어요. Claude에서 열어 주세요.'); return; }
  try { await S.dl.save({filename, data}); toast('파일을 받았어요.'); }
  catch (e){ if (e && e.code === 'declined') return; if (e && e.code === 'rate_limited') toast('잠시 뒤 다시 눌러 주세요.'); else toast('파일을 만들지 못했어요.'); }
}

/* ---------- timetable (file + edits) ---------- */
const SUBJ_NAME = {'국':'국어','수':'수학','사':'사회','과':'과학','영':'영어','체':'체육','음':'음악','미':'미술','도':'도덕','자':'자율·자치','동':'동아리','진':'진로','융':'학교자율','봉':'봉사','창':'창체','통':'통합'};
const lunchAt = () => Math.max(1, Math.min(5, parseInt(S.settings.lunchAfter, 10) || 3));
const expand = x => SUBJ_NAME[(x || '').trim()] || (x || '').trim();
const mondayOf = k => { const d = fromYmd(k); const w = d.getDay(); return ymd(addDays(d, w === 0 ? -6 : 1 - w)); };
const TTPLAN = () => `data/users/${S.uid}/ttplan`;
function buildTtIdx(){
  S.ttIdx = {};
  (S.ttplan.terms || []).forEach((t, ti) => (t.weeks || []).forEach((w, wi) => { S.ttIdx[w.mon] = {ti, wi}; }));
}
const weekAt = mon => { const x = S.ttIdx[mon]; return x ? S.ttplan.terms[x.ti].weeks[x.wi] : null; };
function subjFor(k){
  const d = fromYmd(k), wd = d.getDay();
  if (wd === 0 || wd === 6) return {s:[], src:null};
  const w = weekAt(mondayOf(k));
  if (w && w.days && w.days[wd - 1]){
    const day = w.days[wd - 1];
    if (day.off) return {off:day.off, src:'file'};
    return {s:(day.s || []).slice(0, 6), src:'file', week:w};
  }
  const base = (S.profile.timetable || {})[wd];
  return {s:base || [], src:base && base.some(Boolean) ? 'basic' : null};
}
function schoolEvents(k){
  const w = weekAt(mondayOf(k));
  if (!w) return [];
  return (w.events || []).filter(e => e.date === k).map(e => e.text);
}
function parseNoteEvents(note, mon){
  const y0 = fromYmd(mon);
  const out = [];
  (note || '').split('\n').forEach(line => {
    const m = line.trim().match(/^(\d{1,2})\s*[.\/]\s*(\d{1,2})\s*(?:\([^)]*\))?\s*(.+)$/);
    if (!m) return;
    let d = new Date(y0.getFullYear(), +m[1] - 1, +m[2]);
    if (d - y0 > 200 * 864e5) d = new Date(y0.getFullYear() - 1, +m[1] - 1, +m[2]);
    else if (y0 - d > 200 * 864e5) d = new Date(y0.getFullYear() + 1, +m[1] - 1, +m[2]);
    out.push({date:ymd(d), text:m[3].trim()});
  });
  return out;
}
function saveTtplan(){ buildTtIdx(); queueSet(TTPLAN(), () => S.ttplan, false); }
/* 그날 과목 바꾸기: 학기 시간표가 있는 주면 시간표에 적어서 시간표·수업 계획·아침 안내가 다 같이 바뀌어요 */
function ttSetSubj(k, i, v){
  const wd = fromYmd(k).getDay(); if (wd < 1 || wd > 5) return false;
  const w = weekAt(mondayOf(k)); if (!w || !w.days) return false;
  const d = w.days[wd - 1] = w.days[wd - 1] || {s:[]}; if (d.off) return false;
  d.s = d.s || []; while (d.s.length < 6) d.s.push(''); d.s[i] = v; saveTtplan();
  try { renderTTWeek(); renderTTOverview(); } catch (e){}
  return true;
}
function ensureWeek(mon){
  let w = weekAt(mon); if (w) return w;
  let t = S.ttplan.terms.find(x => x.key === 'manual');
  if (!t){ t = {key:'manual', label:'직접 만든 주', title:'', weeks:[]}; S.ttplan.terms.push(t); }
  const base = S.profile.timetable || {};
  const e = addDays(fromYmd(mon), 4);
  w = {no:null, mon, range:`${fromYmd(mon).getMonth()+1}.${fromYmd(mon).getDate()}-${e.getMonth()+1}.${e.getDate()}`,
    days:[1, 2, 3, 4, 5].map(i => { const k = ymd(addDays(fromYmd(mon), i - 1)); return HOLIDAYS[k] ? {off:HOLIDAYS[k]} : {s:Array.from({length:6}, (_, p) => (base[i] || [])[p] || '')}; }),
    note:'', events:[]};
  t.weeks.push(w); buildTtIdx();
  return w;
}
async function importHwp(file){
  if (!S.uid){ toast('로그인한 상태로 열어야 시간표를 저장할 수 있어요.'); return; }
  if (typeof DecompressionStream === 'undefined'){ toast('이 브라우저에서는 파일을 읽을 수 없어요. 크롬이나 엣지, 최신 사파리에서 열어 주세요.'); return; }
  if (!/\.hwp$/i.test(file.name)){ toast('한글(.hwp) 파일만 읽을 수 있어요. .hwpx라면 한글에서 "다른 이름으로 저장 → .hwp"로 바꿔 주세요.'); return; }
  toast('시간표 파일을 읽는 중…');
  let terms;
  try { terms = await HWPTT.parse(new Uint8Array(await file.arrayBuffer())); }
  catch (e){
    const m = e && e.message;
    toast(m === 'password' ? '암호가 걸린 파일은 읽을 수 없어요. 암호를 풀고 다시 올려 주세요.'
      : m === 'no-timetable' ? '이 파일에서 요일·교시가 있는 시간표 표를 찾지 못했어요.'
      : '파일을 읽지 못했어요. 한글(.hwp) 시간표 파일인지 확인해 주세요.');
    return;
  }
  terms.forEach(t => { S.ttplan.terms = (S.ttplan.terms || []).filter(x => x.key !== t.key); S.ttplan.terms.push(t); });
  S.ttplan.terms.sort((a, b) => a.key < b.key ? -1 : 1);
  S.ttplan.file = file.name; S.ttplan.importedAt = Date.now();
  if (terms[0].title) S.ttplan.title = terms[0].title;
  saveTtplan();
  const n = terms.reduce((a, t) => a + t.weeks.length, 0);
  toast(`${terms.map(t => t.label).join(', ')} 시간표 ${n}주를 반영했어요.`);
  renderMe();
}

/* ---------- images ---------- */
const IMGC = new Map();
const imgKey = r => r.t + ':' + r.id;
const imgUrl = r => r.t === 'a' ? '/_blob/' + r.id : (IMGC.get(imgKey(r)) || '');
function thumbsHtml(refs, rm){
  return (refs || []).map((r, i) => {
    const u = imgUrl(r);
    return `<span class="thumb"><img data-img="${esc(imgKey(r))}" ${u ? `src="${esc(u)}"` : ''} alt="붙인 사진 ${i + 1}" loading="lazy">${rm ? `<button type="button" class="x" data-rmimg="${esc(rm)}" data-i="${i}" aria-label="사진 빼기">×</button>` : ''}</span>`;
  }).join('');
}
const imgLoading = new Set();
function hydrateImgs(){
  if (!S.db) return;
  document.querySelectorAll('img[data-img]:not([src])').forEach(img => {
    const k = img.dataset.img, t = k.slice(0, 1), id = k.slice(2);
    if (IMGC.has(k)){ img.src = IMGC.get(k); return; }
    if (imgLoading.has(k) || (t === 'p' && !S.uid)) return;
    imgLoading.add(k);
    const path = t === 's' ? 'images/' + id : `data/users/${S.uid}/img-${id}`;
    S.db.doc(path).get().then(snap => {
      const d = snap.exists ? snap.data().data : '';
      if (d){ IMGC.set(k, d); document.querySelectorAll('img[data-img]').forEach(x => { if (x.dataset.img === k) x.src = d; }); }
      else document.querySelectorAll('img[data-img]').forEach(x => { if (x.dataset.img === k){ const th = x.closest('.thumb'); if (th) th.classList.add('broken'); } });
    }).catch(() => {}).finally(() => imgLoading.delete(k));
  });
}
let hydrateQueued = false;
new MutationObserver(() => { if (hydrateQueued) return; hydrateQueued = true; requestAnimationFrame(() => { hydrateQueued = false; hydrateImgs(); }); })
  .observe(document.body, {childList:true, subtree:true});
document.addEventListener('error', e => { const t = e.target; if (t && t.matches && t.matches('img[data-img]')){ const th = t.closest('.thumb'); if (th) th.classList.add('broken'); } }, true);
function compressImage(file){
  return new Promise((res, rej) => {
    const url = URL.createObjectURL(file); const im = new Image();
    im.onload = () => {
      URL.revokeObjectURL(url);
      const w = im.naturalWidth, h = im.naturalHeight; let max = 1600, q = .82, out = '';
      for (let k = 0; k < 9; k++){
        const sc = Math.min(1, max / Math.max(w, h)); const c = document.createElement('canvas');
        c.width = Math.max(1, Math.round(w * sc)); c.height = Math.max(1, Math.round(h * sc));
        const x = c.getContext('2d'); x.fillStyle = '#fff'; x.fillRect(0, 0, c.width, c.height); x.drawImage(im, 0, 0, c.width, c.height);
        out = c.toDataURL('image/jpeg', q);
        if (out.length < 230000) return res(out);
        if (q > .56) q -= .1; else max = Math.round(max * .8);
      }
      res(null);
    };
    im.onerror = () => { URL.revokeObjectURL(url); rej({code:'type'}); };
    im.src = url;
  });
}
async function storeImage(file, scope){
  if (!/^image\//.test(file.type || '')) throw {code:'type'};
  if (scope === 'shared' && S.assets && ['image/png','image/jpeg','image/gif','image/webp'].includes(file.type) && file.size <= 20 * 1024 * 1024){
    try { const r = await S.assets.upload(file, {type:file.type}); return {t:'a', id:r.id}; }
    catch (e){ if (e && (e.code === 'quota_or_state' || e.code === 'rate_limited')) throw e; }
  }
  const data = await compressImage(file); if (!data) throw {code:'too_large'};
  const id = 'i' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
  if (scope === 'shared'){ await S.db.doc('images/' + id).set({data, createdBy:S.uid, createdAt:Date.now()}); IMGC.set('s:' + id, data); return {t:'s', id}; }
  await S.db.doc(`data/users/${S.uid}/img-${id}`).set({data, createdAt:Date.now()}); IMGC.set('p:' + id, data); return {t:'p', id};
}
async function dropImage(r){
  try {
    if (r.t === 'a' && S.assets) await S.assets.delete(r.id);
    else if (r.t === 's') await S.db.doc('images/' + r.id).delete();
    else if (r.t === 'p' && S.uid) await S.db.doc(`data/users/${S.uid}/img-${r.id}`).delete();
  } catch (e) {}
}
function imgErr(e){
  const c = e && e.code;
  toast(c === 'too_large' ? '사진이 너무 커요. 더 작게 잘라서 붙여 주세요.' : c === 'type' ? '사진 파일만 붙일 수 있어요.'
    : (c === 'quota_or_state' || c === 'quota_exceeded') ? '사진을 둘 공간이 가득 찼어요. 쓰지 않는 사진을 지워 주세요.'
    : c === 'invalid_argument' ? '사진을 저장할 권한이 없어요.' : '사진을 올리지 못했어요. 다시 붙여 주세요.');
}
function filesFromClipboard(e){
  const items = [...((e.clipboardData && e.clipboardData.items) || [])];
  return items.filter(i => i.kind === 'file' && /^image\//.test(i.type)).map(i => i.getAsFile()).filter(Boolean);
}
async function uploadAll(files, scope){
  if (!S.db || (scope === 'private' && !S.uid)){ toast('로그인한 상태로 열어야 사진을 붙일 수 있어요.'); return []; }
  if (scope === 'shared' && !S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return []; }
  toast(`사진 ${files.length}장 올리는 중…`);
  const out = [];
  for (const f of files){ try { out.push(await storeImage(f, scope)); } catch (e){ imgErr(e); } }
  if (out.length) toast(`사진 ${out.length}장을 붙였어요.`);
  return out;
}
function renderStage(name){ const el = $('#' + name + '-thumbs'); if (el) el.innerHTML = thumbsHtml(S.stage[name], 'stage|' + name); }
function renderDailyThumbs(){ $('#d-thumbs').innerHTML = thumbsHtml(S.dailyImgs, S.canWrite ? 'daily' : ''); }
function renderEditThumbs(){ $('#e-thumbs').innerHTML = thumbsHtml(S.editImgs, 'edit'); }
function markDailyDirty(){ S.dailyDirty = true; $('#d-meta').textContent = '저장하지 않은 내용이 있어요'; }
function imageTarget(name){
  if (name === 'notice') return {scope:'shared', add:refs => { S.stage.notice.push(...refs); renderStage('notice'); }};
  if (name === 'j' || name === 'cns' || name === 'stu') return {scope:'private', add:refs => { S.stage[name].push(...refs); renderStage(name); }};
  if (name === 'ops') return {scope:'shared', add:refs => { S.stage.ops = (S.stage.ops || []).concat(refs); renderStage('ops'); }};
  if (name === 'mo') return {scope:'private', add:refs => { const r = rt(), k = moK(); const cap = $('#mo-new').value.trim().slice(0, 200); r.extra = Object.assign({}, r.extra, {[k]:(r.extra[k] || []).concat([{id:rid(), name:cap, imgs:refs}])}); $('#mo-new').value = ''; saveRoutine(); renderMorning(false); toast('사진을 오늘 할 일에 붙였어요.'); }};
  if (name === 'eval') return {scope:'private', add:refs => { S.ev.imgs = (S.ev.imgs || []).concat(refs); evSave(); $('#ev-photos').open = true; renderEval(); toast(`평가 계획 사진 ${refs.length}장을 올렸어요.`); }};
  if (name === 'mops') return {scope:'private', add:refs => { S.stage.mops = (S.stage.mops || []).concat(refs); renderStage('mops'); }};
  if (name === 'gmemo') return {scope:'shared', add:async refs => { const cur = (S.gmemo && S.gmemo.imgs) || []; try { await S.db.doc('grade/memo').set(Object.assign({}, S.gmemo || {}, {imgs:cur.concat(refs), updatedAt:Date.now(), updatedBy:S.uid})); } catch (e){ wErr(e, true); } }};
  if (name === 'daily') return {scope:'shared', add:refs => { S.dailyImgs.push(...refs); markDailyDirty(); renderDailyThumbs(); }};
  if (name === 'edit') return {scope:'private', add:refs => { S.editImgs.push(...refs); renderEditThumbs(); }};
  if (name.startsWith('note:')){ const id = name.slice(5); return {scope:'private', add:refs => { const n = S.notes.items.find(x => x.id === id); if (!n) return; n.imgs = (n.imgs || []).concat(refs); saveNotes(); renderNotes(true); }}; }
  if (name.startsWith('cell:')){ const [, row, col] = name.split(':'); return {scope:S.tabMine ? 'private' : 'shared', add:async refs => {
    const rr = S.rows.find(x => x.id === row); const cur = rr && Array.isArray((rr.cells || {})[col]) ? rr.cells[col] : [];
    try { await S.db.doc(`${tabBase()}/${S.tabId}/rows/${row}`).update({cells:{[col]:cur.concat(refs)}}); } catch (e){ wErr(e, true); }
  }}; }
  return null;
}
async function attach(name, files){
  const t = imageTarget(name); if (!t || !files.length) return;
  const refs = await uploadAll(files, t.scope);
  if (refs.length) await t.add(refs);
}
function pasteTargetOf(el){
  if (!el || !el.closest) return null;
  if (el.closest('#n-form')) return 'notice';
  if (el.closest('#gm-edit')) return 'gmemo';
  if (el.closest('#ops-form')) return 'ops';
  if (el.closest('#mops-form')) return 'mops';
  if (el.closest('#p-eval')) return 'eval';
  if (el.closest('#mo-add')) return 'mo';
  if (el.id === 'd-plan' || el.id === 'd-notice') return 'daily';
  if (el.id === 'j-input') return 'j';
  if (el.id === 'cns-input') return 'cns';
  if (el.id === 'stu-input') return 'stu';
  if (el.id === 'e-text') return 'edit';
  const nt = el.closest('textarea[data-note]'); if (nt) return 'note:' + nt.dataset.note;
  const ic = el.closest('.imgcell'); if (ic) return `cell:${ic.dataset.row}:${ic.dataset.col}`;
  return null;
}
document.addEventListener('paste', e => {
  const files = filesFromClipboard(e); if (!files.length) return;
  const name = pasteTargetOf(e.target) || pasteTargetOf(document.activeElement); if (!name) return;
  const types = [...((e.clipboardData && e.clipboardData.types) || [])];
  if (!types.includes('text/plain')) e.preventDefault();
  attach(name, files);
});
let pickTarget = null;
function pickImages(name){ pickTarget = name; const p = $('#img-picker'); p.value = ''; p.click(); }
$('#img-picker').addEventListener('change', e => { const files = [...(e.target.files || [])]; if (pickTarget === 'lkadd'){ if (files.length) lkAddImgs(files); } else if (pickTarget && files.length) attach(pickTarget, files); pickTarget = null; });
async function removeImg(key, i){
  const [kind, a, b] = key.split('|');
  if (kind === 'stage'){ S.stage[a] = S.stage[a] || []; const r = S.stage[a].splice(i, 1)[0]; renderStage(a); if (r) dropImage(r); }
  else if (kind === 'gmemo'){ const cur = ((S.gmemo && S.gmemo.imgs) || []).slice(); const r = cur.splice(i, 1)[0]; try { await S.db.doc('grade/memo').set(Object.assign({}, S.gmemo || {}, {imgs:cur, updatedAt:Date.now(), updatedBy:S.uid})); if (r) dropImage(r); } catch (e){ wErr(e, true); } }
  else if (kind === 'daily'){ const r = S.dailyImgs.splice(i, 1)[0]; if (r) S.dailyDrops.push(r); markDailyDirty(); renderDailyThumbs(); }
  else if (kind === 'edit'){ const r = S.editImgs.splice(i, 1)[0]; if (r) S.editDrops.push(r); renderEditThumbs(); }
  else if (kind === 'note'){ const n = S.notes.items.find(x => x.id === a); if (!n || !n.imgs) return; const r = n.imgs.splice(i, 1)[0]; saveNotes(); renderNotes(true); if (r) dropImage(r); }
  else if (kind === 'cell'){
    const rr = S.rows.find(x => x.id === a); const cur = rr && Array.isArray((rr.cells || {})[b]) ? rr.cells[b].slice() : [];
    const r = cur.splice(i, 1)[0];
    try { await S.db.doc(`${tabBase()}/${S.tabId}/rows/${a}`).update({cells:{[b]:cur}}); if (r) dropImage(r); } catch (e){ wErr(e, true); }
  }
}
function openLightbox(src){ if (!src) return; $('#lb-img').src = src; $('#lightbox').hidden = false; }

/* ---------- pages (tabs) ---------- */
const GPAGES = [['grade','오늘','main'],['lessons','특별수업','lessons'],['tasks','할 일','tasks'],['notices','협의·공지','notices'],['links','수업자료','links'],['ops','운영자료','ops'],['budget','예산','budget'],['roster','명부','roster'],['survey','수요조사','survey']];
const MPAGES = [['me','학급일지','day'],['me-plan','수업 계획','plan'],['me-eval','평가','eval'],['me-roster','학생명부','roster'],['me-todo','할 일','todo'],['me-stu','학생별','stu'],['me-cns','상담일지','cns'],['me-att','출석부','att'],['me-sheet','체크리스트','sheet'],['me-tt','시간표','tt'],['me-budget','예산','budget'],['me-ops','자료','mops']];
const JPAGES = [['me','수업일지','jday'],['me-jprog','진도표','jprog'],['me-jcls','반별 명렬','jcls'],['me-jtt','시간표·시수','jtt'],['me-todo','할 일','todo'],['me-cns','상담일지','cns'],['me-budget','예산','budget'],['me-ops','자료','mops']];
const isJD = () => !!(S.profile && S.profile.role === 'jd');
const curMP = () => isJD() ? JPAGES : MPAGES;
const PAGE_DESC = {
  lessons:'강사 수업·장학·검사처럼 반마다 시간을 정하는 일정을 모아요. 전담 시간, 다른 특별 수업과 겹치면 빨갛게 알려 줘요.',
  main:'학년 선생님들이 함께 보고 고치는 곳이에요. 학생 개인 정보는 여기 적지 말아 주세요.',
  calendar:'날짜를 누르면 그날 학년 일정과 할 일이 옆에 열려요.',
  tasks:'누가, 무엇을, 언제까지 하는지 학년이 함께 봐요.',
  notices:'협의 결과와 학년 안내를 쌓아 두는 곳이에요.',
  daily:'날짜를 넘기며 학년 일일계획과 알림장을 써요.',
  links:'수업에 쓰는 자료 사이트와 영상 링크예요. 과목별로 나눠 봐요.',
  ops:'학교 운영 안내, 복무·결재, 문서 양식, 업무 자료를 모아 두는 곳이에요.',
  budget:'학년 예산과 반별(학급) 예산을 함께 관리해요. 쓴 돈을 적으면 잔액이 바로 바뀌어요.',
  roster:'반별 학생 명부예요. 스프레드시트에서 복사해 붙이면 반별로 나뉘어 들어가요.',
  tab:'학년 선생님 모두가 같은 표를 보고 고쳐요. 메인 페이지와 같은 기록을 써요.'
};
const routeOf = h => (h || '').replace(/^#/, '') || 'grade';
function go(r){
  if (routeOf(location.hash) !== r){ try { history.pushState(null, '', '#' + r); } catch (e){ try { location.hash = r; } catch (e2) {} } }
  if (S.route !== r || routeOf(location.hash) !== r) applyRoute(r);
}
document.addEventListener('click', e => {
  const a = e.target.closest('a[href^="#"]');
  if (!a || e.ctrlKey || e.metaKey || e.shiftKey) return;
  e.preventDefault();
  go(a.getAttribute('href').slice(1) || 'grade');
}, true);
const sortedTabs = () => S.tabs.slice().sort((a, b) => (a.createdAt || 0) - (b.createdAt || 0));
/* 나의 공간 탭: 나만 보는 표 (data/users/나/tabs). 학년 탭과 같은 화면을 써요 */
const sortedMTabs = () => (S.mtabs || []).slice().sort((a, b) => (a.createdAt || 0) - (b.createdAt || 0));
const tabBase = () => S.tabMine ? `${PROFILE()}/tabs` : 'tabs';
const curTabs = () => S.tabMine ? (S.mtabs || []) : (S.tabs || []);
const tabCan = () => S.tabMine ? !!(S.db && S.uid) : S.canWrite;
const inTabView = () => (S.space === 'grade' && S.page === 'tab') || (S.space === 'me' && S.meTab === 'ctab');
function placeTabCard(){
  const card = document.querySelector('.card.pg-tab'), home = $('#pg-tab-home'), slot = $('#p-ctab'); if (!card || !home || !slot) return;
  if (S.space === 'me' && S.meTab === 'ctab'){ if (card.parentElement !== slot) slot.appendChild(card); card.hidden = false; }
  else { if (card.parentElement === slot) home.after(card); card.hidden = !(S.space === 'grade' && S.page === 'tab'); }
  $('#row-add-hint').textContent = S.tabMine ? '칸에 적고 다른 칸으로 넘어가면 저장돼요. 나만 보는 표예요.' : '칸에 적고 다른 칸으로 넘어가면 저장돼요. 학년 선생님 모두에게 같은 표가 보여요.';
}
function applyRoute(r){
  fitSoon();
  let space = 'grade', page = 'main';
  if (r === 'me-jles'){ JV.set('detail'); r = 'me'; try { history.replaceState(null, '', '#me'); } catch (e){} }
  let m = curMP().find(x => x[0] === r); const g = GPAGES.find(x => x[0] === r);
  let redirected = false;
  if (!m && (MPAGES.concat(JPAGES)).some(x => x[0] === r)){ if (!S.profileLoaded && !S.pendDone) S.pendRoute = r; r = 'me'; m = curMP()[0]; redirected = true; try { history.replaceState(null, '', '#me'); } catch (e){} }
  if (m){ space = 'me'; S.meTab = m[2]; }
  else if (g){ page = g[2]; if (r === 'links') S.linkSubj = 'all'; }
  else if (r === 'daily' || r === 'calendar'){ r = 'grade'; try { history.replaceState(null, '', '#grade'); } catch (e){} } /* 달력 탭은 첫 화면으로 합침 */
  else if (/^links-[a-z]+$/.test(r) && SUBJ.some(x => 'links-' + x[0] === r)){ page = 'links'; S.linkSubj = r.slice(6); }
  else if (/^t-[A-Za-z0-9_-]+$/.test(r)){ page = 'tab'; if (S.tabId !== r.slice(2) || S.tabMine){ S.tabMine = false; S.tabId = r.slice(2); listenRows(); } }
  else if (/^m-[A-Za-z0-9_-]+$/.test(r)){ space = 'me'; S.meTab = 'ctab'; if (S.tabId !== r.slice(2) || !S.tabMine){ S.tabMine = true; S.tabId = r.slice(2); listenRows(); } }
  else r = 'grade';
  const changed = S.route !== r;
  S.route = r; S.space = space; S.page = page;
  /* 새로고침해도 보던 곳으로 돌아오게 기억해 둬요 */
  if (!redirected){ try { localStorage.setItem('gyomu.lastRoute', r); } catch (e){} }
  document.body.dataset.space = space;
  document.body.dataset.page = space === 'me' ? 'me' : page;
  try { placeGmemo(); mgHost(); } catch (e){}
  $('#v-grade').hidden = space !== 'grade'; $('#v-me').hidden = space !== 'me';
  $('#sw-grade').setAttribute('aria-pressed', space === 'grade'); $('#sw-me').setAttribute('aria-pressed', space === 'me');
  try { if (!gColsWant()) gColsRestore(); } catch (e){}
  $$('#v-grade .pg').forEach(el => { el.hidden = !el.classList.contains('pg-' + page); });
  placeTabCard();
  renderStrip(); renderPageHead();
  if (space === 'me') renderMe();
  else { renderCal(); renderDay(); if (page === 'tab') renderTabPage(); if (page === 'ops') renderOps(); if (page === 'lessons') renderLessons(); if (page === 'survey') renderSurvey(); if (page === 'banpy') renderBanpy(); if (page === 'links' || page === 'main') renderLinks(); if (page === 'notices' || page === 'main'){ renderNotices(); resolveNames(); } if (page === 'budget' && BUD.g) BUD.g.render(); if (page === 'roster' && ROS.g) ROS.g.render(); }
  if (changed) window.scrollTo(0, 0);
}
/* 순서 옮기기: ↑↓ 한 칸, ⤒⤓ 맨 위·맨 아래 */
function moveIn(arr, i, d){ const a = arr.slice(); if (i < 0) return a; const [x] = a.splice(i, 1); const j = d === 'top' ? 0 : d === 'bottom' ? a.length : Math.max(0, Math.min(a.length, i + +d)); a.splice(j, 0, x); return a; }
const mvBtns = (attr, k, i, n, name) => `<button type="button" class="btn small mv" ${attr}="${esc(k)}" data-d="top" ${i === 0 ? 'disabled' : ''} aria-label="${esc(name)} 맨 위로" title="맨 위로">⤒</button><button type="button" class="btn small mv" ${attr}="${esc(k)}" data-d="-1" ${i === 0 ? 'disabled' : ''} aria-label="${esc(name)} 앞으로" title="한 칸 위로">↑</button><button type="button" class="btn small mv" ${attr}="${esc(k)}" data-d="1" ${i === n - 1 ? 'disabled' : ''} aria-label="${esc(name)} 뒤로" title="한 칸 아래로">↓</button><button type="button" class="btn small mv" ${attr}="${esc(k)}" data-d="bottom" ${i === n - 1 ? 'disabled' : ''} aria-label="${esc(name)} 맨 아래로" title="맨 아래로">⤓</button>`;
/* 탭 숨기기·순서: 선생님마다 따로 기억해요 (다른 선생님 화면은 그대로) */
const tabPrefKey = () => S.space === 'grade' ? 'grade' : (isJD() ? 'jd' : 'me');
function tabItems(space){
  let items;
  if (space === 'grade') items = GPAGES.map(([r, n]) => ({key:r, href:r, name:pgName('grade', r, n), base:true})).concat(sortedTabs().map(t => ({key:'t:' + t.id, href:'t-' + t.id, name:t.name || '이름 없는 탭', base:false})));
  else items = curMP().filter(x => x[0] !== 'me-stu').map(([r, n]) => ({key:r, href:r, name:pgName('me', r, n), base:true})).concat(sortedMTabs().map(t => ({key:'m:' + t.id, href:'m-' + t.id, name:t.name || '이름 없는 탭', base:false})));
  const pf = ((S.profile || {}).tabPrefs || {})[space === 'grade' ? 'grade' : (isJD() ? 'jd' : 'me')] || {};
  /* 2.20: 명부를 평가 바로 뒤로 (탭 순서를 바꿔 둔 선생님도 한 번 옮겨 줘요) */
  if (space !== 'grade' && !isJD() && pf.order && pf.order.length && !pf.v220 && S.uid){
    const o = pf.order.filter(k => k !== 'me-roster'), at = o.indexOf('me-eval');
    o.splice(at < 0 ? o.length : at + 1, 0, 'me-roster');
    const tp = Object.assign({}, S.profile.tabPrefs || {}); tp.me = Object.assign({}, pf, {order:o, v220:true}); S.profile.tabPrefs = tp; saveProfile();
    return tabItems(space);
  }
  const ord = pf.order || [], hid = new Set(pf.hidden || []);
  const pos = k => { const i = ord.indexOf(k); return i < 0 ? 1e4 : i; };
  items.forEach((x, i) => { x.i = i; x.hidden = hid.has(x.key) && i > 0; });
  if (ord.length) items.sort((a, b) => (pos(a.key) - pos(b.key)) || (a.i - b.i));
  return {items, custom:!!(ord.length || hid.size)};
}
function saveTabPrefs(items){
  const k = tabPrefKey(), tp = Object.assign({}, S.profile.tabPrefs || {});
  tp[k] = {order:items.map(x => x.key), hidden:items.filter(x => x.hidden).map(x => x.key), v220:true};
  S.profile.tabPrefs = tp; saveProfile(); renderStrip(); renderTabArrange();
}
/* 과목 숨기기·순서: 내 화면에만 */
function subjPref(){ return (((S.profile || {}).tabPrefs || {}).subj) || {}; }
function subjOrdered(){ const ord = subjPref().order || [], pos = k => { const i = ord.indexOf(k); return i < 0 ? 1e4 : i; }; const gn = +gradeNum(), fit = k => !(k === 'prac' && gn < 5) && !(k === 'int' && gn > 2); return SUBJ.filter(x => fit(x[0])).map((x, i) => [x, i]).sort((a, b) => (pos(a[0][0]) - pos(b[0][0])) || (a[1] - b[1])).map(x => x[0]); }
function saveSubjPref(order, hidden){ const tp = Object.assign({}, S.profile.tabPrefs || {}); tp.subj = {order, hidden}; S.profile.tabPrefs = tp; saveProfile(); renderSubjArrange(); renderLinks(); }
function renderSubjArrange(){
  const hid = new Set(subjPref().hidden || []), list = subjOrdered();
  $('#sa-list').innerHTML = list.map(([k, n], i) => `<div class="ta-row ${hid.has(k) ? 'off' : ''}"><label class="ta-name"><input type="checkbox" data-sah="${k}" ${hid.has(k) ? '' : 'checked'}> ${esc(n)}</label>${mvBtns('data-samv', k, i, list.length, n)}</div>`).join('');
}
$('#link-subj').addEventListener('click', e => { if (e.target.id !== 'subj-arr') return; $('#dlg-subj').hidden = false; renderSubjArrange(); });
$('#dlg-subj').addEventListener('change', e => {
  const c = e.target.closest('[data-sah]'); if (!c) return;
  const hid = new Set(subjPref().hidden || []);
  c.checked ? hid.delete(c.dataset.sah) : hid.add(c.dataset.sah);
  saveSubjPref(subjOrdered().map(x => x[0]), [...hid]);
});
$('#dlg-subj').addEventListener('click', e => {
  const bt = e.target.closest('[data-samv]');
  if (bt){ const o0 = subjOrdered().map(x => x[0]), i = o0.indexOf(bt.dataset.samv); if (i < 0) return; saveSubjPref(moveIn(o0, i, bt.dataset.d), subjPref().hidden || []); const nb = $(`#sa-list [data-samv="${bt.dataset.samv}"][data-d="${bt.dataset.d}"]`); if (nb && !nb.disabled) nb.focus(); return; }
  if (e.target.id === 'sa-reset'){ const tp = Object.assign({}, S.profile.tabPrefs || {}); delete tp.subj; S.profile.tabPrefs = tp; saveProfile(); renderSubjArrange(); renderLinks(); toast('과목을 처음대로 돌렸어요.'); }
});
function renderTabArrange(){
  const box = $('#ta-list'); if (!box || $('#dlg-tabs').hidden) return;
  const {items} = tabItems(S.space);
  box.innerHTML = items.map((x, i) => `<div class="ta-row ${x.hidden ? 'off' : ''}">
    <label class="ta-name"><input type="checkbox" data-tah="${esc(x.key)}" ${x.hidden ? '' : 'checked'} ${x.i === 0 ? 'disabled title="첫 탭은 숨길 수 없어요"' : ''}> ${esc(x.name)}${x.base ? '' : ' <small class="hint">학년 탭</small>'}</label>
    ${mvBtns('data-tamv', x.key, i, items.length, x.name)}</div>`).join('');
}
$('#dlg-tabs').addEventListener('change', e => {
  const c = e.target.closest('[data-tah]'); if (!c) return;
  const {items} = tabItems(S.space), x = items.find(y => y.key === c.dataset.tah); if (!x) return;
  x.hidden = !c.checked; saveTabPrefs(items);
});
$('#dlg-tabs').addEventListener('click', e => {
  const b = e.target.closest('[data-tamv]');
  if (b){ const {items} = tabItems(S.space), i = items.findIndex(y => y.key === b.dataset.tamv); if (i < 0) return; saveTabPrefs(moveIn(items, i, b.dataset.d)); const nb = $(`#ta-list [data-tamv="${CSS.escape(b.dataset.tamv)}"][data-d="${b.dataset.d}"]`); if (nb && !nb.disabled) nb.focus(); return; }
  if (e.target.id === 'ta-reset'){ const tp = Object.assign({}, S.profile.tabPrefs || {}); delete tp[tabPrefKey()]; S.profile.tabPrefs = tp; saveProfile(); renderStrip(); renderTabArrange(); toast('탭을 처음 순서로 돌렸어요.'); }
});
function renderStrip(){
  const cur = S.route;
  const {items, custom} = tabItems(S.space);
  const isCur = x => cur === x.href || (x.href === 'links' && /^links-/.test(cur)) || (x.href === 'me-roster' && cur === 'me-stu');
  const sp = S.space === 'grade' ? 'grade' : 'me';
  let h = '', prevBase = true;
  items.filter(x => !x.hidden || isCur(x)).forEach(x => {
    if (!custom && prevBase && !x.base) h += '<span class="stab-sep"></span>';
    prevBase = x.base;
    const badge = x.key === 'survey' && sp === 'grade' ? svTodo().length : 0;
    h += `<a class="stab" href="#${esc(x.href)}" data-ren="${esc(x.key)}" title="두 번 누르거나 오른쪽 클릭하면 이름을 바꿔요" ${isCur(x) ? 'aria-current="page"' : ''}>${esc(x.name)}${badge ? ` <span class="tab-badge" title="내가 아직 답하지 않은 수요조사">${badge}</span>` : ''}</a>`;
  });
  if (sp === 'grade' ? S.canWrite : (S.uid && !S.arc)) h += '<button type="button" class="stab add" data-act="newtab">+ 새 탭</button>';
  if (S.uid) h += '<button type="button" class="stab add ta-open" data-act="tabarrange" title="탭 숨기기·순서 바꾸기">탭 정리</button>';
  if (S.renaming) return;
  $('#sheetbar').innerHTML = h;
  const c = $('#sheetbar [aria-current]');
  if (c){ const bar = $('#sheetbar'); const l = c.offsetLeft - bar.offsetLeft; if (l < bar.scrollLeft || l + c.offsetWidth > bar.scrollLeft + bar.clientWidth) bar.scrollLeft = l - 24; }
}
function termEnd(){
  const k = ymd(today()), c = [];
  ((S.ttplan && S.ttplan.terms) || []).forEach(t => (t.weeks || []).forEach(w => (w.events || []).forEach(e => { if (/방학식|종업식|졸업식/.test(e.text)) c.push({date:e.date, name:e.text}); })));
  (S.events || []).forEach(e => { if (/방학식|종업식/.test(e.title || '')) c.push({date:e.date, name:(e.title || '').replace(/^\[학사\]\s*/, '')}); });
  const fut = c.filter(x => x.date >= k).sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : (/방학/.test(b.name) ? 1 : -1));
  return fut[0] || null;
}
function termCountdown(){
  const e = termEnd(); if (!e) return '';
  const k = ymd(today()), d = fromYmd(e.date), dd = dayDiff(e.date);
  let n = 0; for (let x = today(); ymd(x) <= e.date; x = addDays(x, 1)) if (isSchoolDay(ymd(x))) n++;
  const vac = /겨울|종업/.test(e.name) ? '겨울방학' : /여름/.test(e.name) ? '여름방학' : '방학';
  return `<span class="cd-i">이번 학기 등교일 <b>${n}일</b> 남음</span><span class="cd-i">${vac} <b>${d.getMonth() + 1}월 ${d.getDate()}일(${WD[d.getDay()]})</b> ${esc(e.name)}</span><span class="cd-i dday">${dd === 0 ? 'D-DAY' : 'D-' + dd}</span>`;
}
function renderPageHead(){
  const g = S.settings.gradeName || '학년';
  let title = `${g} 공간`;
  if (S.page === 'tab'){ const t = S.tabs.find(x => x.id === S.tabId); title = t ? t.name : `${g} 탭`; }
  else if (S.page !== 'main'){ const p = GPAGES.find(x => x[2] === S.page); title = `${g} · ${p ? pgName('grade', p[0], p[1]) : ''}${S.page === 'links' && S.linkSubj && S.linkSubj !== 'all' ? ' · ' + subjName(S.linkSubj) : ''}`; }
  $('#g-heading').textContent = title;
  if (S.page === 'main'){ const n = svTodo().length; const t = (n ? `<a class="cd-i sv-due" href="#survey">답할 수요조사 <b>${n}개</b> →</a>` : '') + termCountdown(); $('#g-desc').innerHTML = t; $('#g-desc').classList.toggle('cd', !!t); }
  else { $('#g-desc').textContent = PAGE_DESC[S.page] || ''; $('#g-desc').classList.remove('cd'); }
}

/* ---------- custom grade tabs ---------- */
const TYPE_LABEL = {text:'글', number:'숫자', date:'날짜', check:'체크', image:'사진'};
const cid = () => 'c' + Math.random().toString(36).slice(2, 8);
const TEMPLATES = [
  {key:'blank', name:'빈 표', desc:'항목 · 내용 · 메모', cols:[['항목','text'],['내용','text'],['메모','text']]},
  {key:'budget', name:'예산', desc:'날짜 · 항목 · 금액 · 집행', cols:[['날짜','date'],['항목','text'],['금액','number'],['집행','check'],['비고','text']]},
  {key:'supply', name:'학습준비물', desc:'준비물 · 수량 · 신청 반', cols:[['준비물','text'],['수량','number'],['신청 반','text'],['신청함','check'],['비고','text']]},
  {key:'check', name:'체크리스트', desc:'할 일 · 담당 · 마감', cols:[['할 일','text'],['담당','text'],['마감','date'],['끝냄','check']]},
  {key:'minutes', name:'협의록', desc:'날짜 · 안건 · 결정', cols:[['날짜','date'],['안건','text'],['결정한 것','text'],['담당','text']]},
  {key:'routine', name:'수업·놀이 루틴', desc:'이름 · 방법 · 준비물', cols:[['이름','text'],['방법','text'],['준비물','text'],['링크','text']]}
];
function listenRows(){
  if (!S.db || !S.tabId) return;
  if (S.unsubRows) S.unsubRows();
  const id = S.tabId; S.rows = [];
  S.unsubRows = S.db.collection(`${tabBase()}/${id}/rows`).onSnapshot(snap => {
    if (id !== S.tabId) return;
    S.rows = docs(snap); renderTabPage();
  }, () => {});
}
function renderTabList(){
  const tabs = sortedTabs();
  $('#tablist').innerHTML = tabs.length ? tabs.map(t => `<div class="li"><div class="main"><a class="title" href="#t-${esc(t.id)}" style="color:var(--accent)">${esc(t.name || '이름 없는 탭')}</a>
    <div class="meta">${(t.cols || []).filter(c => !c.hidden).map(c => esc(c.name)).join(' · ')}</div></div>${S.canWrite ? `<div class="acts">${IC_X(`data-tab-del="${esc(t.id)}"`)}</div>` : ''}</div>`).join('')
    : '<p class="empty">예산, 학습준비물, 협의록처럼 학년이 함께 채우는 표를 탭으로 만들어 보세요. 위 탭 막대에 하나씩 생겨요.</p>';
}
function cellVal(r, c){ const v = (r.cells || {})[c.id]; return v === undefined || v === null ? '' : v; }
function renderTabPage(){
  if (!inTabView()) return;
  if (!S.tabMine) renderPageHead();
  const t = curTabs().find(x => x.id === S.tabId);
  if (!t){
    $('#tab-title').textContent = S.pending.has(S.tabMine ? 'mtabs' : 'tabs') || !S.db ? '불러오는 중…' : '없는 탭이에요';
    $('#tab-count').textContent = '';
    $('#tab-table').innerHTML = '<p class="empty">이 탭은 지워졌거나 아직 불러오지 못했어요. 위 탭 막대에서 다른 탭을 골라 주세요.</p>';
    $('#tab-edit').hidden = true; $('#tab-del').hidden = true; $('#row-add').hidden = true; $('#tab-addimg').hidden = true; $('#tab-budget').innerHTML = ''; return;
  }
  $('#tab-edit').hidden = false; $('#tab-del').hidden = false; $('#row-add').hidden = false;
  { const tb = curTabs().find(x => x.id === S.tabId); $('#tab-addimg').hidden = !tb || (tb.cols || []).some(c => c.type === 'image' && !c.hidden); }
  renderBudget(t);
  $('#tab-title').textContent = t.name;
  const ae = document.activeElement;
  if (ae && ae.matches('input') && ae.closest('#tab-table')) return;
  const cols = (t.cols || []).filter(c => !c.hidden);
  const rows = S.rows.slice().sort((a, b) => (a.order || 0) - (b.order || 0));
  $('#tab-count').textContent = `${rows.length}줄`;
  if (!cols.length){ $('#tab-table').innerHTML = '<p class="empty">보이는 열이 없어요. "탭·열 고치기"에서 열을 추가하거나 되살려 주세요.</p>'; return; }
  const dis = tabCan() ? '' : 'disabled';
  const head = `<tr><th class="idx">#</th>${cols.map(c => `<th>${esc(c.name)}<small>${TYPE_LABEL[c.type] || ''}</small></th>`).join('')}${tabCan() ? '<th class="del"></th>' : ''}</tr>`;
  const body = rows.map((r, i) => `<tr><td class="idx">${i + 1}</td>${cols.map(c => {
    const v = cellVal(r, c), a = `data-row="${esc(r.id)}" data-col="${esc(c.id)}" id="c-${esc(r.id)}-${esc(c.id)}" aria-label="${i + 1}번째 줄 ${esc(c.name)}"`;
    if (c.type === 'check') return `<td class="ck"><button type="button" class="tick" data-act="cell-tick" ${a} ${dis}>${v ? '✓' : ''}</button></td>`;
    if (c.type === 'number') return `<td><input type="number" inputmode="decimal" ${a} value="${esc(v)}" ${dis}></td>`;
    if (c.type === 'date') return `<td><input type="date" ${a} value="${esc(v)}" ${dis}></td>`;
    if (c.type === 'image'){
      const refs = Array.isArray(v) ? v : [];
      return `<td><div class="imgcell" ${tabCan() ? 'tabindex="0"' : ''} data-row="${esc(r.id)}" data-col="${esc(c.id)}" aria-label="${i + 1}번째 줄 ${esc(c.name)}. 사진을 붙여넣거나 눌러서 고르세요">${thumbsHtml(refs, tabCan() ? `cell|${r.id}|${c.id}` : '')}${refs.length ? '' : `<span class="ph">${tabCan() ? '눌러서 고르거나 Ctrl+V' : ''}</span>`}</div></td>`;
    }
    return `<td><input type="text" ${a} value="${esc(v)}" ${dis}></td>`;
  }).join('')}${tabCan() ? `<td class="del"><button type="button" class="xrow ${S.armed === 'row:' + r.id ? 'armed' : ''}" data-act="row-del" data-id="${esc(r.id)}" aria-label="${i + 1}번째 줄 지우기">${S.armed === 'row:' + r.id ? '지우기?' : '×'}</button></td>` : ''}</tr>`).join('');
  const needFoot = cols.some(c => c.type === 'number' || c.type === 'check');
  const foot = needFoot ? `<tfoot><tr><td class="idx">합계</td>${cols.map(c => {
    if (c.type === 'number'){ const sum = rows.reduce((s, r) => s + (Number(cellVal(r, c)) || 0), 0); return `<td class="num">${sum.toLocaleString('ko-KR')}</td>`; }
    if (c.type === 'check') return `<td style="text-align:center">${rows.filter(r => cellVal(r, c)).length}/${rows.length}</td>`;
    return '<td></td>';
  }).join('')}${tabCan() ? '<td></td>' : ''}</tr></tfoot>` : '';
  $('#tab-table').innerHTML = `<div class="tablewrap"><table class="grid"><thead>${head}</thead><tbody>${body || `<tr><td colspan="${cols.length + 2}" class="hint" style="padding:14px">아직 줄이 없어요. 아래 "+ 줄 추가"를 눌러 주세요.</td></tr>`}</tbody>${foot}</table></div>`;
  if (S.focusRow){
    const f = $(`#tab-table input[data-row="${S.focusRow}"]`) || $(`#tab-table button[data-row="${S.focusRow}"]`);
    if (f){ S.focusRow = null; f.focus(); }
  }
}
function renderTplPicker(){
  $('#nt-tpls').innerHTML = TEMPLATES.map(t => `<button type="button" data-tpl="${t.key}" aria-pressed="${S.newTpl === t.key}">${t.name}<small>${t.desc}</small></button>`).join('');
}
function openNewTab(){
  S.newTabMine = S.space === 'me';
  if (S.newTabMine ? !(S.db && S.uid) : (!S.db || !S.canWrite)){ toast(S.newTabMine ? '로그인한 상태로 열어야 탭을 만들 수 있어요.' : '학년 탭을 만들려면 편집 권한이 필요해요.'); return; }
  $('#nt-form h2').textContent = S.newTabMine ? '나의 공간 새 탭 (나만 봐요)' : '새 학년 탭 (동학년 모두 봐요)';
  S.newTpl = 'blank'; $('#nt-name').value = ''; renderTplPicker(); openDlg('#dlg-newtab');
}
function syncEditCols(){
  (S.editCols || []).forEach((c, i) => {
    const n = $('#tbc-name-' + i), t = $('#tbc-type-' + i);
    if (n) c.name = n.value.trim() || c.name; if (t) c.type = t.value;
  });
}
function renderEditCols(){
  $('#tb-cols').innerHTML = S.editCols.map((c, i) => `<div class="row ${c.hidden ? 'gone' : ''}">
    <input type="text" id="tbc-name-${i}" value="${esc(c.name)}" aria-label="열 이름" ${c.hidden ? 'disabled' : ''}>
    <select id="tbc-type-${i}" style="width:auto" aria-label="열 종류" ${c.hidden ? 'disabled' : ''}>${Object.entries(TYPE_LABEL).map(([k, v]) => `<option value="${k}" ${c.type === k ? 'selected' : ''}>${v}</option>`).join('')}</select>
    <button type="button" class="btn small" data-colx="${i}">${c.hidden ? '되살리기' : '빼기'}</button></div>`).join('');
}

/* ---------- grade render ---------- */
function renderHeader(){
  /* 학년 이름은 불러오기 전엔 비워 둬요 (다른 학년이 잠깐 3학년으로 보이지 않게). 한 번 불러오면 이 기기에 기억해요 */
  const g = S.settings.gradeName || '';
  $('#brand-name').textContent = g ? `${g} 교무수첩` : '교무수첩';
  $('#g-heading').textContent = g ? `${g} 공간` : '학년 공간';
  document.title = g ? `${g} 교무수첩` : '교무수첩';
  const d = today(); $('#brand-date').textContent = `${d.getFullYear()}. ${d.getMonth()+1}. ${d.getDate()}. ${WD[d.getDay()]}요일`;
  $('#me-class').textContent = isJD() ? `${(S.jd && S.jd.subject) || '교과'} 전담` : S.profile.myClass ? `${g} ${clsLabel(S.profile.myClass)}` : '우리 반';
  const ask = $('#cls-ask');
  if (ask){
    ask.hidden = !(S.uid && S.profileLoaded && !S.arc && ((!S.profile.myClass && !isJD()) || S.clsAsk));
    const jb = $('#cls-ask-jd'); if (jb) jb.textContent = isJD() ? '담임으로 바꾸기' : '교과 전담이에요';
    ask.querySelector('b').textContent = isJD() ? '담임 선생님이 되셨나요?' : '몇 반 선생님인가요?';
    if (!ask.hidden && document.activeElement !== $('#cls-ask-sel')) $('#cls-ask-sel').innerHTML = classOptions(S.profile.myClass, false);
  }
  if (typeof renderMotto === 'function') try { renderMotto(); } catch (e){}
}
const EV_KINDS = [['submit','제출'],['event','행사'],['meet','회의·협의'],['work','업무·마감'],['class','수업·평가'],['parent','학부모'],['trip','출장·연수'],['off','휴업·방학'],['etc','기타']];
function guessKind(t){
  t = String(t || '');
  if (/휴업|방학|공휴|재량휴/.test(t)) return 'off';
  if (/협의|회의|위원회|연수회|워크숍/.test(t)) return 'meet';
  if (/출장|연수|교육청|컨설팅/.test(t)) return 'trip';
  if (/학부모|상담주간|총회|공개의 날/.test(t)) return 'parent';
  if (/평가|공개수업|수업 공개|진단|시험/.test(t)) return 'class';
  if (/제출|회신|수합|올리기|내기/.test(t)) return 'submit';
  if (/마감|까지|입력|보고|신청/.test(t)) return 'work';
  if (/행사|축제|운동회|체험|학예|입학|졸업|소풍|발표회|대회|식$|기념일|임장/.test(t)) return 'event';
  return 'etc';
}
const evKind = e => (EV_KINDS.some(k => k[0] === e.kind) ? e.kind : guessKind(e.title));
const tkKind = t => (EV_KINDS.some(k => k[0] === t.kind) ? t.kind : guessKind(t.title));
const kindName = k => (EV_KINDS.find(x => x[0] === k) || ['', '기타'])[1];
/* 고르기 단추는 자주 쓰는 것만 (나머지 색은 '자동'이 내용을 보고 정해요) */
const KIND_PICK = ['submit', 'event', 'meet', 'work', 'trip', 'etc'];
function renderKindPick(){
  const el = $('#ga-kind'); if (!el) return;
  el.hidden = false;
  const cur = S.gaKind || 'auto';
  el.innerHTML = `<button type="button" data-kind="auto" aria-pressed="${cur === 'auto'}" title="내용을 보고 색을 정해요">자동</button>` + EV_KINDS.filter(([k]) => KIND_PICK.includes(k) || k === cur).map(([k, n]) => `<button type="button" class="k-${k}" data-kind="${k}" aria-pressed="${cur === k}" title="${n}"><i></i>${n.split('·')[0]}</button>`).join('');
  const ex = renderKindPick.ex = renderKindPick.ex || $('.addcard .ga-ex'); if (ex) el.appendChild(ex); /* 공문에서 뽑기는 '기타' 바로 옆에 */
}
function renderCal(){
  const m = S.month, wk = S.calView === 'week';
  $$('#cal-view button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === (wk ? 'week' : 'month')));
  $('#cal-prev').setAttribute('aria-label', wk ? '지난주' : '지난달'); $('#cal-next').setAttribute('aria-label', wk ? '다음 주' : '다음 달');
  $('#cal').classList.toggle('week', wk);
  $('#cal-legend').innerHTML = EV_KINDS.map(([k, n]) => `<span class="k-${k}"><i></i>${n}</span>`).join('');
  let start, weeks;
  if (wk){ const sd = fromYmd(S.selDate); start = addDays(sd, -sd.getDay()); weeks = 1; const e = addDays(start, 6); $('#cal-title').textContent = `${start.getMonth() + 1}.${start.getDate()} ~ ${e.getMonth() + 1}.${e.getDate()}`; }
  else { $('#cal-title').textContent = `${m.getFullYear()}. ${pad(m.getMonth()+1)}`; start = addDays(m, -m.getDay()); weeks = addDays(start, 35).getMonth() === m.getMonth() ? 6 : 5; }
  const tdy = ymd(today());
  let h = '<div class="cal-head">' + [...WD].map((w, i) => `<div class="${i === 0 ? 'sun' : i === 6 ? 'sat' : ''}">${w}</div>`).join('') + '</div><div class="cal-body">';
  for (let i = 0; i < weeks * 7; i++){
    const d = addDays(start, i), k = ymd(d), hol = HOLIDAYS[k];
    const evAll = evOn(k), multi = evAll.filter(e => e.end && e.end > e.date).sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : (a.id < b.id ? -1 : 1));
    const evs = evAll.filter(e => !(e.end && e.end > e.date)).sort(byTime);
    const tks = S.tasks.filter(t => t.due === k);
    const items = [
      ...multi.map(e => { const st = k === e.date || d.getDay() === 0, en = k === e.end || d.getDay() === 6; return `<span class="it ev span k-${evKind(e)} ${st ? 'ss' : ''} ${en ? 'se' : ''} ${e.done ? 'done' : ''}" title="${esc(evSpan(e) + ' ' + e.title)}">${st ? esc(e.title) : '&nbsp;'}</span>`; }),
      ...evs.map(e => wk ? `<span class="it ev k-${evKind(e)} ${e.done ? 'done' : ''}">${e.time ? `<small>${e.time}</small> ` : ''}${esc(e.title)}</span>` : `<span class="it ev k-${evKind(e)} ${e.done ? 'done' : ''}" title="${esc((e.time ? e.time + ' ' : '') + e.title)}">${esc(e.title)}${e.time ? `<small> ${e.time}</small>` : ''}</span>`),
      ...tks.map(t => `<span class="it tk k-${tkKind(t)} ${t.done ? 'done' : ''}" title="${esc(kindName(tkKind(t)) + ' · ' + t.title)}">${t.done ? '☑' : '☐'} ${esc(t.title)}</span>`),
      ...Object.entries(lsOn(k).reduce((m, l) => { (m[l.prog] = m[l.prog] || []).push(l); return m; }, {})).map(([p, ls]) => `<span class="it ls" title="${esc(p + ' · ' + ls.map(l => clsLabel(l.cls) + ' ' + lsPerLabel(l.pers)).join(', '))}">${esc(p)} ${wk ? ls.map(l => esc(clsLabel(l.cls)) + ' ' + l.pers.join(',')).join(' · ') : ls.length + '반'}</span>`)
    ];
    const cls = ['cell', !wk && d.getMonth() !== m.getMonth() ? 'out' : '', k === tdy ? 'today' : '', k === S.selDate ? 'sel' : '',
      (d.getDay() === 0 || hol) ? 'red' : d.getDay() === 6 ? 'blue' : ''].join(' ');
    const label = `${d.getMonth()+1}월 ${d.getDate()}일${hol ? ' ' + hol : ''}, 일정 ${evAll.length}개, 할 일 ${tks.length}개`;
    h += `<button type="button" class="${cls}" data-date="${k}" aria-label="${esc(label)}"><span class="dnum">${d.getDate()}</span>${hol ? `<span class="hol">${hol}</span>` : ''}${wk ? items.join('') : items.slice(0, 3).join('')}${!wk && items.length > 3 ? `<span class="more">+${items.length - 3}</span>` : ''}<span class="dots">${evAll.slice(0,3).map(() => '<i></i>').join('')}${tks.slice(0,2).map(() => '<i class="t"></i>').join('')}</span></button>`;
  }
  $('#cal').innerHTML = h + '</div>';
}
function dueLabel(t){
  if (!t.due) return '';
  const n = dayDiff(t.due);
  if (t.done) return `<span class="mono">${fmtMD(t.due)}</span>`;
  if (n < 0) return `<span class="chip red">${fmtMD(t.due)} · ${-n}일 지남</span>`;
  if (n === 0) return `<span class="chip red">오늘까지</span>`;
  return `<span class="chip">${fmtMD(t.due)} · D-${n}</span>`;
}
function taskRow(t){
  const del = S.armed === 'task:' + t.id;
  return `<div class="li ${t.done ? 'done' : ''}">
    <button type="button" class="chk ${t.done ? 'on' : ''}" data-act="task-toggle" data-id="${t.id}" aria-label="${t.done ? '안 끝낸 일로 되돌리기' : '끝냄'}" ${S.canWrite ? '' : 'disabled'}></button>
    <div class="main">
      <button type="button" class="linkbtn title" data-act="task-edit" data-id="${t.id}"><span class="kdot k-${tkKind(t)}"></span>${esc(t.title)}</button>
      <div class="meta">${t.hold ? '<span class="chip warn">보류</span>' : dueLabel(t)}<span class="chip acc">${esc(clsLabel(t.who || '전체'))}</span>${S.canWrite ? `<select class="ksel" data-tk-kind="${t.id}" aria-label="할 일 색 바꾸기">${EV_KINDS.map(([k, n]) => `<option value="${k}" ${tkKind(t) === k ? 'selected' : ''}>${n}</option>`).join('')}</select>` : `<span class="chip">${kindName(tkKind(t))}</span>`}${t.repeat ? '<span class="chip">매년</span>' : ''}${t.every ? `<span class="chip">↻ ${EVERY_NAME[t.every]}</span>` : ''}${t.hold && S.canWrite ? `<button type="button" class="btn small" data-act="task-hold" data-id="${t.id}">다시 하기</button>` : ''}</div>
      ${t.note ? `<div class="note">${linkify(esc(t.note))}</div>` : ''}
    </div></div>`;
}
function renderTasks(){
  const my = S.profile.myClass;
  let list = S.tasks.slice();
  const f = S.taskFilter;
  if (f === 'open') list = list.filter(t => !t.done && !t.hold);
  if (f === 'hold') list = list.filter(t => !t.done && t.hold);
  if (f === 'mine') list = list.filter(t => !t.done && !t.hold && (t.who === '전체' || !t.who || (my && t.who === my)));
  if (f === 'repeat') list = list.filter(t => t.repeat);
  if (f === 'done') list = list.filter(t => t.done);
  const dk = t => t.due || '9999-99-99';
  list.sort(f === 'done' ? (a, b) => (b.doneAt || 0) - (a.doneAt || 0) : (a, b) => dk(a) < dk(b) ? -1 : dk(a) > dk(b) ? 1 : (a.createdAt || 0) - (b.createdAt || 0));
  $('#task-count').textContent = `남은 일 ${S.tasks.filter(t => !t.done).length}`;
  $('#repeat-tools').hidden = f !== 'repeat';
  let empty = '아직 할 일이 없어요. 바로 위 칸에 "11/27까지 동의서 수합"처럼 적어 보세요.';
  if (f === 'mine' && !my) empty = '나의 공간 → 우리 반 명단에서 맡은 반을 고르면 우리 반 일만 모아 보여요.';
  else if (f === 'mine') empty = `${my}이 맡은 남은 일이 없어요.`;
  else if (f === 'repeat') empty = '"매년"으로 표시한 일이 여기 모여요. 할 일을 눌러 "해마다 돌아오는 일"에 체크해 보세요.';
  else if (f === 'done') empty = '끝낸 일이 아직 없어요.';
  else if (f === 'hold') empty = '보류한 일이 없어요. "끝낼 일"에서 "보류"를 누르면 여기로 빠져요.';
  const subs = S.events.filter(e => evKind(e) === 'submit' && (f === 'done' ? e.done : f === 'repeat' || f === 'hold' ? false : !e.done) && (f !== 'mine' || isMineWho(e.who)));
  const merged = list.map(t => ({t, k:f === 'done' ? -(t.doneAt || 0) : dk(t)})).concat(subs.map(e => ({e, k:f === 'done' ? -(e.doneAt || 0) : e.date}))).sort((a, b) => a.k < b.k ? -1 : a.k > b.k ? 1 : 0);
  const subRow = e => { const n = dayDiff(e.date); return `<div class="li ${e.done ? 'done' : ''}"><button type="button" class="chk ${e.done ? 'on' : ''}" data-act="event-done" data-id="${e.id}" aria-label="${e.done ? '안 낸 것으로 되돌리기' : '제출 끝냄'}" ${S.canWrite ? '' : 'disabled'}></button>
    <div class="main"><div class="title"><span class="kdot k-submit"></span>${esc(e.title)}</div><div class="meta"><span class="chip ksub">제출 ${fmtMD(e.date)}${e.time ? ' ' + e.time : ''}</span>${!e.done && n < 0 ? `<span class="chip red">${-n}일 지남</span>` : ''}<span class="chip acc">${esc(clsLabel(e.who || '전체'))}</span></div></div></div>`; };
  $('#task-count').textContent = `남은 일 ${S.tasks.filter(t => !t.done && !t.hold).length + S.events.filter(e => evKind(e) === 'submit' && !e.done).length}`;
  $('#tasks').innerHTML = merged.length ? merged.map(x => x.t ? taskRow(x.t) : subRow(x.e)).join('') : `<p class="empty">${empty}</p>`;
}
function renderNotices(){
  const ae = document.activeElement;
  if (ae && $('#notices').contains(ae) && ae.matches('input, textarea')){ S.noticeLater = true; return; }
  S.noticeLater = false;
  const allN = S.notices;
  const usedK = NK.filter(k => allN.some(n => nkOf(n) === k));
  if (S.nk && S.nk !== 'all' && !usedK.includes(S.nk)) S.nk = 'all';
  $('#nk-tabs').hidden = usedK.length < 2;
  $('#nk-tabs').innerHTML = [['all', `전체 <small>${allN.length}</small>`]].concat(usedK.map(k => [k, `${k} <small>${allN.filter(n => nkOf(n) === k).length}</small>`])).map(([k, t]) => `<button type="button" class="stab" data-nk="${k}" ${(S.nk || 'all') === k ? 'aria-current="page"' : ''}>${t}</button>`).join('');
  if ($('#n-kind') && !$('#n-kind').options.length) $('#n-kind').innerHTML = '<option value="auto">알아서</option>' + NK.map(k => `<option>${k}</option>`).join('');
  const listAll = S.notices.filter(n => !S.nk || S.nk === 'all' || nkOf(n) === S.nk).slice().sort((a, b) => (b.pinned ? 1 : 0) - (a.pinned ? 1 : 0) || (b.createdAt || 0) - (a.createdAt || 0));
  const list = listAll.filter(n => !n.done), doneL = listAll.filter(n => n.done).sort((a, b) => (b.doneAt || b.createdAt || 0) - (a.doneAt || a.createdAt || 0));
  $('#notice-count').textContent = list.length ? String(list.length) : '';
  const onMain = S.page === 'main' || !S.page;
  const MAIN_N = 4;
  const shown = onMain ? list.slice(0, MAIN_N) : list;
  const more = list.length - shown.length;
  const nHtml = n => {
    const armed = S.armed === 'notice:' + n.id;
    const canDel = S.canWrite && (!n.createdBy || n.createdBy === S.uid || S.isOwner);
    const doneBtn = S.canWrite ? `<button type="button" class="btn small" data-act="notice-done" data-id="${n.id}" title="${n.done ? '진행 중인 공지로 되돌려요' : '첫 화면에서 빼고 아래 "끝난 공지"로 옮겨요'}">${n.done ? '다시 열기' : '끝남'}</button>` : '';
    return `<div class="li notice ${n.pinned ? 'pinned' : ''} ${n.done ? 'n-isdone' : ''}"><div class="main">
      <div class="title">${n.pinned ? '<span class="pin">고정 </span>' : ''}${nkOf(n) !== '공지' ? `<span class="chip nk">${nkOf(n)}</span> ` : ''}${esc(n.title)}</div>
      ${n.body ? `<div class="body">${linkify(esc(n.body))}</div>` : ''}
      ${n.imgs && n.imgs.length ? `<div class="thumbs">${thumbsHtml(n.imgs)}</div>` : ''}
      <div class="meta">${author(n.createdBy)} · <span class="mono">${n.createdAt ? fmtMD(ymd(new Date(n.createdAt))) : ''}</span>${n.poll ? '<span class="chip main-only">투표</span>' : ''}${(c => c ? `<span class="chip main-only">댓글 ${c}</span>` : '')(Object.values(n.comments || {}).filter(x => x && x.text).length)}</div>
      ${pollHtml(n)}${commentsHtml(n)}
    </div>${canDel ? `<div class="acts">
      <select class="ksel" data-nk-set="${n.id}" aria-label="종류 바꾸기">${NK.map(k => `<option ${nkOf(n) === k ? 'selected' : ''}>${k}</option>`).join('')}</select>
      ${!n.poll && S.canWrite && (n.createdBy === S.uid || S.isOwner) ? `<button type="button" class="btn small" data-act="poll-open" data-id="${n.id}">투표 붙이기</button>` : ''}
      <button type="button" class="btn small" data-act="notice-pin" data-id="${n.id}">${n.pinned ? '고정 풀기' : '고정'}</button>
      ${doneBtn}${IC_X(`data-act="notice-del" data-id="${n.id}"`, armed)}</div>` : doneBtn ? `<div class="acts">${doneBtn}</div>` : ''}</div>`;
  };
  const wasOpen = !!($('#notices .n-done') && $('#notices .n-done').open);
  $('#notices').innerHTML = (list.length ? shown.map(nHtml).join('') : `<p class="empty">${doneL.length ? '진행 중인 공지가 없어요.' : '협의 결과나 학년 안내를 여기 남겨 두면 메신저에서 다시 찾지 않아도 돼요.'}</p>`)
    + (more > 0 ? `<a class="n-more" href="#notices">지난 공지 ${more}개 더 보기 →</a>` : '')
    + (doneL.length ? (onMain ? `<a class="n-more" href="#notices">끝난 공지 ${doneL.length}개 →</a>` : `<details class="n-done" ${wasOpen ? 'open' : ''}><summary>끝난 공지 ${doneL.length}개</summary>${doneL.map(nHtml).join('')}</details>`) : '');
}
const SUBJ = [['kor','국어'],['math','수학'],['soc','사회'],['sci','과학'],['eng','영어'],['mus','음악'],['art','미술'],['pe','체육'],['eth','도덕'],['prac','실과'],['int','통합'],['cre','창체'],['etc','공통·기타']];
const subjName = k => (SUBJ.find(x => x[0] === k) || [null, '공통·기타'])[1];
function guessSubj(t){ t = String(t || ''); const m = [['kor',/국어|받아쓰기|문해|독서|글쓰기/],['math',/수학|연산|분수|도형|구구/],['soc',/사회|지도|역사/],['sci',/과학|실험/],['eng',/영어|english|phonics/i],['mus',/음악|리코더|노래|악기/],['art',/미술|그리기|만들기/],['pe',/체육|놀이체육|줄넘기/],['eth',/도덕|인성/],['cre',/창체|자율|동아리|진로|안전/]].find(([, re]) => re.test(t)); return m ? m[0] : 'etc'; }
function renderLinks(){
  const onPage = S.page === 'links';
  const cur = onPage ? (S.linkSubj || 'all') : 'all';
  const all = S.links.slice().sort((a, b) => (a.createdAt || 0) - (b.createdAt || 0));
  const subjOf = l => l.subj || guessSubj(l.title + ' ' + l.url);
  const list = cur === 'all' ? all : all.filter(l => subjOf(l) === cur);
  const cnt = {}; all.forEach(l => { const k = subjOf(l); cnt[k] = (cnt[k] || 0) + 1; });
  $('#link-subj').hidden = !onPage;
  const subjHid = new Set((((S.profile || {}).tabPrefs || {}).subj || {}).hidden || []);
  if (onPage) $('#link-subj').innerHTML = [['all', '전체']].concat(subjOrdered()).filter(([k]) => !subjHid.has(k) || k === cur).map(([k, n]) => `<a class="stab" href="#${k === 'all' ? 'links' : 'links-' + k}" ${cur === k ? 'aria-current="page"' : ''}>${n}${k === 'all' ? ` <small>${all.length}</small>` : cnt[k] ? ` <small>${cnt[k]}</small>` : ''}</a>`).join('') + (S.uid ? '<button type="button" class="stab add" id="subj-arr" title="과목 숨기기·순서 바꾸기" style="margin-left:auto;color:var(--muted)">과목 정리</button>' : '');
  if (document.activeElement !== $('#l-subj')) $('#l-subj').innerHTML = SUBJ.map(([k, n]) => `<option value="${k}" ${(cur === 'all' ? 'etc' : cur) === k ? 'selected' : ''}>${n}</option>`).join('');
  $('#link-count').textContent = all.length ? String(all.length) : '';
  const unitMode = onPage && cur !== 'all' && cur !== 'etc' && cur !== 'cre';
  $('#unit-bar').hidden = !unitMode; $('#l-addbox').hidden = unitMode;
  if (unitMode){ renderUnits(cur, list); return; }
  const bulk = onPage && S.canWrite && LKB.on;
  const shown = bulk && LKB.noUnit ? list.filter(l => !l.unit) : list;
  const unitTag = l => { if (!l.unit) return '<span class="chip lk-nou">단원 없음</span>'; const [sm, ...rest] = l.unit.split('|'); return `<span class="chip">${gradeNum()}-${esc(sm)} ${esc(rest.join('|'))}</span>`; };
  let bar = '';
  if (onPage && S.canWrite){
    if (!bulk) bar = `<div class="row lkb-open"><span class="grow"></span><button type="button" class="btn small" data-lkb="on">여러 개 한꺼번에 고치기</button></div>`;
    else {
      const us = LKB.subj ? unitList(LKB.subj, LKB.sem) : [];
      const allOn = shown.length && shown.every(l => LKB.sel.has(l.id));
      bar = `<div class="lkb-bar">
        <label class="row" style="gap:5px"><input type="checkbox" data-lkb="all" ${allOn ? 'checked' : ''}> 모두</label>
        <b>${LKB.sel.size}개 골랐어요</b>
        <label class="row hint" style="gap:4px"><input type="checkbox" data-lkb="nounit" ${LKB.noUnit ? 'checked' : ''}> 단원 없는 것만</label>
        <span class="grow"></span>
        <select data-lkb="subj" aria-label="바꿀 과목"><option value="">과목 그대로</option>${SUBJ.map(([k, n]) => `<option value="${k}" ${LKB.subj === k ? 'selected' : ''}>${n}</option>`).join('')}</select>
        <select data-lkb="sem" aria-label="학기" ${LKB.subj ? '' : 'disabled'}>${['1', '2'].map(x => `<option value="${x}" ${LKB.sem === x ? 'selected' : ''}>${gradeNum()}-${x}</option>`).join('')}</select>
        <select data-lkb="unit" aria-label="바꿀 단원" ${LKB.subj ? '' : 'disabled'}><option value="">${LKB.subj ? '단원 그대로' : '과목을 먼저 골라요'}</option>${LKB.subj ? `<option value="__none" ${LKB.unit === '__none' ? 'selected' : ''}>단원 없음으로</option>` + us.map(u => `<option ${LKB.unit === u ? 'selected' : ''}>${esc(u)}</option>`).join('') : ''}</select>
        <button type="button" class="btn small primary" data-lkb="apply">바꾸기</button>
        <button type="button" class="btn small ${S.armed === 'lkbdel' ? 'armed' : 'danger'}" data-lkb="del">${S.armed === 'lkbdel' ? `${LKB.sel.size}개 정말 삭제` : '지우기'}</button>
        <button type="button" class="btn small" data-lkb="off">그만</button>
        ${LKB.subj && !us.length ? `<p class="hint" style="flex-basis:100%;margin:0">${esc(subjName(LKB.subj))} 단원 목록이 아직 없어요. 과목 단추를 눌러 출판사를 고르거나 목차를 넣으면 단원도 고를 수 있어요.</p>` : ''}
      </div>`;
    }
  }
  $('#links').innerHTML = bar + (shown.length ? shown.map(l => {
    const armed = S.armed === 'link:' + l.id;
    const ok = /^https?:\/\//i.test(l.url || ''), lk = lkKind(l);
    return `<div class="li ${bulk && LKB.sel.has(l.id) ? 'picked' : ''}">${bulk ? `<input type="checkbox" class="lkb-ck" data-lkbsel="${esc(l.id)}" ${LKB.sel.has(l.id) ? 'checked' : ''} aria-label="${esc(l.title || '')} 고르기">` : ''}<div class="main">
      ${ok && lk === 'link' ? `<a class="title" href="${esc(l.url)}" target="_blank" rel="noopener noreferrer" data-lk="${esc(l.id)}" style="color:var(--accent)">${isYT(l.url) ? '<span class=\"yt-ico\" title=\"유튜브 영상\" aria-label=\"유튜브\"></span>' : ''}${esc(l.title || l.url)}</a>` : `<button type="button" class="title linkbtn" data-lk="${esc(l.id)}" style="color:var(--accent);text-align:left">${LK_LBL[lk] ? `<small class="chip">${LK_LBL[lk]}</small> ` : ''}${esc(l.title || LK_LBL[lk])}</button>`}
      <div class="meta" style="overflow-wrap:anywhere">${onPage && S.canWrite ? `${unitTag(l)}<select class="lsubj" data-link-subj="${l.id}" aria-label="과목 바꾸기">${SUBJ.map(([k, n]) => `<option value="${k}" ${subjOf(l) === k ? 'selected' : ''}>${n}</option>`).join('')}</select>` : `<span class="chip">${subjName(subjOf(l))}</span>`}${esc(lkSub(l).slice(0, 60))}${lkCpBtn(l)}</div>
    </div>${S.canWrite ? `<div class="acts">${IC_X(`data-act="link-del" data-id="${l.id}"`, armed)}</div>` : ''}</div>`;
  }).join('') : bulk && LKB.noUnit ? '<p class="empty">단원 없는 자료가 없어요.</p>' : `<p class="empty">${cur === 'all' ? '자주 여는 자료 사이트나 영상 링크를 모아 두세요.' : subjName(cur) + ' 자료가 아직 없어요. 아래 "+ 링크 추가"에서 과목을 ' + subjName(cur) + '(으)로 골라 넣어 주세요.'}</p>`);
}
/* 여러 자료 한꺼번에: 골라서 과목·단원 바꾸기, 지우기 */
const LKB = {on:false, sel:new Set(), subj:'', sem:'', unit:'', noUnit:false};
$('#links').addEventListener('click', async e => {
  const b = e.target.closest('button[data-lkb]'); if (!b) return;
  const a = b.dataset.lkb;
  if (a === 'on'){ Object.assign(LKB, {on:true, sel:new Set(), subj:'', unit:'', sem:curSem(), noUnit:false}); renderLinks(); return; }
  if (a === 'off'){ LKB.on = false; LKB.sel.clear(); S.armed = null; renderLinks(); return; }
  if (!LKB.sel.size){ toast('바꿀 자료를 먼저 골라 주세요. (왼쪽 네모)'); return; }
  if (a === 'apply'){
    if (!LKB.subj){ toast('바꿀 과목을 골라 주세요.'); return; }
    const patch = {subj:LKB.subj}; if (LKB.unit === '__none') patch.unit = ''; else if (LKB.unit) patch.unit = LKB.sem + '|' + LKB.unit;
    try { for (const id of LKB.sel) await S.db.doc('links/' + id).update(patch); } catch (er){ wErr(er, true); return; }
    toast(`${LKB.sel.size}개를 ${subjName(LKB.subj)}${LKB.unit && LKB.unit !== '__none' ? ' · ' + LKB.unit : LKB.unit === '__none' ? ' · 단원 없음' : ''}(으)로 바꿨어요.`); LKB.sel.clear(); renderLinks(); return;
  }
  if (a === 'del'){
    if (S.armed !== 'lkbdel'){ S.armed = 'lkbdel'; renderLinks(); setTimeout(() => { if (S.armed === 'lkbdel'){ S.armed = null; renderLinks(); } }, 4000); return; }
    S.armed = null; const ids = [...LKB.sel]; LKB.sel.clear();
    try { for (const id of ids){ const l = S.links.find(x => x.id === id); if (l && (l.files || []).length) for (const f of l.files) await lkDropFile(f); await S.db.doc('links/' + id).delete(); } } catch (er){ wErr(er, true); }
    toast(`${ids.length}개를 지웠어요.`); renderLinks();
  }
});
$('#links').addEventListener('change', e => {
  const t = e.target;
  if (t.matches('[data-lkbsel]')){ t.checked ? LKB.sel.add(t.dataset.lkbsel) : LKB.sel.delete(t.dataset.lkbsel); renderLinks(); return; }
  const a = t.dataset && t.dataset.lkb; if (!a) return;
  if (a === 'all'){ const ids = [...$$('#links [data-lkbsel]')].map(x => x.dataset.lkbsel); if (t.checked) ids.forEach(i => LKB.sel.add(i)); else LKB.sel.clear(); }
  else if (a === 'nounit'){ LKB.noUnit = t.checked; LKB.sel.clear(); }
  else if (a === 'subj'){ LKB.subj = t.value; LKB.unit = ''; }
  else if (a === 'sem'){ LKB.sem = t.value; LKB.unit = ''; }
  else if (a === 'unit') LKB.unit = t.value;
  renderLinks();
});
$('#links').addEventListener('change', async e => { const sel = e.target.closest('[data-link-subj]'); if (!sel) return; try { await S.db.doc('links/' + sel.dataset.linkSubj).update({subj:sel.value}); } catch (er){ wErr(er, true); } });
/* ---------- 수업자료: 과목별 단원 목차 ---------- */
/* 출판사별 목차. 확인한 것만 넣어요. 없으면 "목차 고치기"로 한 번 붙여 넣어요 */
/* 업무가방 교육과정부 진도표(1~6학년, 모든 출판사)에서 뽑은 대단원 목차 */
const UNIT_LIB = {"1":{"kor":{"국정":{"1":["한글 놀이","1. 글자를 만들어요","2. 받침이 있는 글자를 읽어요","3. 낱말과 친해져요","4. 여러 가지 낱말을 익혀요","5. 반갑게 인사해요","6. 또박또박 읽어요","7. 알맞은 낱말을 찾아요"],"2":["1. 기분을 말해요","2. 낱말을 정확하게 읽어요","3. 그림일기를 써요","4. 감동을 나누어요","5. 생각을 키워요","6. 문장을 읽고 써요","7. 무엇이 중요할까요","8. 느끼고 표현해요"]}},"math":{"국정":{"1":["수학을 만나요","1. 9까지의 수","2. 여러 가지 모양","3. 덧셈과 뺄셈","4. 비교하기","5. 50까지의 수","수학이랑 함께해요"],"2":["수학을 만나요","1. 100까지의 수","2. 덧셈과 뺄셈⑴","3. 모양과 시각","4. 덧셈과 뺄셈⑵","5. 규칙 찾기","6. 덧셈과 뺄셈⑶","수학이랑 함께해요"]}},"int":{"국정":{"1":["학교","사람들","우리나라","탐험"],"2":["하루","약속","상상","이야기"]}}},"2":{"kor":{"국정":{"1":["1. 만나서 반가워요!","2. 말의 재미가 솔솔","3. 겪은 일을 나타내요","4. 분위기를 살려 읽어요","5. 마음을 짐작해요","6. 자신의 생각을 표현해요","7. 마음을 담아서 말해요","8. 다양한 작품을 감상해요"],"2":["1. 장면을 상상하며","2. 서로 존중해요","3. 내용을 살펴요","4. 마음을 전해요","5. 바른 말로 이야기 나누어요","6. 매체를 경험해요","7. 내 생각은 이래요","8. 나도 작가"]}},"math":{"국정":{"1":["수학을 만나요","1. 세 자리 수","2. 여러 가지 도형","3. 덧셈과 뺄셈","4. 길이 재기","5. 분류하기","6. 곱셈","수학이랑 함께해요"],"2":["수학을 만나요","1. 네 자리 수","2. 곱셈구구","3. 길이 재기","4. 시각과 시간","5. 표와 그래프","6. 규칙 찾기","수학이랑 함께해요"]}},"int":{"국정":{"1":["나","자연","마을","세계"],"2":["계절","인물","물건","기억"]}}},"3":{"sci":{"동아(장신호)":{"1":["1. 힘과 우리 생활","2. 동물의 생활","3. 식물의 생활","4. 생물의 한살이"],"2":["1. 물체와 물질","2. 지구와 바다","3. 소리의 성질","4. 감염병과 건강한 생활"]},"미래엔(양일호)":{"1":["1 힘과 우리 생활","2 동물의 생활","3 식물의 생활","4 생물의 한살이"],"2":["1 물체와 물질","2 지구와 바다","3 소리의 성질","4 감염병과 건강한 생활"]},"비상":{"1":["1. 힘과 우리 생활","2. 동물의 생활","3. 식물의 생활","4. 생물의 한살이"],"2":["1. 물체와 물질","2. 지구와 바다","3. 소리의 성질","4. 감염병과 건강한 생활"]},"아이스크림":{"1":["안전하게 탐구하기","1. 힘과 우리 생활","2. 동물의 생활","3. 식물의 생활","4. 생물의 한살이"],"2":["안전하게 탐구하기","1. 물체와 물질","2. 지구와 바다","3. 소리의 성질","4. 감염병과 건강한 생활"]},"지학사(권치순)":{"1":["안전. 과학 수업 안전 수칙","0. 시작해요, 과학 탐구","1. 힘과 우리 생활","2. 동물의 생활","3. 식물의 생활","4. 생물의 한살이"],"2":["1. 물체와 물질","2. 지구와 바다","3. 소리의 성질","4. 감염병과 건강한 생활"]},"천재(이상원)":{"1":["동화로 탐구하기","1. 힘과 우리 생활","2. 동물의 생활","3. 식물의 생활","4. 생물의 한살이"],"2":["디지털 기기로 탐구하기","1. 물체와 물질","2. 지구와 바다","3. 소리의 성질","4. 감염병과 건강한 생활"]},"천재(정용재)":{"1":["1. 힘과 우리 생활","2. 동물의 생활","3. 식물의 생활","4. 생물의 한살이"],"2":["1. 물체와 물질","2. 지구와 바다","3. 소리의 성질","4. 감염병과 건강한 생활"]}},"kor":{"국정":{"1":["독서. 읽은 책을 소개해요","1. 생생하게 표현해요","2. 분명하고 유창하게","3. 짜임새 있는 글, 재미와 감동이 있는 글","매체. 서로 배려하며 소통해요","4. 중요한 내용을 찾아요","5. 인물에게 마음을 전해요","6. 자신 있게 읽고 써요"],"2":["독서. 계획대로 차근차근 읽어요","1. 경험과 관련지으며 이해해요","2. 유창하게 읽고 발표해요","3. 정확하게 글을 써요","매체. 온라인 상황에서 글을 써요","4. 서로 존중하며 대화해요","5. 사전으로 여는 세상","6. 감상과 표현의 즐거움"]}},"eth":{"국정":{"1":["1. 나를 찾아 떠나는 여행","2. 성실하게 사는 삶","3. 함께하는 우리 가족","4. 인공지능 로봇 연구소에 가요!"],"2":["5. 너와 나의 공감","6. 함께 가는 공정의 길","7. 생명을 소중히 여기는 우리","8. 더 나은 세상을 위한 탐구"]}},"art":{"교학사(김해경)":{"1":["1. 반갑다, 미술!"],"2":["2. 미술아 놀자!"]},"금성(김정선)":{"1":["1. 햇살 같은 우리","2. 아름다운 세상에서","3. 알록달록 함께"],"2":["4. 푸른 꿈을 꾸어요"]},"동아(김정희)":{"1":["1. 조형 요소와 놀자","2. 생활 속 미술 만나기","3. 수채로 표현하기","4. 움직이는 장난감","5. 미술 작품 속으로","창의·융합 프로젝트 - 미술관과 박물관을 찾아서","미술 탐험대 - 마티스의 종이 오리기","미술 놀이터 - 꿀렁꿀렁 물 만난 그림"],"2":["6. 온몸으로 느껴요","7. 자세히 보아요","8. 함께 사는 우리 마을","9. 디지털 도구로 그려요","10. 먹으로 그린 그림","창의·융합 프로젝트 - 세계 명절 음식 만나기","미술 탐험대 - 신사임당의 초충도","미술 놀이터 - 팡팡! 풍선 폭죽 만들기"]},"미래엔(류재만)":{"1":["1 마음으로 그리는 미술"],"2":["2 세상을 움직이는 미술"]},"비상":{"1":["1. 참 좋은 나와 너"],"2":["2. 함께하는 우리와 미래"]},"아이스크림":{"1":["1. 어디서 어떻게 만날까","2. 아롱다롱 다채롭게","3. 긋고, 잇고, 세우고","4. 우리가 지켜 줄게","5. 감각 탐험대","6. 보이는 대로","7. 멋지다 미술관"],"2":["8. 너와 나의 캐릭터","9. 맑고 투명하게","10. 상상을 조물조물","11. 먹의 멋","12. 달라서 특별해","13. 질문이 예술"]},"지학사(송미영)":{"1":["1. 선·형·색의 어울림","2. 재미있는 찰흙 놀이","3. 오감으로 느끼는 세상","4. 찰칵찰칵, 사진 찍기","5. 관찰하여 발견하기","6. 미술 작품과 나누는 대화","7. 미술과 생활용품"],"2":["8. 수채화 놀이터","9. 상상하는 즐거움","10. 말하는 디자인","11. 아름다운 먹그림","12. 미술관 나들이"]},"천재(안금희)":{"1":["1. 종이로 신나게 만들어요","2. 개성 만점 재료 친구들!","3. 다양한 감각, 맛있는 미술","4. 색과 친구 되기","5. 발견! 세상 속 조형 요소","6. 미술 작품과 만나요"],"2":["7. 재미있는 상상 표현","8. 먹과 함께 놀아요","9. 동물 친구를 위한 디자인","10. 실로 만드는 세상","11. 찰칵! 행복한 순간","12. 미술 문화에 참여해요"]}},"soc":{"YBM(남상준)":{"1":["1. 우리가 사는 곳","2. 일상에서 만나는 과거"],"2":["1. 사회 변화와 다양한 문화","2. 옛날과 오늘날의 생활 모습"]},"동아(박영석)":{"1":["1. 우리가 사는 곳","2. 일상에서 만나는 과거"],"2":["1. 사회 변화와 다양한 문화","2. 옛날과 오늘날의 생활 모습"]},"미래엔(전종한)":{"1":["1 우리가 사는 곳","2 일상에서 만나는 과거"],"2":["1 사회 변화와 다양한 문화","2 옛날과 오늘날의 생활 모습"]},"비상":{"1":["우리가 사는 곳","일상에서 만나는 과거"],"2":["사회 변화와 다양한 문화","옛날과 오늘날의 생활 모습"]},"아이스크림":{"1":["1. 우리가 사는 곳","2. 일상에서 만나는 과거"],"2":["1. 사회 변화와 다양한 문화","2. 옛날과 오늘날의 생활 모습"]},"지학사(이간용)":{"1":["1. 우리가 사는 곳","2. 일상에서 만나는 과거"],"2":["1. 사회 변화와 다양한 문화","2. 옛날과 오늘날의 생활 모습"]},"천재(김정인)":{"1":["1. 우리가 사는 곳","2. 일상에서 만나는 과거"],"2":["1. 사회 변화와 다양한 문화","2. 옛날과 오늘날의 생활 모습"]},"천재(박기범)":{"1":["1. 우리가 사는 곳","2. 일상에서 만나는 과거"],"2":["1. 사회 변화와 다양한 문화","2. 옛날과 오늘날의 생활 모습"]}},"math":{"YBM(류희찬)":{"1":["1단원 덧셈과 뺄셈","2단원 평면도형","3단원 나눗셈","4단원 곱셈","5단원 길이와 시간","6단원 분수와 소수"],"2":["1단원 곱셈","2단원 원","3단원 나눗셈","4단원 분수","5단원 들이와 무게","6단원 그림그래프"]},"동아(나귀수)":{"1":["1. 덧셈과 뺄셈","2. 평면도형","3. 나눗셈","4. 곱셈","5. 길이와 시간","6. 분수와 소수"],"2":["1. 곱셈","2. 나눗셈","3. 원","4. 분수","5. 들이와 무게","6. 그림그래프"]},"미래엔(장혜원)":{"1":["1 덧셈과 뺄셈","2 평면도형","3 나눗셈","4 곱셈","5 길이와 시간","6 분수와 소수"],"2":["1 곱셈","2 원","3 나눗셈","4 무게와 들이","5 분수","6 그림그래프"]},"비상":{"1":["학기 초","1. 덧셈과 뺄셈","2. 평면도형","수학을 잇기","3. 나눗셈","4. 곱셈","5. 길이와 시간","6. 분수와 소수","학기 말"],"2":["학기 초","1. 곱셈","2. 나눗셈","수학을 잇기","3. 원","4. 분수와 소수","5. 들이와 무게","6. 그림 그래프","학기 말"]},"아이스크림":{"1":["1. 덧셈과 뺄셈","2. 평면도형","3. 나눗셈","4. 곱셈","5. 길이와 시간","6. 분수와 소수","7. 창의 프로젝트"],"2":["1. 곱셈","2. 나눗셈","3. 원","4. 분수","5. 들이와 무게","6. 그림그래프","7. 창의 프로젝트"]},"지학사(강문봉)":{"1":["1. 덧셈과 뺄셈","2. 평면도형","3. 나눗셈","4. 곱셈","5. 길이와 시간","6. 분수와 소수"],"2":["1. 곱셈","2. 원","3. 나눗셈","4. 무게와 들이","5. 분수","6. 그림그래프"]},"천재(박만구)":{"1":["준비 학습","1. 평면도형","2. 덧셈과 뺄셈","3. 길이와 시간","4. 나눗셈","5. 곱셈","6. 분수와 소수","프로젝트"],"2":["준비 학습","1. 곱셈","2. 나눗셈","3. 원","4. 들이와 무게","5. 분수","6. 그림그래프","프로젝트"]},"천재(한대희)":{"1":["1. 덧셈과 뺄셈","2. 평면도형","3. 나눗셈","4. 곱셈","5. 길이와 시간","6. 분수와 소수"],"2":["1. 곱셈","2. 나눗셈","3. 원","4. 분수","5. 무게와 들이","6. 자료와 그림그래프"]}},"eng":{"YBM(김혜리)":{"1":["Lesson 1 Hello! I'm Dito","Lesson 2 Sit Down, Please","Lesson 3 What's This?","Special Link 1","Lesson 4 I Like Pizza","Lesson 5 How Many Tigers?","Lesson 6 Can You Swim?","Special Link 2","Review 1"],"2":["Lesson 7 What Color Is It?","Lesson 8 Do You Have a Ruler?","Lesson 9 How Old Are You?","Special Link 3","Lesson 10 He's My Dad","Lesson 11 How's the Weather?","Special Link 4","Review 2","Review 3"]},"YBM(최희경)":{"1":["Lesson 1 Hello, ABC!","Lesson 2 What's This?","Special 1 그림 사전 완성하기, 카드 만들어 놀이하기","Lesson 3 Sit Down, Please","Lesson 4 How Many Cows?","Special 2 그림 사전 완성하기, 동물 머리띠 쓰고 미션왕 놀이하기","Lesson 5 Do You Like Apples?","Review 1 Phonics, 단어가 차곡차곡, 꿈동산 탐험대"],"2":["Lesson 6 I Can Jump","Lesson 7 I Have a Pencil","Special 3 그림 사전 완성하기, 친구 소개 수수께끼 놀이","Lesson 8 I'm Happy","Lesson 9 What Color Is It?","Special 4 그림 사전 완성하기, 나의 감정 아바타 만들기","Lesson 10 How's the Weather?","Review 2 Phonics, 단어가 차곡차곡, 이상한 나라의 앨리스"]},"동아(윤여범)":{"1":["1. Hello, ABC!","2. What's This?","Review 1","3. Sit Down, Please","4. How Many Carrots?","Review 2","5. I Like Salad","6. What Color ls lt?"],"2":["Review 3","7. I Have a Pencil","8. Can You Swim?","Review 4","9. It’s Big!","10. Who’s He?","Review 5","11. How’s the Weather?"]},"미래엔(강정진)":{"1":["Lesson 5 Do You Have a Brush?","Link 2 (Lessons 3~5)","Lesson 6 How Many Dogs?","Lesson 7 How Old Are You?","Lesson 8 I'm Happy","Link 3 (Lessons 6~8)","Lesson 9 I Can Swim","Lesson 10 What Color Is It?","Lesson 11 It's Sunny"],"2":["Link 4 (Lessons 9~11)","Goodbye (Hello~Lesson 11)","Hello ABC World","Lesson 1 Hi, I'm Olly","Lesson 2 Sit Down, Please","Link 1 (Lessons 1~2)","Lesson 3 What's This?","Lesson 4 I Like Pizza"]},"아이스크림":{"1":["Go Go! ABC","1. Hello, I'm Mo","2. What's This?","3. Stand Up, Please","4. Do You Like Pandas?","5. How Many Apples?","6. What Color Is It?"],"2":["7. I Can Swim","8. Do You Have a Pencil?","9. Who Is She?","10. Don't Run, Please","11. How Old Are You?","12. How's the Weather?"]},"천재(김태은)":{"1":["Lesson 1. Hello, ABC!","Lesson 2. What's This?","Lesson 3. Sit Down, Please","High Five 1","Lesson 4. How Many Melons?","Lesson 5. I Like Pizza","Lesson 6. What Color Is It?","High Five 2"],"2":["Review 1","Lesson 7. Is It a Dog?","Lesson 8. Do You Have a Pencil?","High Five 3","Lesson 9. Can You Swim?","Lesson 10. She's My Mom","Lesson 11. It's Snowing","High Five 4","Review 2","Project"]},"천재(이동환)":{"1":["Lesson 1. Hello, ABC","Lesson 2. What's This?","Lesson 3. Sit Down, Please","Sound World 1","Culture Project 1","Lesson 4. Do You Like Tomatoes?","Lesson 5. How Many Pigs?","Lesson 6. Can You Jump?","Sound World 2"],"2":["Culture Project 2","Jump Up 1","Lesson 7. Do You Have a Pencil?","Lesson 8. Are You Happy?","Lesson 9. What Color Is It?","Sound World 3","Culture Project 3","Lesson 10. She's My Mom","Lesson 11. How's the Weather?","Sound World 4","Culture Project 4","Jump Up 2"]},"천재(함순애)":{"1":["Lesson 1. Hello, ABC!","Lesson 2. Hi, I'm Momo","Special 1","Lesson 3. What's This?","Lesson 4. Stand Up, Please","Special 2","Lesson 5. How Many Cows?","Lesson 6. Do You Have a Pencil?","Special 3"],"2":["Lesson 7. What Color Is It?","Lesson 8. I Like Apples","Special 4","Lesson 9. Wow, It's Big!","Lesson 10. Can You Jump?","Special 5","Lesson 11. He's My Dad","Lesson 12. How's the Weather?","Special 6","Review"]}},"mus":{"YBM(양소영)":{"1":["1. 음악으로 시작하는 봄","2. 음악으로 자라나는 여름"],"2":["3. 음악으로 열매 맺는 가을","4. 음악으로 하나 되는 겨울"]},"동아(최미영)":{"1":["1. 만나요, 음악 시간","2. 느껴요, 음악의 아름다움"],"2":["3. 즐겨요, 음악의 재미","4. 나누어요, 음악의 기쁨"]},"미래엔(조성기)":{"1":["1 음악의 즐거움","2 음악의 아름다움","노래로 배우는 안전","3 음악의 다양함"],"2":["4 음악의 어울림","디지털 기기로 음악을 경험해요 ①","부록"]},"비상":{"1":["1. 음악이 궁금해","2. 음악과 친구 되어"],"2":["3. 음악과 손잡고","4. 음악을 나누며"]},"아이스크림":{"1":["1. 귀 기울여 들어요","2. 마음을 전해요"],"2":["3. 맘껏 즐겨요","4. 내일을 응원해요"]},"지학사(허정미)":{"1":["1. 음악과 만나요","2. 음악을 열어요","3. 음악과 놀아요"],"2":["4. 음악을 나누어요","부록. 참고곡"]},"천재(최은아)":{"1":["노래야, 안녕! 친구야, 안녕!","1. 톡톡, 새롭게 출발해요","2. 폴짝, 신나게 즐겨요"],"2":["3. 쑥쑥, 함께 자라요","4. 활짝, 아름답게 펼쳐요"]}},"pe":{"YBM(이기청)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현","프로젝트학습"]},"교학사(김방출)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"금성(이제행)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"동아(최의창)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"미래엔(안양옥)":{"1":["1 운동 - 기본 체력 운동","2 스포츠 - 기본 움직임의 기초 기술"],"2":["3 표현 - 기본 움직임의 기초 표현"]},"비상":{"1":["운동","스포츠"],"2":["표현"]},"아이스크림":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"지학사(신기철)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"천재(고문수)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]}}},"4":{"sci":{"동아(장신호)":{"1":["1. 자석의 이용","2. 물의 상태 변화","3. 땅의 변화","4. 다양한 생물과 우리 생활"],"2":["1. 밤하늘 관찰","2. 생물과 환경","3. 여러 가지 기체","4. 기후 변화와 우리 생활"]},"미래엔(양일호)":{"1":["1 자석의 이용","2 물의 상태 변화","3 땅의 변화","4 다양한 생물과 우리 생활"],"2":["1 밤하늘 관찰","2 생물과 환경","3 여러 가지 기체","4 기후변화와 우리 생활"]},"비상":{"1":["1. 자석의 이용","2. 물의 상태 변화","3. 땅의 변화","4. 다양한 생물과 우리 생활"],"2":["1. 밤하늘 관찰","2. 생물과 환경","3. 여러 가지 기체","4. 기후 변화와 우리 생활"]},"아이스크림":{"1":["안전하게 탐구하기","1. 자석의 이용","2. 물의 상태 변화","3. 땅의 변화","4. 다양한 생물과 우리 생활"],"2":["안전하게 탐구하기","1. 밤하늘 관찰","2. 생물과 환경","3. 여러 가지 기체","4. 기후변화와 우리 생활"]},"지학사(권치순)":{"1":["안전. 과학 수업 안전 수칙","0. 함께해요, 과학 탐구","1. 자석의 이용","2. 물의 상태 변화","3. 땅의 변화","4. 다양한 생물과 우리 생활"],"2":["1. 밤하늘 관찰","2. 생물과 환경","3. 여러 가지 기체","4. 기후변화와 우리 생활"]},"천재(이상원)":{"1":["함께 탐구하기","1. 자석의 이용","2. 물의 상태 변화","3. 땅의 변화","4. 다양한 생물과 우리 생활"],"2":["스스로 탐구하기","1. 밤하늘 관찰","2. 생물과 환경","3. 여러 가지 기체","4. 기후 변화와 우리 생활"]},"천재(정용재)":{"1":["1. 자석의 이용","2. 물의 상태 변화","3. 땅의 변화","4. 다양한 생물과 우리 생활"],"2":["1. 밤하늘 관찰","2. 생물과 환경","3. 여러 가지 기체","4. 기후변화와 우리 생활"]}},"kor":{"국정":{"1":["독서. 질문을 만들며 책을 읽어요","1. 깊이 있게 읽어요","2. 서로 다른 의견","3. 자세하게 살펴요","매체. 인터넷에서 자료를 찾아요","4. 뜻을 파악하며 읽어요","5. 말과 글로 전하는 생각","6. 경험을 표현해요"],"2":["독서. 생각을 나누며 책을 읽어요","1. 비교하며 읽어요","2. 우리말 우리글","3. 의견을 모아서","매체. 자료를 활용하여 발표해요","4. 책 속의 길을 따라","5. 오가는 마음","6. 상상의 날개"]}},"eth":{"국정":{"1":["1. 바르고 곧은 길","2. 도덕적인 나","3. 배려하는 우리","4. 도덕적인 생활을 위한 탐구"],"2":["5. 바람직한 디지털 사회","6. 통일로 가는 한 걸음","7. 자연은 소중해요","8. 비무장 지대, 평화와 생명의 땅을 지켜요!"]}},"art":{"교학사(김해경)":{"1":["1. 미술과 나누는 대화","2. 미술 속으로 풍덩"],"2":[]},"금성(김정선)":{"1":["1. 햇살 같은 우리","2. 아름다운 세상에서"],"2":["3. 알록달록 함께","4. 푸른 꿈을 꾸어요"]},"동아(김정희)":{"1":["1. 알록달록 색이 가득","2. 상상의 세계를 펼쳐요","3. 한지와 함께하는 세상","4. 찰칵! 호기심 렌즈","5. 미술 작품에 더 가까이","창의·융합 프로젝트 - 미술 축제와 행사를 찾아서","미술 탐험대 - 박생광의 오방색","미술 놀이터 - 쓱쓱! 긁는 쿠폰 만들기"],"2":["6. 거리에서 만나는 미술","7. 찰흙을 조물조물","8. 경험을 표현해요","9. 찍어서 표현해요","10. 아름다운 우리 글자","창의·융합 프로젝트 - 꿀벌 살리기","미술 탐험대 - 생팔의 움직이는 조각","미술 놀이터 - 뜻을 담은 글자 꾸미기"]},"미래엔(류재만)":{"1":["1 새롭게 만나는 미술"],"2":["2 함께 꿈꾸는 미술"]},"비상":{"1":["1. 꿈꾸는 나와 너","2. 빛나는 우리와 미래"],"2":[]},"아이스크림":{"1":["1. 이렇게 멋진","2. 보고 또 보고","3. 느낌이 보이게","4. 그날의 즐거움","5. 비를 느껴요","6. 놀라운 변신","7. 모두가 주인공"],"2":["8. 순간을 잡아요","9. 빙글빙글 데굴데굴","10. 꿈을 찍다","11. 반듯반듯 우리글","12. 열려라 상상","13. 우리가 함께한다면"]},"지학사(송미영)":{"1":["1. 느낌과 생각대로","2. 거칠거칠 울룩불룩","3. 상상 속 세계로","4. 사물 관찰하기","5. 찍어서 나타내기","6. 알고 싶은 미술의 세계"],"2":["7. 생활 속에서 찾은 미술","8. 환경을 살리는 공예","9. 빛으로 나타낸 아름다움","10. 미술에 과학 더하기","11. 붓으로 쓰는 먹글씨","12. 축제 속 미술 문화"]},"천재(안금희)":{"1":["1. 색, 이런 느낌 저런 느낌","2. 요리조리 관찰해요","3. 찰흙으로 만드는 세상","4. 수채화에 물들다","5. 그림과 문자가 만나면","6. 좋아하는 작품이 생긴 날"],"2":["7. 재미있는 판화의 세계","8. 우리 글씨 판본체","9. 미술로 가득한 세상","10. 움직이는 그림, 애니메이션","11. 아름다운 빛의 나라","12. 작품과 이야기해요"]}},"soc":{"YBM(남상준)":{"1":["1. 지도로 만나는 우리 지역","2. 우리 지역의 국가유산","3. 경제활동과 지역 간 교류"],"2":["1. 민주주의와 자치","2. 지역문제를 해결하고 지역을 알리는 노력","3. 다양한 환경과 삶의 모습","(학습 보완) 사회 변화와 다양한 문화"]},"동아(박영석)":{"1":["1. 지도로 만나는 우리 지역","2. 우리 지역의 국가유산","3. 경제활동과 지역 간 교류"],"2":["1. 민주주의와 자치","2. 지역 문제를 해결하고 지역을 알리는 노력","3. 다양한 환경과 삶의 모습"]},"미래엔(전종한)":{"1":["1 지도로 만나는 우리 지역","2 우리 지역의 국가유산","3 경제활동과 지역 간 교류"],"2":["1 민주주의와 자치","2 지역문제 해결과 지역을 알리는 노력","3 다양한 환경과 삶의 모습"]},"비상":{"1":["지도로 만나는 우리 지역","우리 지역의 국가유산","경제활동과 지역 간 교류"],"2":["민주주의와 자치","지역문제를 해결하고 지역을 알리는 노력","다양한 환경과 삶의 모습"]},"아이스크림":{"1":["1. 지도로 만나는 우리 지역","2. 우리 지역의 국가유산","3. 경제활동과 지역 간 교류"],"2":["1. 민주주의와 자치","2. 지역문제를 해결하고 지역을 알리는 노력","3. 다양한 환경과 삶의 모습"]},"지학사(이간용)":{"1":["1. 지도로 만나는 우리 지역","2. 우리 지역의 국가유산","3. 경제활동과 지역 간 교류"],"2":["1. 민주주의와 자치","2. 지역문제를 해결하고 지역을 알리는 노력","3. 다양한 환경과 삶의 모습"]},"천재(김정인)":{"1":["1. 지도로 만나는 우리 지역","2. 우리 지역의 국가유산","3. 경제활동과 지역 간 교류"],"2":["1. 민주주의와 자치","2. 지역문제를 해결하고 지역을 알리는 노력","3. 다양한 환경과 삶의 모습"]},"천재(박기범)":{"1":["1. 지도로 만나는 우리 지역","2. 우리 지역의 국가유산","3. 경제활동과 지역 간 교류"],"2":["1. 민주주의와 자치","2. 지역문제를 해결하고 지역을 알리는 노력","3. 다양한 환경과 삶의 모습"]}},"math":{"YBM(류희찬)":{"1":["1단원 큰 수","2단원 각도","3단원 곱셈과 나눗셈","4단원 평면도형의 이동","5단원 막대그래프","6단원 규칙 찾기"],"2":["1단원 분수의 덧셈과 뺄셈","2단원 삼각형","3단원 소수의 덧셈과 뺄셈","4단원 사각형","5단원 꺾은선그래프","6단원 다각형"]},"동아(나귀수)":{"1":["1. 큰 수","2. 각도","3. 곱셈과 나눗셈","4. 평면도형의 이동","5. 막대그래프","6. 규칙 찾기"],"2":["1. 분수의 덧셈과 뺄셈","2. 삼각형","3. 소수의 덧셈과 뺄셈","4. 사각형","5. 꺾은선그래프","6. 다각형"]},"미래엔(장혜원)":{"1":["1 큰 수","2 각도","3 곱셈과 나눗셈","4 평면도형의 이동","5 분수의 덧셈과 뺄셈","6 막대그래프"],"2":["1 소수의 덧셈과 뺄셈","2 삼각형","3 규칙 찾기와 식 만들기","4 사각형","5 꺾은선그래프","6 다각형"]},"비상":{"1":["학기 초","1. 큰 수","2. 각도","수학을 잇기","3. 곱셈과 나눗셈","4. 삼각형","5. 막대 그래프","6. 관계와 규칙","학기 말"],"2":["학기 초","1. 분수의 덧셈과 뺄셈","2. 사각형","수학을 잇기","3. 소수의 덧셈과 뺄셈","4. 다각형","5. 꺾은선 그래프","6. 평면도형의 이동","학기 말"]},"아이스크림":{"1":["1. 큰 수","2. 각도","3. 곱셈과 나눗셈","4. 평면도형의 이동","5. 막대그래프","6. 규칙과 관계","7. 창의 프로젝트"],"2":["1. 분수의 덧셈과 뺄셈","2. 삼각형","3. 소수의 덧셈과 뺄셈","4. 사각형","5. 꺾은선그래프","6. 다각형","7. 창의 프로젝트"]},"지학사(강문봉)":{"1":["1. 큰 수","2. 각도","3. 곱셈과 나눗셈","4. 평면도형의 이동","5. 막대그래프","6. 규칙 찾기"],"2":["1. 분수의 덧셈과 뺄셈","2. 삼각형","3. 소수의 덧셈과 뺄셈","4. 사각형","5. 꺾은선그래프","6. 다각형"]},"천재(박만구)":{"1":["준비 학습","1. 각도","2. 큰 수","3. 평면도형의 이동","4. 곱셈과 나눗셈","5. 규칙 찾기","6. 막대그래프","프로젝트"],"2":["준비 학습","1. 삼각형","2. 분수의 덧셈과 뺄셈","3. 사각형","4. 소수의 덧셈과 뺄셈","5. 다각형","6. 꺾은선그래프","프로젝트"]},"천재(한대희)":{"1":["1. 큰 수","2. 각도","3. 곱셈과 나눗셈","4. 평면도형의 이동","5. 자료와 막대그래프","6. 규칙찾기"],"2":["1. 분수의 덧셈과 뺄셈","2. 삼각형","3. 소수의 덧셈과 뺄셈","4. 사각형","5. 자료와 꺾은선그래프","6. 다각형"]}},"eng":{"YBM(김혜리)":{"1":["Lesson 1 How Are You?","Lesson 2 Let's Play Baseball","Lesson 3 Where Is My Bag?","Special Link 1","Lesson 4 Are You Happy?","Lesson 5 Don't Touch, Please","Lesson 6 Is This Your Watch?","Special Link 2","Review 1"],"2":["Lesson 7 What Time Is It?","Lesson 8 What Are You Doing?","Lesson 9 What Day Is It?","Special Link 3","Lesson 10 I'm a Farmer","Lesson 11 How Much Is It?","Special Link 4","Review 2","Review 3"]},"YBM(최희경)":{"1":["준비 단원","Lesson 1 How Are You?","Lesson 2 Who Is She?","Special 1 그림 사전 완성하기, 우리는 손가락 가족","Lesson 3 What Time Is It?","Lesson 4 Let's Play Soccer","Special 2 그림 사전 완성하기, 운동회 시간표 정하기","Lesson 5 Where Is My Bag?","Review 1 Phonics, 단어가 차곡차곡, 마법에 걸린 사다리 말판 놀이"],"2":["Lesson 6 What Are You Doing?","Lesson 7 Is This Your Jacket?","Special 3 그림 사전 완성하기, '말랑이의 하루' 만화 완성하기","Lesson 8 Do You Want Some Chicken?","Lesson 9 What Day Is It Today?","Special 4 그림 사전 완성하기, 주머니 책 만들기","Lesson 10 How Much Is It?","Review 2 Phonics, 단어가 차곡차곡, 별 모으기 말판 놀이"]},"동아(윤여범)":{"1":["1. My Name Is Sally","2. This Is My Friend","Review 1","3. Are You Happy?","4. Let's Play Soccer","Review 2","5. Don't Run!","6. What Time Is It?"],"2":["Review 3","7. Where Is My Shoe?","8. It's Sunday!","Review 4","9. Is This Your Cap?","10. I'm Cooking","Review 5","11. How Much Is It?"]},"미래엔(강정진)":{"1":["Hello My World","Lesson 7 What Time Is It?","Lesson 8 How Much Is It?","Lesson 9 It's Under the Desk","Link 3 (Lessons 7~9)","Lesson 10 Is This Your Shoe?","Lesson 11 It's Friday","Lesson 12 I Ride My Bike","Link 4 (Lessons 10~12)","Lesson 1 How Are You?"],"2":["Goodbye (Hello~Lesson 12)","Lesson 2 This Is My Dad","Lesson 3 Who Is She?","Link 1 (Lessons 1~3)","Lesson 4 Don't Run, Please","Lesson 5 Let's Play Soccer","Lesson 6 I'm Cooking","Link 2 (Lessons 4~6)"]},"아이스크림":{"1":["1. How Are You?","2. This Is Kaya","3. Are You Okay?","4. Is This Your Bag?","5. Where Is My Watch?","6. Let's Play Soccer","Wrap Up 1"],"2":["7. It's Friday","8. What Time Is It?","9. What Are You Doing?","10. Do You Want Some Pizza?","11. How Much Is It?","12. I'm a Pilot","Wrap Up 2"]},"천재(김태은)":{"1":["Lesson 1. How Are You?","Lesson 2. This Is My Friend","High Five 1","Lesson 3. Don't Push","Lesson 4. I'm Happy","High Five 2","Lesson 5. What Time Is It?","Lesson 6. Is This Your Cap?","High Five 3"],"2":["Review 1","Lesson 7. What Day Is It Today?","Lesson 8. Let's Play Badminton","High Five 4","Lesson 9. How Much Is It?","Lesson 10. It's in the Box","Lesson 11. What Are You Doing?","High Five 5","Review 2","Project"]},"천재(이동환)":{"1":["Lesson 1. What's Your Name?","Lesson 2. Don't Push, Please!","Lesson 3. Do You Want Some Pizza?","Sound World 1","Culture Project 1","Lesson 4. It's on the Desk","Lesson 5. Is This Your Watch?","Lesson 6. What Time Is It?","Sound World 2"],"2":["Culture Project 2","Jump Up 1","Lesson 7. I'm a Doctor","Lesson 8. How Much Is It?","Lesson 9. What Day Is It Today?","Sound World 3","Culture Project 3","Lesson 10. How Old Is He?","Lesson 11. What Are You Doing?","Sound World 4","Culture Project 4","Jump Up 2"]},"천재(함순애)":{"1":["Lesson 1. My Name Is Amy","Lesson 2. I'm Happy","Special 1","Lesson 3. Don't Sit Here","Lesson 4. Let's Play Basketball","Special 2","Lesson 5. I Want Chicken","Lesson 6. Where's My Cap?","Special 3","Lesson 7. It's Wednesday"],"2":["Lesson 8. How Much Is It?","Special 4","Lesson 9. Is This Your Bag?","Lesson 10. What Time Is It?","Special 5","Lesson 11. I'm Drawing a Picture","Lesson 12. What Do You Do?","Special 6","Review"]}},"mus":{"YBM(양소영)":{"1":["1. 음악으로 시작하는 봄","2. 음악으로 자라나는 여름"],"2":["3. 음악으로 열매 맺는 가을","4. 음악으로 하나 되는 겨울"]},"동아(최미영)":{"1":["1. 만나요, 음악 시간","2. 느껴요, 음악의 아름다움"],"2":["3. 즐겨요, 음악의 재미","4. 나누어요, 음악의 기쁨"]},"미래엔(조성기)":{"1":["1 음악의 즐거움","2 음악의 아름다움","타악기의 음색","3 음악의 다양함"],"2":["4 음악의 어울림","디지털 기기로 음악을 경험해요 ②","부록"]},"비상":{"1":["1. 음악과 함께해","2. 음악으로 자라나"],"2":["3. 음악을 느끼며","4. 음악과 하나 되어"]},"아이스크림":{"1":["1. 마주 보고 웃어요","2. 생각을 나눠요"],"2":["3. 흠뻑 빠져요","4. 추억을 기억해요"]},"지학사(허정미)":{"1":["1. 음악과 만나요","2. 음악을 열어요","3. 음악과 놀아요"],"2":["4. 음악을 나누어요","부록. 참고곡"]},"천재(최은아)":{"1":["노래야, 안녕! 친구야, 안녕!","1. 톡톡, 새롭게 출발해요","2. 폴짝, 신나게 즐겨요"],"2":["3. 쑥쑥, 함께 자라요","4. 활짝, 아름답게 펼쳐요"]}},"pe":{"YBM(이기청)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현","4. 프로젝트 학습"]},"교학사(김방출)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"금성(이제행)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"동아(최의창)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"미래엔(안양옥)":{"1":["1 운동 - 건강한 운동 및 생활 습관","2 스포츠 - 스포츠의 유형별 움직임 기술"],"2":["3 표현 - 기본 움직임의 표현 방법"]},"비상":{"1":["운동","스포츠"],"2":["표현"]},"아이스크림":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"지학사(신기철)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"천재(고문수)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]}}},"5":{"sci":{"미래엔(양일호)":{"1":["1 지층과 화석","2 빛의 성질","3 용해와 용액","4 우리 몸의 구조와 기능"],"2":["1 혼합물의 분리","2 열과 우리 생활","3 날씨와 우리 생활","4 자원과 에너지"]},"비상(강석진)":{"1":["1. 지층과 화석","2. 빛의 성질","3. 용해와 용액","4. 우리 몸의 구조와 기능"],"2":["1. 혼합물의 분리","2. 열과 우리 생활","3. 날씨와 우리 생활","4. 자원과 에너지"]},"아이스크림":{"1":["안전하게 탐구하기","1. 지층과 화석","2. 빛의 성질","3. 용해와 용액","4. 우리 몸의 구조와 기능"],"2":["안전하게 탐구하기","1. 혼합물의 분리","2. 날씨와 우리 생활","3. 열과 우리 생활","4. 자원과 에너지"]},"지학사(권치순)":{"1":["안전. 과학 수업 안전 수칙","0. 궁금해요, 과학 탐구","1. 지층과 화석","2. 빛의 성질","3. 용해와 용액","4. 우리 몸의 구조와 기능"],"2":["1. 혼합물의 분리","2. 날씨와 우리 생활","3. 열과 우리 생활","4. 자원과 에너지"]},"천재(정용재)":{"1":["1. 지층과 화석","2. 빛의 성질","3. 용해와 용액","4. 우리 몸의 구조와 기능"],"2":["1. 혼합물의 분리","2. 날씨와 우리 생활","3. 열과 우리 생활","4. 자원과 에너지"]}},"kor":{"국정":{"1":["독서. 책을 읽고 함께 이야기해요","1. 대화를 나누어요","2. 체험한 일을 글로 써요","3. 발표하고 질문해요","매체. 필요한 정보를 찾아요","4. 대상을 설명해요","5. 의논하며 토의해요","6. 작품을 즐겨요"],"2":["독서. 여러 가지 형태의 책을 읽어요","1. 작품에 대한 의견을 나누어요","2. 올바른 문장으로 글을 써요","3. 표준어와 방언을 알아봐요","매체. 판단하며 이용해요","4. 의견을 조정해요","5. 추론하며 읽어요","6. 작품을 감상해요"]}},"eth":{"국정":{"1":["1. 내 삶의 주인이 되는 나","2. 반성과 성찰로 성장하는 나","3. 함께 사는 세상, 봉사하는 우리","4. 우리 스스로 만드는 따뜻한 세상"],"2":["5. 모두에게 인권을","6. 공동체를 정의롭게!","7. 지구의 내일을 심는 우리","8. 우리들의 인공지능 로봇 이야기"]}},"art":{"교학사(김해경)":{"1":["1. 미술을 만나자"],"2":["2. 미술 여행을 떠나자"]},"금성(김정선)":{"1":["1. 모여라! 함께하는 미술","2. 느껴라! 감각하는 미술"],"2":["3. 찾아라! 소통하는 미술","4. 펼쳐라! 시도하는 미술"]},"동아(김정희)":{"1":["1. 미술로 소개하는 나","2. 조형 원리의 세계로","3. 어떻게 관찰하고 표현할까","4. 찍는 그림, 판화","5. 재료에서 공예로","창의·융합 프로젝트 - 지역 미술 문화 활동을 찾아서","미술 탐험대 - 반짝반짝 빛나는 나전","미술 놀이터 - 톱니바퀴로 그리는 그림"],"2":["6. 입체로 표현하기","7. 수학과 과학이 미술로","8. 이야기를 담은 사진과 영상","9. 먹과 색의 만남","10. 미술 작품 속 내용과 형식","창의·융합 프로젝트 - 지구를 지키는 한 걸음","미술 탐험대 - 에셔의 테셀레이션","미술 놀이터 - 슉슉! 부풀어 오르는 그림"]},"미래엔(류재만)":{"1":["1 내 마음을 전하는 미술"],"2":["2 미술로 소통하는 우리"]},"비상(이재영)":{"1":["1. 생각이 자라는 미술"],"2":["2. 미술로 만나는 세상"]},"아이스크림":{"1":["1. '나'라는 우주","2. 색채 연구소","3. 조형의 비밀","4. 느낌 있는 생각","5. 흙, 손맛을 알다","6. 언제 어디서나 예술","7. 아는 만큼 보여요"],"2":["8. 이미지 해독자","9. 상상 그 이상","10. 모두를 위해","11. 먹과 색의 춤","12. 공간을 공감","13. 미술가의 시간 여행"]},"지학사(송미영)":{"1":["1. 나와 너, 우리","2. 아름다운 조형 원리","3. 다양한 사물의 표정","4. 반짝이는 발상과 상상","5. 찰칵, 사진의 세계","6. 작품 속 시대 만나기"],"2":["7. 우리의 경험 이야기","8. 손으로 만드는 즐거움","9. 대상과 교감하기","10. 디자인의 세계","11. 먹과 색이 조화로운 그림","12. 즐거운 미술 여행"]},"천재(안금희)":{"1":["1. 조형 원리를 찾아라!","2. 이미지를 읽어요","3. 새기고 찍는 즐거움","4. 사람과 자연의 어울림","5. 디지털 매체로새롭게","6. 작품을 보고 읽는 재미"],"2":["7. 예술이 되는 한지의 변신!","8. 상상의 세계로 떠나요","9. 미술로 하는 융합 여행","10. 붓 끝에서 만나는 전통 미술","11. 무엇이든 미술 재료로!","12. 요리조리 작품 감상"]}},"soc":{"YBM(남상준)":{"1":["1. 우리나라 국토 여행","2. 우리나라 지리 탐구","3. 법과 인권의 보장"],"2":["1. 유적과 유물로 살펴본 옛 사람들의 생활","2. 달라지는 시대, 변화하는 생활 모습","3. 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"동아(박영석)":{"1":["1. 우리나라 국토 여행","2. 우리나라 지리 탐구","3. 법과 인권의 보장"],"2":["1. 유적과 유물로 살펴본 옛 사람들의 생활","2. 달라지는 시대, 변화하는 생활 모습","3. 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"미래엔(전종한)":{"1":["1 우리나라 국토 여행","2 우리나라 지리 탐구","3 법과 인권의 보장"],"2":["1 유적과 유물로 살펴본 옛사람들의 생활","2 달라지는 시대, 변화하는 생활 모습","3 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"비상(설규주)":{"1":["우리나라 국토 여행","우리나라 지리 탐구","법과 인권의 보장"],"2":["유적과 유물로 살펴본 옛사람들의 생활","달라지는 시대, 변화하는 생활 모습","식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"아이스크림":{"1":["1. 우리나라 국토 여행","2. 우리나라 지리 탐구","3. 법과 인권의 보장"],"2":["1. 유적과 유물로 살펴본 옛 사람들의 생활","2. 달라지는 시대, 변화하는 생활 모습","3. 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"지학사(이간용)":{"1":["1. 우리나라 국토 여행","2. 우리나라 지리 탐구","3. 법과 인권의 보장"],"2":["1. 유적과 유물로 살펴본 옛 사람들의 생활","2. 달라지는 시대, 변화하는 생활 모습","3. 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"천재(김정인)":{"1":["1. 우리나라 국토 여행","2. 우리나라 지리 탐구","3. 법과 인권의 보장"],"2":["1. 유적과 유물로 살펴본 옛 사람들의 생활","2. 달라지는 시대, 변화하는 생활 모습","3. 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]},"천재(박기범)":{"1":["1. 우리나라 국토 여행","2. 우리나라 지리 탐구","3. 법과 인권의 보장"],"2":["1. 유적과 유물로 살펴본 옛 사람들의 생활","2. 달라지는 시대, 변화하는 생활 모습","3. 식민 통치와 저항, 전쟁이 바꾼 사회와 생활"]}},"math":{"YBM(류희찬)":{"1":["1단원 자연수의 혼합 계산","2단원 약수와 배수","3단원 대응 관계","4단원 약분과 통분","5단원 분수의 덧셈과 뺄셈","6단원 다각형의 둘레와 넓이"],"2":["1단원 수의 범위와 어림하기","2단원 분수의 곱셈","3단원 합동과 대칭","4단원 소수의 곱셈","5단원 직육면체와 정육면체","6단원 평균과 가능성"]},"동아(나귀수)":{"1":["1. 자연수의 혼합 계산","2. 약수와 배수","3. 대응 관계","4. 약분과 통분","5. 분수의 덧셈과 뺄셈","6. 다각형의 둘레와 넓이"],"2":["1. 수의 범위와 올림, 버림, 반올림","2. 분수의 곱셈","3. 합동과 대칭","4. 소수의 곱셈","5. 직육면체와 정육면체","6. 평균과 가능성"]},"미래엔(장혜원)":{"1":["1 자연수의 혼합 계산","2 약수와 배수","3 약분과 통분","4 대응 관계","5 분수의 덧셈과 뺄셈","6 다각형의 둘레와 넓이"],"2":["1 수의 범위와 어림하기","2 분수의 곱셈","3 합동과 대칭","4 소수의 곱셈","5 직육면체","6 평균과 가능성"]},"비상(방정숙)":{"1":["학기 초","1. 자연수의 혼합 계산","2. 약수와 배수","수학을 잇기","3. 대응 관계","4. 약분과 통분","5. 분수의 덧셈과 뺄셈","6. 다각형의 둘레와 넓이","학기 말"],"2":["학기 초","1. 수의 범위와 올림, 버림, 반올림","2. 분수의 곱셈","수학을 잇기","3. 합동과 대칭","4. 소수의 곱셈","5. 직육면체와 정육면체","6. 평균과 가능성","학기 말"]},"아이스크림":{"1":["1. 자연수의 혼합 계산","2. 약수와 배수","3. 대응 관계","4. 약분과 통분","5. 분수의 덧셈과 뺄셈","6. 다각형의 둘레와 넓이","7. 창의 프로젝트"],"2":["1. 수의 범위와 어림하기","2. 분수의 곱셈","3. 합동과 대칭","4. 소수의 곱셈","5. 직육면체","6. 평균과 가능성","7. 창의 프로젝트"]},"지학사(강문봉)":{"1":["1. 자연수의 혼합 계산","2. 배수와 약수","3. 대응 관계","4. 약분과 통분","5. 분수의 덧셈과 뺄셈","6. 다각형의 둘레와 넓이"],"2":["1. 수의 범위와 어림하기","2. 분수의 곱셈","3. 합동과 대칭","4. 소수의 곱셈","5. 직육면체","6. 평균과 가능성"]},"천재(박만구)":{"1":["준비 학습","1. 자연수의 혼합 계산","2. 약수와 배수","3. 대응 관계","4. 약분과 통분","5. 분수의 덧셈과 뺄셈","6. 다각형의 둘레와 넓이","프로젝트"],"2":["준비 학습","1. 수의 범위와 올림, 버림, 반올림","2. 분수의 곱셈","3. 합동과 대칭","4. 소수의 곱셈","5. 직육면체","6.평균과 가능성","프로젝트"]},"천재(한대희)":{"1":["1. 자연수의 혼합 계산","2. 약수와 배수","3. 대응 관계","4. 약분과 통분","5. 분수의 덧셈과 뺄셈","6. 다각형의 둘레와 넓이"],"2":["1. 수의 범위와 어림하기","2. 분수의 곱셈","3. 합동과 대칭","4. 소수의 곱셈","5. 직육면체","6. 평균과 가능성"]}},"prac":{"YBM(이상원)":{"1":["1. 나의 발달과 주도적 삶","2. 나의 생활 자원 관리","3. 수송 수단의 세계"],"2":["4. 미래를 위한 다양한 기술","5. 디지털 사회와 컴퓨터"]},"교학사(최지연)":{"1":["1. 나의 발달과 자기 관리","2. 동식물과 함께하는 생활","3. 스스로 실천하는 가정생활","4. 친환경 수송과 건설"],"2":["5. 생활 자원 관리","6. 디지털 사회와 문제 해결"]},"금성(류청산)":{"1":["1. 나의 성장과 주도적 삶","2. 융합적 사고와 지속가능한 기술","3. 수송 기술과 혁신"],"2":["4. 컴퓨터와 프로그래밍","5. 자원 관리와 자립적 생활"]},"동아(서우석)":{"1":["1. 몸도 마음도 쑥쑥, 나의 성장과 발달","2. 소중한 내 친구, 동물과 식물","3. 나의 건강을 위한 식생활과 의생활","4. 똑소리 나는 생활 자원 관리"],"2":["5. 프로그래밍으로 통하는 디지털 세상","6. 더 나은 내일을 만드는 수송과 건설"]},"미래엔(이철현)":{"1":["1 나의 건강한 발달","2 생활과 동식물","3 자립적인 가정생활","4 생활과 수송"],"2":["5 건설과 디지털 기술","6 나의 생활 자원 관리","7 컴퓨터와 프로그래밍"]},"비상(송현순)":{"1":["생활 속 융합 기술","나의 건강한 발달","지속가능한 의식주 생활"],"2":["수송 수단의 발달과 혁신","디지털 사회와 컴퓨터"]},"아이스크림":{"1":["1. 건강한 발달과 생활","2. 생활 속 동물과 식물","3. 생활자원과 생활 공간 관리","4. 우리 생활과 수송"],"2":["5. 건설 기술과 디지털 기술","6. 식생활과 의생활의 실천","7. 컴퓨터와 문제 해결"]},"지학사(김차명)":{"1":["1. 아동기 발달과 자립적 일상생활","2. 생활 자원의 관리","3. 수송 수단과 건설 구조물"],"2":["4. 생활 속 동식물 자원과 활용","5. 건강한 식생활","6. 디지털 콘텐츠와 문제 해결"]},"천재(이춘식)":{"1":["첫 번째 여행. 변화하는 나, 건강한 발달을 위한 실천","두 번째 여행. 동식물과 함께하는 생활","세 번째 여행. 스스로 실천하는 식생활과 의생활"],"2":["네 번째 여행. 편리하고 안전한 수송과 건설","다섯 번째 여행. 꼼꼼하게 관리하는 나의 생활 자원과 생활 공간","여섯 번째 여행. 똑똑하게 배우는 디지털 기술과 프로그래밍"]}},"eng":{"YBM(김혜리)":{"1":["Lesson 1 Where Are You From?","Lesson 2 Whose Phone Is This?","Lesson 3 My Favorite Subject Is Math","Special Link 1","Lesson 4 What Time Do You Go Home?","Lesson 5 I’d Like a Steak","Lesson 6 What’s in the Kitchen?","Special Link 2","Review 1"],"2":["Lesson 7 I Went on a Trip","Lesson 8 What Does He Look Like?","Lesson 9 I Ride a Bike","Special Link 3","Lesson 10 What’s Wrong?","Lesson 11 Where Is the Library?","Lesson 12 What Will You Do This Winter?","Special Link 4","Review 2"]},"YBM(최희경)":{"1":["Lesson 1 Where Are You From?","Lesson 2 Can I Sit Here?","Special Lesson 1 My Toon","Lesson 3 My Favorite Subject Is Music","Lesson 4 What Time Do You Have Dinner?","Special Lesson 2 My Toon","Lesson 5 Whose Bottle Is This?","Lesson 6 What Will You Do This Summer?","Special Lesson 3 My Toon"],"2":["Lesson 7 I Went to Dokdo","Lesson 8 What Does He Look Like?","Special Lesson 4 My Toon","Lesson 9 Where Is the BasebaII Park?","Lesson 10 How Much Are These Socks?","Special Lesson 5 My Toon","Lesson 11 What’s in the Kitchen?","Lesson 12 What Do You Want to Do?","Special Lesson 6 My Toon"]},"동아(정은숙)":{"1":["1. I'm from Australia","2. Whose Sock Is This?","Review 1","3. I Get Up at 5","4. Can I Borrow Your Cap?","Review 2","5. My Favorite Subject Is Art","6. I'll Go Camping","Review 3"],"2":["7. I Went to the Beach","8. How Much Are These Pants?","Review 4","9. What Does He Look Like?","10. There Is a Bed in the Bedroom","Review 5","11. Where Is Happy Park?","12. I Want to Be a Pilot","Review 6"]},"미래엔(강정진)":{"1":["Hello","Lesson 7 I Visited My Grandpa","Lesson 8 He Has Short Curly Hair","Lesson 9 There Is a Bed in the Bedroom","Link 3 (Lessons 7~9)","Lesson 10 I Get Up at 7","Lesson 11 Where Is the Restaurant?","Lesson 12 What Season Do You Like?","Link 4 (Lessons 10~12)"],"2":["Lesson 1 I'm from Korea","Goodbye","Lesson 2 Can I Take a Picture?","Lesson 3 Whose Bottle Is This?","Link 1 (Lessons 1~3)","Lesson 4 My Favorite Subject Is P.E.","Lesson 5 What Would You Like?","Lesson 6 What Will You Do This Summer?","Link 2 (Lessons 4~6)"]},"비상(우길주)":{"1":["1. Where Are You From?","2. Whose Umbrella Is This?","3. My Favorite Subject Is Art","4. She Has Long Curly Hair","5. Can I Take a Picture?","6. I Want to Grow Tomatoes"],"2":["7. I Visited My Grandparents","8. What Time Do You Get Up?","9. How Much Are These Socks?","10. Would You Like Some Spaghetti?","11. Where Is the Fun Park?","12. What Will You Do This Winter?"]},"아이스크림":{"1":["1. Where Are You From?","2. Can I Use Your Camera?","3. What's in the Living Room?","Digital World 1 / Story World 1","4. Whose Cap Is This?","5. I Get Up at Seven","6. What Will You Do This Summer?","Digital World 2 / Story World 2","Wrap Up 1"],"2":["7. I Went to Jeju-do","8. What's Your Favorite Subject?","9. How Much Are These Shoes?","Digital World 3 / Story World 3","10. Where Is the Library?","11. I Have a Headache","12. What Do Tou Want to Do?","Digital World 4 / Story World 4","Wrap Up 2"]},"천재(김태은)":{"1":["Lesson 1. I’m from Spain","Lesson 2. Do You Want Some Soup?","Culture 1","Lesson 3. Can I Sit Here?","Lesson 4. Whose Bottle Is This?","Culture 2","Lesson 5. Let’s Go Camping","Lesson 6. What Time Do You Get Up?","Culture 3","Review 1","Lesson 7. I Went to the Beach"],"2":["Lesson 8. My Favorite Subject Is Science","Culture 4","Lesson 9. What’s in the Bedroom?","Lesson 10. Where Is the Bookstore?","Culture 5","Lesson 11. I Want to Be a Cook","Lesson 12. I Will Join a Ski Camp","Culture 6","Review 2","Ready, Action!"]},"천재(이동환)":{"1":["Lesson 1. Where Are You From?","Lesson 2. I'd Like a Chicken Sandwich","Lesson 3. Whose Jacket Is This?","Culture Project 1","Lesson 4. What Time Do You Go to Bed?","Lesson 5. My Favorite Subject Is Art","Lesson 6. What Will You Do This Summer?","Into the Story 1","Jump Up 1"],"2":["Lesson 7. I Visited My Cousin","Lesson 8. How Much Are These Pants?","Lesson 9. Can I Take a Picture?","Culture Project 2","Lesson 10. She Has Long Straight Hair","Lesson 11. Where Is the Market?","Lesson 12. I Want to Be a Robot Engineer","Into the Story 2","Jump Up 2"]},"천재(함순애)":{"1":["Lesson 1. Where Are You From?","Lesson 2. What Are These?","Lesson 3. Can I Take Pictures?","Lesson 4. Whose Pen Is This?","Lesson 5. Let's Go Shopping","Lesson 6. What Will You Do This Summer?","Review 1"],"2":["Lesson 7. I Went to a Watermelon Festival","Lesson 8. What Would You Like?","Lesson 9. They Are Twenty Thousand Won","Lesson 10. What Time Do You Get Up?","Lesson 11. My Favorite Subject Is Math","Lesson 12. What Do You Want to Be?","Review 2"]}},"mus":{"YBM(양소영)":{"1":["1. 음악으로 시작하는 봄","2. 음악으로 자라나는 여름"],"2":["3. 음악으로 열매 맺는 가을","4. 음악으로 하나 되는 겨울"]},"금성(김용희)":{"1":["1. 음악, 생각이 열려요","2. 음악, 기쁨이 넘쳐요"],"2":["3. 음악, 행복을 나눠요","4. 음악, 꿈을 키워요"]},"동아(최미영)":{"1":["1. 신나요, 음악 시간이","2. 느껴요, 음악의 아름다움을"],"2":["3. 함께해요, 음악의 즐거움을","4. 가득해요, 음악의 기쁨이"]},"미래엔(조성기)":{"1":["1 음악의 즐거움","2 음악의 아름다움","악기의 음색 - 서양의 오케스트라 악기","3 음악의 다양함"],"2":["4 음악의 어울림","디지털 기기를 활용해요","부록"]},"비상(주대창)":{"1":["1. 음악의 아름다움을 느껴요","2. 음악과 친구가 되어요"],"2":["3. 음악의 즐거움을 함께해요","4. 음악으로 행복을 나누어요"]},"아이스크림":{"1":["1. 봄, 친구들의 이름이 꽃핀다","2. 마음, 세상을 향해 두 팔을 벌린다"],"2":["3. 노래, 함께 부르면 축제가 된다","4. 발자국, 눈 위에 나만의 길을 새긴다"]},"지학사(허정미)":{"1":["1. 음악과 만나요","2. 음악을 열어요","3. 음악과 놀아요"],"2":["4. 음악을 나누어요","부록. 참고곡"]},"천재(최은아)":{"1":["1. 톡톡, 새롭게 출발해요","2. 폴짝, 신나게 즐겨요"],"2":["3. 쑥쑥, 함께 자라요","4. 활짝, 아름답게 펼쳐요"]}},"pe":{"YBM(이기청)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현","4. 프로젝트 학습"]},"교학사(김방출)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"금성(이제행)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"동아(최의창)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"미래엔(안양옥)":{"1":["1 운동 - 건강 체력과 성장 발달","2 스포츠 - 스포츠의 유형별 활동"],"2":["3 표현 - 스포츠 표현과 전통 표현"]},"비상(송지환)":{"1":["운동","스포츠"],"2":["표현"]},"아이스크림":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"지학사(신기철)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"천재(고문수)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]}}},"6":{"sci":{"미래엔(양일호)":{"1":["1 산과 염기","[보완] 기후변화와 우리 생활","2 물체의 운동","3 식물의 구조와 기능","4 지구의 운동","[보완] 힘과 우리 생활","[보완] 지구와 바다","[보완] 감염병과 건강한 생활","[보완] 밤하늘 관찰","[보완] 여러 가지 기체"],"2":["1 계절의 변화","2 물질의 연소","3 전기의 이용","4 과학과 나의 진로","[보완] 빛의 성질","[보완] 우리 몸의 구조와 기능","[보완] 자원과 에너지"]},"비상(강석진)":{"1":["1. 산과 염기","2. 물체의 운동","3. 식물의 구조와 기능","4. 지구의 운동"],"2":["1. 계절의 변화","2. 물질의 연소","3. 전기의 이용","4. 과학과 나의 진로"]},"아이스크림":{"1":["안전하게 탐구하기","1. 산과 염기","2. 물체의 운동","3. 식물의 구조와 기능","4. 지구의 운동","보완. 힘과 우리 생활 (22개정 3-1)","보완. 지구와 바다 (22개정 3-2)","보완. 감염병과 건강한 생활 (22개정 3-2)","보완. 밤하늘 관찰 (22개정 4-2)","보완. 여러 가지 기체 (22개정 4-2)","보완. 기후변화와 우리 생활 (22개정 4-2)"],"2":["안전하게 탐구하기","1. 계절의 변화","2. 물질의 연소","3. 전기의 이용","4. 과학과 나의 진로","보완. 빛의 성질 (22개정 5-1)","보완. 우리 몸의 구조와 기능 (22개정 5-1)","보완. 자원과 에너지 (22개정 5-2)"]},"지학사(권치순)":{"1":["안전. 과학 수업 안전 수칙","0. 해결해요, 과학 탐구","1. 산과 염기","2. 물체의 운동","3. 식물의 구조와 기능","4. 지구의 운동"],"2":["1. 계절의 변화","2. 물질의 연소","3. 전기의 이용","4. 과학과 나의 진로"]},"천재(정용재)":{"1":["1. 산과 염기","2. 물체의 운동","3. 식물의 구조와 기능","4. 지구의 운동","[보완] 힘과 우리 생활","[보완] 지구와 바다","[보완] 감염병과 건강한 생활","[보완] 밤하늘 관찰","[보완] 여러 가지 기체","[보완] 기후변화와 우리 생활"],"2":["1. 계절의 변화","2. 물질의 연소","3. 전기의 이용","4. 과학과 나의 진로","[보완] 빛의 성질","[보완] 우리 몸의 구조와 기능","[보완] 자원과 에너지"]}},"kor":{"국정":{"1":["독서. 같은 주제에 대한 책을 읽고 생각을 나누어요","1. 자신의 삶과 관련지어 읽어요","2. 바르게 고쳐 써요","3. 절차를 지키며 토론해요","매체. 매체 자료를 만들어요","4. 상황에 맞게 표현해요","5. 자신의 글쓰기 과정을 살펴봐요","6. 비판적으로 읽어요"],"2":["독서. 다양한 책을 읽고 문제를 해결해요","1. 깊이 있게 감상해요","2. 궁금한 점을 해결해요","3. 보거나 듣고 판단해요","매체. 매체 이용 습관을 돌아봐요","4. 소중한 우리말","5. 언어와 소통","6. 시와 이야기로 표현해요"]}},"eth":{"국정":{"1":["1. 나는 꿈 요리사","2. 다름을 존중하는 우리","3. 인공지능 로봇 그리고 나","4. 인공지능으로 일하는 미래"],"2":["5. 통일 한반도의 어느 날","6. 사랑, 우리를 넘어 세계로","7. 우리 모두의 미래를 위한 선택","8. 우리가 꿈꾸는 세상을 위하여"]}},"art":{"교학사(김해경)":{"1":["1. 한눈에 반한 미술"],"2":["2. 미술에 물들자"]},"금성(김정선)":{"1":["1. 모여라! 함께하는 미술","2. 느껴라! 감각하는 미술","3. 찾아라! 소통하는 미술"],"2":["4. 펼쳐라! 시도하는 미술"]},"동아(김정희)":{"1":["1. 보이는 맛과 소리","2. 색과 빛으로 말하는 세상","3. 다양한 재료와 도구로 그려요","4. 생활을 바꾸는 디자인","5. 미술 작품 속 시대와 지역","창의·융합 프로젝트 - 우리는 세계 평화 지킴이!","미술 탐험대 - 피카소의 세계 평화","미술 놀이터 - 글자로 포토 카드 꾸미기"],"2":["6. 이미지로 말해요","7. 생활 속 재료의 변신","8. 나는야, 미래의 건축가","9. 멋스러운 우리 글자","10. 움직이는 그림 애니메이션","창의·융합 프로젝트 - 함께 여는 학교 미술 전시회","미술 탐험대 - 천경자의 세계 여행","미술 놀이터 - 씽씽! 조이트로프 장난감"]},"미래엔(류재만)":{"1":["1 미술로 바라보는 세상"],"2":["2 생각이 자라나는 미술"]},"비상(이재영)":{"1":["1. 꿈으로 빛나는 미술"],"2":["2. 미술로 펼치는 세상"]},"아이스크림":{"1":["1. 하나로 어디까지?","2. 재미를 한 땀 한 땀","3. 지구, 나로부터","4. 풍경에 풍덩","5. 획을 따라 피어나다","6. 내 마음이 보이니?","7. 살아나는 입체"],"2":["8. 그동안 놓쳤던 이야기","9. 영감 툭, 생각 팡","10. 지붕 없어도 미술관","11. 색다르게 찍어","12. 예술적 정리","13. 참지 마 참여!"]},"지학사(송미영)":{"1":["1. 새로운 느낌과 생각","2. 색으로 채워진 세상","3. 재료의 느낌을 살려","4. 만화와 애니메이션","5. 흥미로운 판화","6. 알수록 잘 보이는 미술"],"2":["7. 소통하는 시각 이미지","8. 마음이 끌리는 풍경","9. 자연과 함께하는 건축","10. 함께하는 미술","11. 옛 글씨의 멋스러움","12. 깊이 있는 미술 감상"]},"천재(안금희)":{"1":["1. 세상을 만드는 색","2. 디지털 매체와 새로운 감각","3. 새롭게 느끼고 바라보기","4. 마음이 머무는 풍경","5. 다양한 표현 재료의 변신","6. 타임머신을 타고 떠나는 미술 여행"],"2":["7. 재미있는 디자인","8. 건축으로 떠나는 세계여행","9. 멋스러운 우리 글씨","10. 나도 영상 제작자","11. 움직임을 입체로 표현해요","12. 일상에서 찾는 미술 전시"]}},"soc":{"YBM(남상준)":{"1":["1. 평화 통일을 위한 노력, 민주화와 산업화","2. 민주주의와 시민의 참여","3. 지구, 대륙 그리고 국가들"],"2":["1. 세계의 자연환경","2. 시장경제와 국가 간 거래","3. 지구촌 사람들"]},"동아(박영석)":{"1":["1. 평화 통일을 위한 노력, 민주화와 산업화","2. 민주주의와 시민 참여","3. 지구, 대륙 그리고 국가들","[보완] 독도의 가치와 중요성"],"2":["1. 세계의 자연환경","2. 시장경제와 국가 간 거래","3. 지구촌 사람들"]},"미래엔(전종한)":{"1":["1 평화 통일을 위한 노력, 민주화와 산업화","2 민주주의와 시민 참여","3 지구, 대륙 그리고 국가들"],"2":["1 세계의 자연환경","2 시장경제와 국가 간 거래","3 지구촌 사람들"]},"비상(설규주)":{"1":["평화 통일을 위한 노력, 민주화와 산업화","민주주의와 시민 참여","지구, 대륙 그리고 국가들"],"2":["세계의 자연환경","시장경제와 국가 간 거래","지구촌 사람들"]},"아이스크림":{"1":["1. 평화 통일을 위한 노력, 민주화와 산업화","2. 민주주의와 시민 참여","3. 지구, 대륙 그리고 국가들"],"2":["1. 세계의 자연환경","2. 시장경제와 국가 간 거래","3. 지구촌 사람들"]},"지학사(이간용)":{"1":["보완. 우리나라 국토 여행","1. 평화 통일을 위한 노력, 민주화와 산업화","2. 민주주의와 시민 참여","3. 지구, 대륙 그리고 국가들"],"2":["1. 세계의 자연환경","2. 시장 경제와 국가 간 거래","3. 지구촌 사람들"]},"천재(김정인)":{"1":["1. 평화 통일을 위한 노력, 민주화와 산업화","2. 민주주의와 시민 참여","3. 지구, 대륙 그리고 국가들","[보완] 우리 땅 독도"],"2":["1. 세계의 자연환경","2. 시장경제와 국가 간 거래","3. 지구촌 사람들","[보완] 우리 땅 독도"]},"천재(박기범)":{"1":["1. 평화 통일을 위한 노력, 민주화와 산업화","2. 민주주의와 시민 참여","3. 지구, 대륙 그리고 국가들","[보완] 우리 땅 독도"],"2":["1. 세계의 자연환경","2. 시장경제와 국가 간 거래","3. 지구촌 사람들","[보완] 우리 땅 독도"]}},"math":{"YBM(류희찬)":{"1":["1단원 분수의 나눗셈","2단원 각기둥과 각뿔","3단원 소수의 나눗셈","4단원 비와 비율","5단원 띠그래프와 원그래프","6단원 직육면체의 부피와 겉넓이"],"2":["1단원 분수의 나눗셈","2단원 공간과 입체","3단원 소수의 나눗셈","4단원 원의 둘레와 넓이","5단원 비례식과 비례배분","6단원 원기둥, 원뿔, 구"]},"동아(나귀수)":{"1":["1. 분수의 나눗셈","2. 각기둥과 각뿔","3. 소수의 나눗셈","4. 비와 비율","5. 띠그래프와 원그래프","6. 직육면체의 겉넓이와 부피"],"2":["1. 분수의 나눗셈","2. 소수의 나눗셈","3. 공간과 입체","4. 비례식과 비례배분","5. 원주율과 원의 넓이","6. 원기둥, 원뿔, 구"]},"미래엔(장혜원)":{"1":["1 분수의 나눗셈","2 각기둥과 각뿔","3 소수의 나눗셈","4 비와 비율","5 여러 가지 그래프","6 직육면체의 겉넓이와 부피"],"2":["1 분수의 나눗셈","2 공간과 입체","3 소수의 나눗셈","4 비례식과 비례배분","5 원의 둘레와 넓이","6 원기둥, 원뿔, 구"]},"비상(방정숙)":{"1":["학기 초","1. 분수의 나눗셈","2. 각기둥, 각뿔","수학을 잇기","3. 소수의 나눗셈","4. 비와 비율","5. 여러 가지 그래프","6. 직육면체의 겉넓이와 부피","학기 말"],"2":["학기 초","1. 분수의 나눗셈","2. 공간과 입체","수학을 잇기","3. 소수의 나눗셈","4. 비례식과 비례배분","5. 원의 둘레와 넓이","6. 원기둥, 원뿔, 구","학기 말"]},"아이스크림":{"1":["1. 분수의 나눗셈","2. 각기둥과 각뿔","3. 소수의 나눗셈","4. 비와 비율","5. 여러 가지 그래프","6. 직육면체의 부피와 겉넓이","7. 창의 프로젝트"],"2":["1. 분수의 나눗셈","2. 소수의 나눗셈","3. 공간과 입체","4. 비례식과 비례배분","5. 원의 둘레와 넓이","6. 원기둥, 원뿔, 구","7. 창의 프로젝트"]},"지학사(강문봉)":{"1":["1. 분수의 나눗셈","2. 각기둥과 각뿔","3. 소수의 나눗셈","4. 비와 비율","5. 띠그래프와 원그래프","6. 직육면체의 부피와 겉넓이"],"2":["1. 분수의 나눗셈","2. 소수의 나눗셈","3. 공간과 입체","4. 비례식과 비례배분","5. 원의 넓이","6. 원기둥, 원뿔, 구"]},"천재(박만구)":{"1":["준비학습","1. 분수의 나눗셈","2. 각기둥과 각뿔","3. 소수의 나눗셈","4. 비와 비율","5. 직육면체의 겉넓이와 부피","6. 여러 가지 그래프","프로젝트"],"2":["준비학습","1. 분수의 나눗셈","2. 공간과 입체","3. 소수의 나눗셈","4. 비례식과 비례배분","5. 원의 둘레와 넓이","6. 원기둥, 원뿔, 구","프로젝트"]},"천재(한대희)":{"1":["1. 분수의 나눗셈","2. 각기둥과 각뿔","3. 소수의 나눗셈","4. 비와 비율","5. 자료와 여러 가지 그래프","6. 직육면체의 겉넓이와 부피"],"2":["1. 분수의 나눗셈","2. 소수의 나눗셈","3. 공간과 입체","4. 비례식과 비례배분","5. 원의 넓이","6. 원기둥, 원뿔, 구"]}},"prac":{"YBM(이상원)":{"1":["1. 나의 발달과 주도적 삶","2. 나의 올바른 선택과 실천","3. 디지털 사회와 인공지능"],"2":["4. 발명과 지식 재산의 보호","5. 로봇의 활용과 지속가능한 농업"]},"교학사(최지연)":{"1":["1. 가정생활과 진로 설계","2. 친환경 농업","3. 가정생활의 실천"],"2":["4. 발명과 지식 재산","5. 생활 자원과 지속 가능한 선택","6. 인공지능과 로봇"]},"금성(류청산)":{"1":["1. 가정생활과 나의 진로","2. 데이터와 인공지능","3. 미래 농업과 로봇"],"2":["4. 발명과 지식 재산권","5. 지속가능한 선택과 실천적 생활"]},"동아(서우석)":{"1":["1. 건강한 가정생활과 진로 탐색","2. 나와 우리, 미래를 향한 농업","3. 스스로 실천하는 식생활과 의생활"],"2":["4. 지속 가능한 삶을 위한 생활 자원 관리","5. 세상을 바꾸는 발명 이야기","6. 인공지능과 로봇의 만남"]},"미래엔(이철현)":{"1":["1 가정생활과 진로","2 지속가능한 농업","3 지속가능한 생활 자원 관리","4 발명과 특허"],"2":["5 가정생활의 실천","6 데이터와 인공지능","7 생활과 로봇"]},"비상(송현순)":{"1":["지속가능한 생활과 실천","발명과 기술적 문제 해결","데이터와 인공지능"],"2":["융합 기술과 지속가능","가정생활과 주도적 진로 탐색"]},"아이스크림":{"1":["1. 가정생활과 진로","2. 농업 활동과 미래","3. 지속가능한 선택","4. 발명과 특허","5. 생활 속 인공지능"],"2":["6. 식생활과 의생활","7. 로봇과 융합 기술"]},"지학사(김차명)":{"1":["1. 가정생활과 진로 탐색","2. 생활 자원과 지속가능한 삶","3. 발명과 특허"],"2":["4. 지속가능한 농업과 우리의 미래","5. 바람직한 식생활","6. 인공지능과 로봇의 세계"]},"천재(이춘식)":{"1":["첫 번째 여행. 행복한 가정생활, 희망찬 나의 미래","두 번째 여행. 창의적인 발명과 소중한 지식 재산","세 번째 여행. 즐겁게 실천하는 건강한 식생활, 창의적인 의생활"],"2":["네 번째 여행. 스스로 배우고 행동하는 인공지능과 로봇","다섯 번째 여행. 현재와 미래, 지구를 위한 배려와 나눔의 생활","여섯 번째 여행. 지속가능한 미래를 위한 친환경 농업"]}},"eng":{"YBM(김혜리)":{"1":["Lesson 1 What Grade Are You In?","Lesson 2 I’m Going to Bake Cookies","Lesson 3 How About Planting Trees?","Special Link 1","Lesson 4 When Is the School Festival?","Lesson 5 How Often Do You Exercise?","Lesson 6 Your Ice Cream Is Bigger Than Mine","Special Link 2","Review 1"],"2":["Lesson 7 How Can I Get to the Police Station?","Lesson 8 I Want to Be a Drone Pilot","Lesson 9 Who Painted the Picture?","Special Link 3","Lesson 10 What Season Do You Like?","Lesson 11 I Think It Looks Bright","Lesson 12 Do You Know Anything About Jige?","Special Link 4","Review 2"]},"YBM(최희경)":{"1":["Lesson 1 I’m in the Sixth Grade","Lesson 2 What Do You Want to Be?","Special Lesson 1 My Toon","Lesson 3 When Is Your Birthday?","Lesson 4 What’s Wrong?","Special Lesson 2 My Toon","Lesson 5 Who Painted This Picture?","Lesson 6 I’m Going to Play Soccer","Special Lesson 3 My Toon"],"2":["Lesson 7 I’d Like to Have WatermeIon Juice","Lesson 8 Who Is Faster?","Special Lesson 4 My Toon","Lesson 9 How Can I Get to the Library?","Lesson 10 How Often Do You Eat Breakfast?","Special Lesson 5 My Toon","Lesson 11 Do You Know about the Space Station?","Lesson 12 Why Are You Happy?","Special Lesson 6 My Toon"]},"동아(정은숙)":{"1":["1. I'm in the Sixth Grade","2. What Would You Like to Have?","Review 1","3. I Have a Runny Nose","4. When Is the Field Trip?","Review 2","5. How About Turning Off the Water?","6. Do You Know Anything About Yakgwa?","Review 3"],"2":["7. How Often Do You Exercise?","8. Why Are You Happy?","Review 4","9. I'm Going to Walk the Dog","10. I'm Taller Than You","Review 5","11. How Can I Get to the Library?","12. What Do You Think?"]},"미래엔(강정진)":{"1":["Hello","Lesson 7 How Can I Get to the Museum?","Lesson 8 I'm Stronger Than You","Lesson 9 What Do You Think?","Link 3 (Lessons 7~9)","Lesson 10 How Often Do You Work Out?","Lesson 11 How About Planting Trees?","Lesson 12 What Are You Going to Do This Afternoon?","Link 4 (Lessons 10~12)"],"2":["Lesson 1 I'm in the Sixth Grade","Goodbye","Lesson 2 I Want to Be a Cook","Lesson 3 I Have a Headache","Link 1 (Lessons 1~3)","Lesson 4 When Is Your Birthday?","Lesson 5 How Much Are These Shoes?","Lesson 6 I Know About It","Link 2 (Lessons 4~6)"]},"비상(우길주)":{"1":["1. My Classroom Is on the Third Floor","2. Why Are You Sad?","3. When Is the Book Festival?","4. I Have a Headache","5. A Basketball Is Bigger Than a Baseball","6. I’m Going to Go Camping"],"2":["7. How Was Your Trip?","8. How Often Do You Brush Your Teeth?","9. Do You Know Anything About Jupiter?","10. Don’t Forget to Use a Cup","11. What Do You Think?","12. I Want to Be a Gardener"]},"아이스크림":{"1":["1. What Grade Are You In?","2. What Do You Want to Be?","3. When Is the Field Trip?","Digital World 1 / Around the World 1","4. He Has Short Curly Hair","5. How Often Do You Exercise?","6. I'm Going to Go on a Trip","Digital World 2 / Around the World 2","Wrap Up 1"],"2":["7. What Season Do You Like?","8. I'm Faster Than You","9. How Can I Get to the Musuem?","Digital World 3 / Around the World 3","10. I'd Like to Have the Fruit Salad","11. Do You Know About Songpyeon?","12. We Should Save the World","Digital World 4 / Around the World 4","Wrap Up 2"]},"천재(김태은)":{"1":["Lesson 1. What Grade Are You In?","Lesson 2. I Have a Cold","Culture 1","Lesson 3. When Is Your Birthday?","Lesson 4. She Has Short Curly Hair","Culture 2","Lesson 5. I’m Going to Meet My Friends","Lesson 6. Which Is Bigger?","Culture 3","Review 1","Lesson 7. I Think It’s Fun"],"2":["Lesson 8. How Often Do You Exercise?","Culture 4","Lesson 9. How Can I Get to the Market?","Lesson 10. Who Painted the Picture?","Culture 5","Lesson 11. Why Are You So Happy?","Lesson 12. We Should Save the Earth","Culture 6","Review 2","Ready, Action!"]},"천재(이동환)":{"1":["Lesson 1. I'm in the Sixth Grade","Lesson 2. When Is the Dance Festival?","Lesson 3. How Can I Get to the Museum?","Culture Project 1","Lesson 4. I Have a Headache","Lesson 5. I'm Going to Bake Cookies","Lesson 6. How Often Do You Wash Your Hands?","Into the Story 1","Jump Up 1"],"2":["Lesson 7. Jua Is Faster Than Sora","Lesson 8. Who Drew This Painting?","Lesson 9. What Season Do You Like?","Culture Project 2","Lesson 10. Do You Know Anything About Hanok?","Lesson 11. We Should Save the Earth","Lesson 12. Will You Come to My Graduation?","Into the Story 2","Jump Up 2"]},"천재(함순애)":{"1":["Lesson 1. What Grade Are You In?","Lesson 2. What Season Do You Like?","Lesson 3. When Is Your Birthday?","Lesson 4. Why Are You Happy?","Lesson 5. Where Is ABC Library?","Lesson 6. He Has Blue Eyes","Review 1"],"2":["Lesson 7. Can You Come to the Movie Festival?","Lesson 8. It's Taller Than the Tree","Lesson 9. What Are You Going to Do?","Lesson 10. How Often Do You Eat Vegetables?","Lesson 11. Do You Know Anything About Tuho?","Lesson 12. We Made a Class Album","Review 2"]}},"mus":{"YBM(양소영)":{"1":["1. 음악으로 시작하는 봄","2. 음악으로 자라나는 여름"],"2":["3. 음악으로 열매 맺는 가을","4. 음악으로 하나 되는 겨울"]},"금성(김용희)":{"1":["1. 음악, 생각이 열려요","2. 음악, 기쁨이 넘쳐요"],"2":["3. 음악, 행복을 나눠요","4. 음악, 꿈을 키워요"]},"동아(최미영)":{"1":["1. 신나요, 음악 시간이","2. 느껴요, 음악의 아름다움을","3. 함께해요, 음악의 즐거움을"],"2":["4. 가득해요, 음악의 기쁨이"]},"미래엔(조성기)":{"1":["1 음악의 즐거움","2 음악의 아름다움","악기의 음색 - 우리나라 악기","3 음악의 다양함"],"2":["4 음악의 어울림","음악으로 꿈을 찾아요","부록"]},"비상(주대창)":{"1":["1. 음악으로 여행을 떠나요","2. 음악으로 마음을 가꾸어요"],"2":["3. 음악으로 생각을 펼쳐요","4. 음악의 가치를 나누어요"]},"아이스크림":{"1":["1. 우리, 푸르고 아름답다","2. 손, 함께 잡으면 멀리 갈 수 있다"],"2":["3. 기쁨, 온 우주가 노래하고 춤춘다","4. 꿈, 정해지지 않아 무엇이든 될 수 있다"]},"지학사(허정미)":{"1":["1. 음악과 만나요","2. 음악을 열어요","3. 음악과 놀아요"],"2":["4. 음악을 나누어요","부록. 참고곡"]},"천재(최은아)":{"1":["1. 톡톡, 새롭게 출발해요","2. 폴짝, 신나게 즐겨요"],"2":["3. 쑥쑥, 함께 자라요","4. 활짝, 아름답게 펼쳐요"]}},"pe":{"YBM(이기청)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현","4. 프로젝트 학습"]},"교학사(김방출)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"금성(이제행)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"동아(최의창)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"미래엔(안양옥)":{"1":["1 운동 - 운동 체력과 안전","2 스포츠 - 스포츠의 유형별 활동"],"2":["3 표현 - 현대 표현과 전통 표현"]},"비상(송지환)":{"1":["운동","스포츠"],"2":["표현"]},"아이스크림":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"지학사(신기철)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]},"천재(고문수)":{"1":["1. 운동","2. 스포츠"],"2":["3. 표현"]}}}};
/* 예전에 넣어 둔 3학년 목차는 그대로 남겨요(이미 고른 학년이 있어서) */
const UNIT_OLD = {
  '3': {
    math:{'지학사':{'1':['1. 덧셈과 뺄셈', '2. 평면도형', '3. 나눗셈', '4. 곱셈', '5. 길이와 시간', '6. 분수와 소수', '프로젝트'], '2':['1. 곱셈', '2. 원', '3. 나눗셈', '4. 무게와 들이', '5. 분수', '6. 그림그래프', '프로젝트']}},
    mus:{'지학사':{'1':['1. 음악과 만나요', '2. 음악을 열어요', '3. 음악과 놀아요', '4. 음악을 나누어요'], '2':['1. 음악과 만나요', '2. 음악을 열어요', '3. 음악과 놀아요', '4. 음악을 나누어요']}},
    pe:{'지학사':{'1':['1. 운동', '2. 스포츠', '3. 표현'], '2':['1. 운동', '2. 스포츠', '3. 표현']}},
    sci:{'아이스크림미디어':{'1':['1. 힘과 우리 생활', '2. 동물의 생활', '3. 식물의 생활', '4. 생물의 한살이'], '2':['안전하게 탐구하기', '1. 물체와 물질', '2. 지구와 바다', '3. 소리의 성질', '4. 감염병과 건강한 생활']}},
    kor:{'국정':{'1':['1. 생생하게 표현해요', '2. 분명하고 유창하게', '3. 짜임새 있는 글, 재미와 감동이 있는 글', '4. 중요한 내용을 찾아요', '5. 인물에게 마음을 전해요', '6. 자신 있게 읽고 써요', '독서 단원', '매체 단원'], '2':['독서 단원: 계획대로 차근차근 읽어요', '1. 경험과 관련지으며 이해해요', '2. 유창하게 읽고 발표해요', '3. 정확하게 글을 써요', '매체 단원: 온라인 상황에서 글을 써요', '4. 서로 존중하며 대화해요', '5. 사전으로 여는 세상', '6. 감상과 표현의 즐거움']}},
    eth:{'국정':{'1':['1. 나를 찾아 떠나는 여행', '2. 성실하게 사는 삶', '3. 함께하는 우리 가족', '4. 인공지능 로봇 연구소에 가요'], '2':['5. 너와 나의 공감', '6. 함께 가는 공정의 길', '7. 생명을 소중히 여기는 우리', '8. 더 나은 세상을 위한 탐구']}},
    soc:{'천재교과서(박)':{'1':['1. 우리가 사는 곳', '2. 일상에서 만나는 과거'], '2':['1. 사회 변화와 다양한 문화', '2. 옛날과 오늘날의 생활 모습']}},
    eng:{'천재교과서(함)':{'1':['1. Hello, ABC!', '2. Hi, I\'m Momo', 'Special 1', '3. What\'s This?', '4. Stand Up, Please', 'Special 2', '5. How Many Cows?', '6. Do You Have a Pencil?', 'Special 3'], '2':['7. What Color Is It?', '8. I Like Apples', 'Special 4', '9. Wow, It\'s Big!', '10. Can You Jump?', 'Special 5', '11. He\'s My Dad', '12. How\'s the Weather?', 'Special 6', 'Review']}},
    art:{'동아출판':{'1':['1. 조형 요소와 놀자', '2. 생활 속 미술 만나기', '3. 수채로 표현하기', '4. 움직이는 장난감', '5. 미술 작품 속으로', '창의·융합 프로젝트: 미술관과 박물관을 찾아서', '미술 탐험대: 마티스의 종이 오리기', '미술 놀이터: 꿀렁꿀렁 물 만난 그림'], '2':['6. 온몸으로 느껴요', '7. 자세히 보아요', '8. 함께 사는 우리 마을', '9. 디지털 도구로 그려요', '10. 먹으로 그린 그림', '창의·융합 프로젝트: 세계 명절 음식 만나기', '미술 탐험대: 신사임당의 초충도', '미술 놀이터: 팡팡! 풍선 폭죽 만들기']}}
  }
};
Object.entries(UNIT_OLD).forEach(([g, ss]) => Object.entries(ss).forEach(([sj, ps]) => { const t = ((UNIT_LIB[g] = UNIT_LIB[g] || {})[sj] = UNIT_LIB[g][sj] || {}); Object.entries(ps).forEach(([pb, v]) => { if (!t[pb]) t[pb] = v; }); }));
const UN = {open:new Set(), add:null, edit:false};
const gradeNum = () => { const m = String(S.settings.gradeName || '').match(/(\d)/); return m ? m[1] : '3'; };
const curSem = () => { const m = today().getMonth() + 1; return m >= 3 && m <= 7 ? '1' : '2'; };
function unitCfg(subj){ const u = (S.gunits || {})[subj] || {}; return {pub:u.pub || '', custom:u.custom || {}}; }
function unitLibPubs(subj){ return Object.keys(((UNIT_LIB[gradeNum()] || {})[subj]) || {}); }
function unitList(subj, sem){
  const c = unitCfg(subj), lib = (((UNIT_LIB[gradeNum()] || {})[subj] || {})[c.pub] || {})[sem];
  return (lib && lib.length ? lib : (c.custom[sem] || [])).slice();
}
async function unitSave(subj, patch){
  S.gunits = S.gunits || {}; S.gunits[subj] = Object.assign({}, S.gunits[subj] || {}, patch);
  try { await S.db.doc('grade/units').set(JSON.parse(JSON.stringify(S.gunits))); } catch (e){ wErr(e, true); }
}
function renderUnits(subj, list){
  const sem = UN.sem || curSem(), c = unitCfg(subj), pubs = unitLibPubs(subj), units = unitList(subj, sem);
  const can = S.canWrite;
  $('#unit-bar').innerHTML = `<div class="un-bar">
    <div class="seg" role="group" aria-label="학기">${['1', '2'].map(x => `<button type="button" data-unsem="${x}" aria-pressed="${sem === x}">${gradeNum()}-${x}</button>`).join('')}</div>
    <label class="row" style="gap:6px">출판사 <select id="un-pub" ${can ? '' : 'disabled'} style="width:auto"><option value="">${pubs.length ? '고르기' : '직접 만든 목차'}</option>${pubs.map(p => `<option value="${esc(p)}" ${c.pub === p ? 'selected' : ''}>${esc(p)}${((UNIT_OLD[gradeNum()] || {})[subj] || {})[p] ? ' (예전 목차)' : ''}</option>`).join('')}<option value="__own" ${(c.pub && !pubs.includes(c.pub)) || UN.own ? 'selected' : ''}>${c.pub && !pubs.includes(c.pub) ? esc(c.pub) + ' (직접)' : '목록에 없어요'}</option></select></label>${UN.own ? `<input id="un-pubname" placeholder="출판사 이름 (예: 천재교과서)" style="width:180px" value="${esc(c.pub && !pubs.includes(c.pub) ? c.pub : '')}">` : ''}
    <span class="grow"></span>${can ? `<button type="button" class="btn small" id="un-jdo" title="학년 진도표(한글 파일)에서 모든 과목 단원을 한 번에 가져와요">진도표 올리기</button><button type="button" class="btn small" id="un-edit">${units.length ? '목차 고치기' : '목차 넣기'}</button>` : ''}</div>
    ${UN.edit ? `<div class="un-edit"><p class="hint" style="margin:0 0 4px">${esc(subjName(subj))} ${gradeNum()}-${sem} 단원을 한 줄에 하나씩 적거나 붙여 넣어요. 교과서 차례에서 단원 이름만 복사해 와도 돼요. 동학년 모두에게 같이 보여요.</p>
      <textarea id="un-text" rows="7" placeholder="1. 물체와 물질&#10;2. 지구와 바다&#10;3. 소리의 성질">${esc(units.join('\n'))}</textarea>
      <div class="row" style="margin-top:6px"><span class="grow"></span><button type="button" class="btn small" id="un-cancel">취소</button><button type="button" class="btn small primary" id="un-save">저장</button></div></div>` : ''}`;
  const keyOf = l => l.unit && l.unit.startsWith(sem + '|') ? l.unit.slice(2) : (l.unit ? '__other' : '');
  const groups = [['', '단원 무관']].concat(units.map((u, i) => [u, u]));
  const linkChip = lkChip;
  const rowLinks = key => list.filter(l => keyOf(l) === key);
  /* 왼쪽: 단원 제목 목록 · 오른쪽: 고른 단원의 자료 */
  const split = n => { const m = String(n).match(/^\s*(\d+)\s*[.)]?\s/); return {num:m ? String(+m[1]).padStart(2, '0') : '', nm:String(n).replace(/^\s*\d+\s*[.)]?\s+/, '')}; };
  if (UN.sel == null || UN.sel >= groups.length) UN.sel = groups.length > 1 ? 1 : 0;
  const nav = groups.map(([key, name], gi) => { const n = rowLinks(key).length, sp = gi === 0 ? {num:'', nm:name} : split(name);
    return `<button type="button" class="un-nav-it ${UN.sel === gi ? 'on' : ''} ${gi === 0 ? 'any' : ''}" data-unsel="${gi}" aria-current="${UN.sel === gi}"><span class="un-n">${sp.num || (gi === 0 ? '·' : '•')}</span><span class="t">${esc(sp.nm)}</span>${n ? `<span class="c">${n}</span>` : ''}</button>`; }).join('');
  const [skey, sname] = groups[UN.sel], ls = rowLinks(skey), ssp = UN.sel === 0 ? {num:'', nm:sname} : split(sname);
  const body = `<div class="un-pane-h">${ssp.num ? `<span class="un-n">${ssp.num}</span>` : ''}<h3>${esc(ssp.nm)}</h3><span class="hint">자료 ${ls.length}개</span></div>
    <div class="un-items">${ls.map(l => `<div class="un-li">${linkChip(l)}<span class="hint un-url">${esc(lkSub(l))}</span>${lkCpBtn(l)}<span class="grow"></span>${can ? `<select class="lsubj" data-unmove="${l.id}" aria-label="단원 옮기기"><option value="">단원 무관</option>${units.map(u => `<option value="${esc(u)}" ${keyOf(l) === u ? 'selected' : ''}>${esc(u.replace(/^\s*\d+\s*[.)]\s*/, ''))}</option>`).join('')}</select>${IC_X(`data-act="link-del" data-id="${l.id}"`, S.armed === 'link:' + l.id)}` : ''}</div>`).join('') || '<p class="hint" style="margin:6px 2px">아직 자료가 없어요. 아래에 넣어 주세요.</p>'}</div>
    ${can ? `<form class="un-add" data-unadd="${esc(skey)}"><input type="text" placeholder="자료 이름" aria-label="자료 이름"><textarea rows="1" placeholder="https:// 주소 또는 줄글" aria-label="주소나 글"></textarea><button type="button" class="btn small" data-lkpic title="사진 올리기">사진</button><button type="button" class="btn small" data-lkfile title="파일 올리기 (3MB까지)">파일</button><button type="submit" class="btn small primary">넣기</button></form>` : ''}`;
  let h = `<div class="un-split"><nav class="un-nav" aria-label="단원">${nav}</nav><section class="un-pane">${body}</section></div>`;
  const other = list.filter(l => keyOf(l) === '__other');
  if (other.length) h += `<p class="hint" style="margin:8px 0 0">다른 학기 단원에 넣은 자료 ${other.length}개는 ${gradeNum()}-${sem === '1' ? '2' : '1'}을 누르면 보여요.</p>`;
  if (!units.length && !UN.edit) h = `<div class="jd-empty" style="margin-bottom:8px">${esc(subjName(subj))} ${gradeNum()}-${sem} 목차가 아직 없어요.${can ? ' 위 "진도표 올리기"로 학년 진도표(한글 파일)를 올리면 모든 과목 단원이 한 번에 들어가요. "목차 넣기"로 단원 이름을 직접 붙여 넣어도 돼요. 동학년 모두에게 같이 보여요.' : ''}</div>` + h;
  $('#links').innerHTML = h;
}
$('#unit-bar').addEventListener('click', async e => {
  const sb = e.target.closest('[data-unsem]'); if (sb){ UN.sem = sb.dataset.unsem; UN.open.clear(); renderLinks(); return; }
  const subj = S.linkSubj;
  if (e.target.id === 'un-edit'){ UN.edit = !UN.edit; renderLinks(); if (UN.edit) $('#un-text').focus(); return; }
  if (e.target.id === 'un-cancel'){ UN.edit = false; renderLinks(); return; }
  if (e.target.id === 'un-jdo'){ $('#un-file').value = ''; $('#un-file').click(); return; }
  if (e.target.id === 'un-save'){
    const sem = UN.sem || curSem(), lines = $('#un-text').value.split('\n').map(x => x.replace(/\s+/g, ' ').trim()).filter(Boolean).slice(0, 40);
    const c = unitCfg(subj), custom = Object.assign({}, c.custom, {[sem]:lines});
    const libHas = unitLibPubs(subj).includes(c.pub);
    UN.edit = false; await unitSave(subj, {custom, pub:libHas ? '' : c.pub}); renderLinks(); toast(`${subjName(subj)} ${gradeNum()}-${sem} 단원 ${lines.length}개를 넣었어요.`);
  }
});
$('#unit-bar').addEventListener('change', async e => {
  if (e.target.id !== 'un-pub' && e.target.id !== 'un-pubname') return;
  let v = e.target.value;
  if (e.target.id === 'un-pubname'){ await unitSave(S.linkSubj, {pub:e.target.value.trim()}); UN.own = false; renderLinks(); return; }
  if (v === '__own'){ UN.own = true; renderLinks(); const i = $('#un-pubname'); if (i) i.focus(); return; }
  UN.own = false; await unitSave(S.linkSubj, {pub:v}); renderLinks();
});
/* 진도표(.hwp/.hwpx)에서 과목별 "단원명" 칸을 모아 목차로 넣어요 */
function cfbStreams(buf){
  const dv = new DataView(buf), u8 = new Uint8Array(buf), END = 0xFFFFFFFA;
  if (dv.getUint32(0, true) !== 0xE011CFD0) throw new Error('cfb');
  const ss = 1 << dv.getUint16(30, true), mss = 1 << dv.getUint16(32, true), q = ss / 4;
  const nfat = dv.getUint32(44, true), dirStart = dv.getUint32(48, true), cutoff = dv.getUint32(56, true), miniStart = dv.getUint32(60, true);
  let x = dv.getUint32(68, true), nd = dv.getUint32(72, true);
  const off = i => 512 + i * ss, fatSecs = [];
  for (let k = 0; k < 109; k++) fatSecs.push(dv.getUint32(76 + k * 4, true));
  while (x < END && nd-- > 0){ for (let k = 0; k < q - 1; k++) fatSecs.push(dv.getUint32(off(x) + k * 4, true)); x = dv.getUint32(off(x) + ss - 4, true); }
  const fat = new Uint32Array(nfat * q);
  fatSecs.slice(0, nfat).forEach((f, j) => { for (let k = 0; k < q; k++) fat[j * q + k] = dv.getUint32(off(f) + k * 4, true); });
  const cat = parts => { const o = new Uint8Array(parts.reduce((a, p) => a + p.length, 0)); let p = 0; parts.forEach(s => { o.set(s, p); p += s.length; }); return o; };
  const chain = st => { const ps = []; let g = 0; while (st < END && g++ < 1e6){ ps.push(u8.subarray(off(st), off(st) + ss)); st = fat[st]; } return cat(ps); };
  const dirs = chain(dirStart), dd = new DataView(dirs.buffer, dirs.byteOffset, dirs.byteLength), ents = [];
  for (let i = 0; i < dirs.length / 128; i++){
    const b = i * 128, nl = dd.getUint16(b + 64, true);
    let name = ''; for (let j = 0; j + 2 < nl; j += 2) name += String.fromCharCode(dd.getUint16(b + j, true));
    ents.push({name, typ:dirs[b + 66], l:dd.getUint32(b + 68, true), r:dd.getUint32(b + 72, true), c:dd.getUint32(b + 76, true), st:dd.getUint32(b + 116, true), sz:dd.getUint32(b + 120, true)});
  }
  const ministream = chain(ents[0].st), mf = miniStart < END ? chain(miniStart) : new Uint8Array(0), mdv = new DataView(mf.buffer, mf.byteOffset, mf.byteLength);
  const read = e => {
    if (e.sz < cutoff){ const ps = []; let st = e.st, g = 0; while (st < END && g++ < 1e6){ ps.push(ministream.subarray(st * mss, (st + 1) * mss)); st = mdv.getUint32(st * 4, true); } return cat(ps).subarray(0, e.sz); }
    return chain(e.st).subarray(0, e.sz);
  };
  const out = {}, seen = new Set();
  const walk = (i, pre) => { if (i >= END || seen.has(i) || !ents[i]) return; seen.add(i); const e = ents[i]; walk(e.l, pre); walk(e.r, pre); const p = pre + '/' + e.name; if (e.typ === 2) out[p] = () => read(e); if (e.typ === 1) walk(e.c, p); };
  walk(ents[0].c, '');
  return out;
}
/* 뒤에 남는 바이트가 있어도 풀린 데까지는 써요 (크롬은 이때 오류를 내요) */
async function inflateLoose(u8){
  const rd = new Blob([u8]).stream().pipeThrough(new DecompressionStream('deflate-raw')).getReader(), ps = [];
  try { for (;;){ const {done, value} = await rd.read(); if (done) break; ps.push(value); } } catch (e){ if (!ps.length) throw e; }
  const o = new Uint8Array(ps.reduce((a, p) => a + p.length, 0)); let p = 0; ps.forEach(x => { o.set(x, p); p += x.length; }); return o;
}
async function hwp5Tables(buf){
  const fs = cfbStreams(buf); if (!fs['/FileHeader']) throw new Error('hwp');
  const comp = fs['/FileHeader']()[36] & 1;
  const secs = Object.keys(fs).filter(p => /^\/BodyText\/Section\d+$/.test(p)).sort((a, b) => +a.split('Section')[1] - +b.split('Section')[1]);
  const tables = [];
  for (const p of secs){
    let b = fs[p]();
    if (comp) b = await inflateLoose(b);
    const dv = new DataView(b.buffer, b.byteOffset, b.byteLength), stack = [];
    let cell = null, i = 0;
    while (i + 4 <= b.length){
      const h = dv.getUint32(i, true), tag = h & 0x3FF, lv = (h >>> 10) & 0x3FF; let sz = h >>> 20; i += 4;
      if (sz === 0xFFF){ sz = dv.getUint32(i, true); i += 4; }
      while (stack.length && lv < stack[stack.length - 1].lv) stack.pop();
      const tb = stack[stack.length - 1];
      if (tag === 77){ const t = {lv, cells:[]}; tables.push(t); stack.push(t); cell = null; }
      else if (tag === 72 && tb && lv === tb.lv && sz >= 16){ cell = {c:dv.getUint16(i + 8, true), r:dv.getUint16(i + 10, true), t:''}; tb.cells.push(cell); }
      else if (tag === 67 && cell){
        let s = '', j = i; const e = i + sz;
        while (j + 1 < e){ const c = dv.getUint16(j, true); if ((c >= 1 && c <= 8) || c === 11 || c === 12 || (c >= 14 && c <= 23)) j += 16; else if (c === 9){ s += ' '; j += 16; } else if (c === 10 || c === 13){ s += ' '; j += 2; } else { if (c >= 32) s += String.fromCharCode(c); j += 2; } }
        cell.t = (cell.t + ' ' + s).replace(/\s+/g, ' ').trim();
      }
      i += sz;
    }
  }
  return tables.map(t => t.cells);
}
function hwpxTables(xmls){
  const tables = [], lname = el => el.localName, kids = (el, n) => [...el.children].filter(c => lname(c) === n);
  const cellText = tc => [...tc.getElementsByTagNameNS('*', 'p')].map(p => [...p.getElementsByTagNameNS('*', 't')].map(t => t.textContent).join('')).join(' ').replace(/\s+/g, ' ').trim();
  xmls.forEach(xml => {
    const doc = new DOMParser().parseFromString(xml, 'application/xml');
    [...doc.getElementsByTagNameNS('*', 'tbl')].forEach(tbl => {
      tables.push(kids(tbl, 'tr').flatMap((tr, ri) => kids(tr, 'tc').map(tc => { const a = kids(tc, 'cellAddr')[0]; return {c:+(a && a.getAttribute('colAddr') || 0), r:+(a && a.getAttribute('rowAddr') || ri), t:cellText(tc)}; })));
    });
  });
  return tables;
}
const JDO_SUBJ = {'국어':'kor', '수학':'math', '사회':'soc', '과학':'sci', '영어':'eng', '음악':'mus', '미술':'art', '체육':'pe', '도덕':'eth'};
const JDO_SKIP = /^(준비|실천|다가가기|이해하기\s*\d*|실천하기|돌아보기|단원\s*도입|단원\s*마무리|학습\s*내용\s*정리|단원명|단원)$/;
function jdoParse(tables){
  const res = {}; let subj = null, col = null, sem = '', grade = '';
  tables.forEach(cells => {
    const head = cells.find(x => /^단원(명)?$/.test(x.t.replace(/\s/g, '')));
    cells.forEach(x => {
      if (head && x.r >= head.r) return;
      const m = x.t.match(/^\s*([가-힣]+)\s*(?:\(.*?\))?\s*(?:교육과정|연간\s*지도\s*계획|진도표)/); if (m) subj = JDO_SUBJ[m[1]] || '';
      const s = x.t.match(/(\d)\s*학기/); if (s) sem = s[1];
      const g = x.t.match(/(\d)\s*학년/); if (g) grade = g[1];
    });
    if (head) col = head.c;
    if (!subj || col == null) return;
    const list = res[subj] = res[subj] || [];
    cells.filter(x => x.c === col && (!head || x.r > head.r)).sort((a, b) => a.r - b.r).forEach(x => {
      const t = x.t.replace(/\s+/g, ' ').trim();
      if (!t || /^[◆※]/.test(t) || JDO_SKIP.test(t) || list.includes(t)) return;
      list.push(t);
    });
  });
  Object.keys(res).forEach(k => { res[k] = res[k].slice(0, 40); if (!res[k].length) delete res[k]; });
  return {units:res, sem, grade};
}
$('#un-file').addEventListener('change', async e => {
  const f = e.target.files && e.target.files[0]; if (!f || !S.canWrite) return;
  try {
    const buf = await f.arrayBuffer();
    let tables;
    if (new DataView(buf).getUint32(0, true) === 0xE011CFD0) tables = await hwp5Tables(buf);
    else { const xs = await unzipText(buf, n => /^Contents\/section\d+\.xml$/.test(n)); tables = hwpxTables(Object.keys(xs).sort((a, b) => a.localeCompare(b, 'en', {numeric:true})).map(k => xs[k])); }
    const {units, sem:fs, grade} = jdoParse(tables), keys = Object.keys(units);
    if (!keys.length){ toast('진도표에서 "단원명" 칸을 찾지 못했어요. 과목 이름과 "단원명" 칸이 있는 한글 표인지 확인해 주세요.'); return; }
    const sem = fs || UN.sem || curSem(), done = [], kept = [];
    S.gunits = S.gunits || {};
    keys.forEach(k => {
      const c = unitCfg(k), lib = (((UNIT_LIB[gradeNum()] || {})[k] || {})[c.pub] || {})[sem];
      if (lib && lib.length){ kept.push(subjName(k)); return; }
      S.gunits[k] = Object.assign({}, S.gunits[k] || {}, {custom:Object.assign({}, c.custom, {[sem]:units[k]})});
      done.push(subjName(k));
    });
    if (done.length){ try { await S.db.doc('grade/units').set(JSON.parse(JSON.stringify(S.gunits))); } catch (er){ wErr(er, true); } }
    UN.sem = sem; UN.open.clear(); renderLinks();
    toast(`${gradeNum()}-${sem} ${done.length ? done.join('·') + ' 단원을 넣었어요.' : '새로 넣은 과목이 없어요.'}${kept.length ? ` ${kept.join('·')}은(는) 고른 출판사 목차가 있어서 그대로 뒀어요.` : ''}${grade && grade !== gradeNum() ? ` (파일은 ${grade}학년 진도표예요)` : ''}`);
  } catch (er){ console.error(er); toast('파일을 읽지 못했어요. 한글 파일(.hwp, .hwpx)인지 확인해 주세요.'); }
});
$('#links').addEventListener('click', e => {
  const us = e.target.closest('[data-unsel]'); if (us){ UN.sel = +us.dataset.unsel; renderLinks(); const b = $(`#links [data-unsel="${UN.sel}"]`); if (b) b.focus(); return; }
  const tg = e.target.closest('[data-untg]'); if (!tg || e.target.closest('a, [data-lk]')) return;
  const i = +tg.dataset.untg; UN.open.has(i) ? UN.open.delete(i) : UN.open.add(i); renderLinks();
});
$('#links').addEventListener('submit', async e => {
  const f = e.target.closest('[data-unadd]'); if (!f) return; e.preventDefault();
  const ti = f.querySelector('input'), ui = f.querySelector('textarea');
  const key = f.dataset.unadd, sem = UN.sem || curSem();
  if (await lkAddText(ti, ui, S.linkSubj, key ? sem + '|' + key : '') === true) toast('자료를 넣었어요.');
});
$('#links').addEventListener('change', async e => {
  const sel = e.target.closest('[data-unmove]'); if (!sel) return;
  const sem = UN.sem || curSem();
  try { await S.db.doc('links/' + sel.dataset.unmove).update({unit:sel.value ? sem + '|' + sel.value : ''}); } catch (er){ wErr(er, true); }
});
/* ---------- 수업자료: 링크·글·사진·파일 ---------- */
const isYT = u => /^https?:\/\/([\w-]+\.)?(youtube\.com|youtu\.be|youtube-nocookie\.com)\//i.test(u || '');
const lkKind = l => (l.files || []).length ? 'file' : (l.imgs || []).length ? 'img' : (!l.url && l.body) ? 'text' : 'link';
const LK_LBL = {link:'', text:'글', img:'사진', file:'파일'};
function lkSub(l){ const k = lkKind(l); return k === 'link' ? (l.url || '').replace(/^https?:\/\//, '') : k === 'text' ? (l.body || '').replace(/\s+/g, ' ') : k === 'img' ? `사진 ${(l.imgs || []).length}장` : (l.files || []).map(f => f.name).join(', '); }
const lkCpBtn = l => lkKind(l) === 'link' && /^https?:\/\//i.test(l.url || '') ? `<button type="button" class="lk-cp" data-lkcp="${esc(l.id)}" title="주소 복사" aria-label="${esc(l.title || '')} 주소 복사">주소 복사</button>` : '';
document.addEventListener('click', e => { const b = e.target.closest('[data-lkcp]'); if (!b) return; e.preventDefault(); e.stopPropagation(); const l = S.links.find(x => x.id === b.dataset.lkcp); if (l) lkCopy(l.url, null); }, true);
function lkChip(l){
  const k = lkKind(l), ok = /^https?:\/\//i.test(l.url || ''), inner = `<i></i>${k === 'link' && isYT(l.url) ? '<span class="yt-ico" title="유튜브 영상" aria-label="유튜브"></span>' : ''}${LK_LBL[k] ? `<em class="lk-k">${LK_LBL[k]}</em>` : ''}${esc(l.title || l.url || LK_LBL[k])}`;
  return k === 'link' && ok ? `<a class="un-chip" href="${esc(l.url)}" target="_blank" rel="noopener noreferrer" data-lk="${esc(l.id)}" title="${esc(l.url)}">${inner}</a>` : `<button type="button" class="un-chip k-${k}" data-lk="${esc(l.id)}">${inner}</button>`;
}
const lkFdoc = (fid, i) => S.db.doc(`opsfiles/${fid}_${i}`);
function lkDropFile(f){ return fileDrop(f, lkFdoc); }
/* 둘째 칸이 주소처럼 생겼으면 링크, 아니면 줄글로 넣어요 */
/* 여러 자료를 한꺼번에: 주소 줄마다 하나씩, 주소 위에 적힌 줄(들)이 그 자료 이름이 돼요 */
const LK_URL_RE = /https?:\/\/[^\s<>"']+/i;
function lkSplitMany(text){
  const out = []; let pend = [];
  String(text || '').split(/\r?\n/).map(l => l.trim()).filter(Boolean).forEach(l => {
    const m = l.match(LK_URL_RE);
    if (!m){ pend.push(l); return; }
    const rest = l.replace(m[0], '').replace(/^[\s:·\-–—]+|[\s:·\-–—]+$/g, '');
    if (rest) pend.push(rest);
    const url = m[0].replace(/[),.]+$/, '');
    out.push({url, title:(pend.join(' · ') || url).replace(/\s+/g, ' ').slice(0, 120)});
    pend = [];
  });
  return out;
}
async function lkAddText(ti, ui, subj, unit){
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return false; }
  const v = ui.value.trim(), title = ti.value.trim();
  if (!v){ toast('주소나 글을 적어 주세요. 사진·파일은 옆 버튼으로 올려요.'); ui.focus(); return false; }
  const many = (v.match(new RegExp(LK_URL_RE.source, 'gi')) || []).length >= 2 ? lkSplitMany((title ? title + '\n' : '') + v) : null;
  if (many){
    const t0 = Date.now();
    try { for (let i = 0; i < many.length; i++){ const it = many[i]; await S.db.collection('links').add({url:it.url, title:it.title, subj:subj === 'etc' && ui.id === 'l-url' && !$('#l-subj').value ? guessSubj(it.title) : subj, unit:unit || '', createdBy:S.uid, createdAt:t0 + i}); } }
    catch (er){ wErr(er, true); return false; }
    ti.value = ''; ui.value = ''; ui.rows = ui.id === 'l-url' ? 2 : 1;
    toast(`자료 ${many.length}개를 한꺼번에 넣었어요.`); return 'many';
  }
  const isUrl = !/\s/.test(v) && (/^https?:\/\//i.test(v) || /^[\w-]+(\.[\w-]+)+(\/\S*)?$/.test(v));
  const data = isUrl ? {url:/^https?:\/\//i.test(v) ? v : 'https://' + v} : {url:'', body:v.slice(0, 5000)};
  data.title = (title || (isUrl ? data.url : v.split('\n')[0].slice(0, 30))).slice(0, 120);
  try { await S.db.collection('links').add(Object.assign(data, {subj, unit:unit || '', createdBy:S.uid, createdAt:Date.now()})); }
  catch (er){ wErr(er, true); return false; }
  ti.value = ''; ui.value = ''; ui.rows = ui.id === 'l-url' ? 2 : 1; return true;
}
let LKADD = null;
function lkTargetOf(btn){
  const f = btn.closest('form');
  if (f && f.dataset.unadd != null){ const sem = UN.sem || curSem(); return {ti:f.querySelector('input'), subj:S.linkSubj, unit:f.dataset.unadd ? sem + '|' + f.dataset.unadd : ''}; }
  return {ti:$('#l-title'), subj:$('#l-subj').value || 'etc', unit:''};
}
document.addEventListener('click', e => {
  const pic = e.target.closest('[data-lkpic]'), fil = e.target.closest('[data-lkfile]');
  if (!pic && !fil) return;
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  LKADD = lkTargetOf(pic || fil);
  if (pic){ const p = $('#img-picker'); pickTarget = 'lkadd'; p.value = ''; p.click(); }
  else { $('#lk-file').value = ''; $('#lk-file').click(); }
});
async function lkAddImgs(files){
  const t = LKADD; if (!t) return;
  const refs = await uploadAll(files, 'shared'); if (!refs.length) return;
  try { await S.db.collection('links').add({title:(t.ti.value.trim() || `사진 ${refs.length}장`).slice(0, 120), url:'', imgs:refs, subj:t.subj, unit:t.unit, createdBy:S.uid, createdAt:Date.now()}); t.ti.value = ''; }
  catch (er){ wErr(er, true); refs.forEach(dropImage); }
}
$('#lk-file').addEventListener('change', async e => {
  const t = LKADD, fs = [...(e.target.files || [])]; if (!t || !fs.length) return;
  const ok = fs.filter(f => { if (f.size > FILE_MAX){ toast(`${f.name}은(는) 3MB가 넘어서 올릴 수 없어요. 큰 파일은 구글 드라이브에 두고 링크로 넣어 주세요.`); return false; } return true; });
  if (!ok.length) return;
  const out = [];
  try {
    for (const f of ok){
      toast(`${f.name} 올리는 중…`);
      out.push(await fileSave(f, 'g', lkFdoc));
    }
    await S.db.collection('links').add({title:(t.ti.value.trim() || out[0].name).slice(0, 120), url:'', files:out, subj:t.subj, unit:t.unit, createdBy:S.uid, createdAt:Date.now()});
    t.ti.value = ''; toast(`파일 ${out.length}개를 올렸어요.`);
  } catch (er){ wErr(er, true); out.forEach(lkDropFile); }
});
/* 자료를 누르면: 바로 열기 / 주소 복사 / 글 보기·복사 / 사진 보기 / 파일 받기 */
const LKP = {id:null};
function closeLkPop(){ $('#lk-pop').hidden = true; LKP.id = null; }
function openLkPop(id, el){
  const l = S.links.find(x => x.id === id); if (!l) return;
  const ok = /^https?:\/\//i.test(l.url || ''), p = $('#lk-pop');
  LKP.id = id;
  p.innerHTML = `<h4>${esc(l.title || l.url || '자료')}</h4><button type="button" class="x" data-lkx aria-label="닫기">×</button>
    ${ok ? `<input class="lk-url" readonly value="${esc(l.url)}" aria-label="주소"><div class="row"><a class="btn primary small" href="${esc(l.url)}" target="_blank" rel="noopener noreferrer" data-lkgo>바로 열기</a><button type="button" class="btn small" data-lkcopy="url">주소 복사</button></div>` : ''}
    ${l.body ? `<pre class="lk-body">${esc(l.body)}</pre><div class="row"><button type="button" class="btn small" data-lkcopy="body">글 복사</button></div>` : ''}
    ${(l.imgs || []).length ? `<div class="lk-imgs">${thumbsHtml(l.imgs, '')}</div><p class="hint" style="margin:0">사진을 누르면 크게 보여요.</p>` : ''}
    ${(l.files || []).length ? `<div class="oc-files">${l.files.map(f => `<button type="button" class="ofile" data-lkget="${esc(f.fid)}"><span class="ico">${esc((f.name.split('.').pop() || '').slice(0, 4).toUpperCase())}</span><span class="nm">${esc(f.name)}</span><span class="sz">${fmtSize(f.size || 0)}</span></button>`).join('')}</div>` : ''}`;
  p.hidden = false;
  const r = el.getBoundingClientRect(), w = p.offsetWidth, h = p.offsetHeight;
  const left = Math.max(16, Math.min(r.left, innerWidth - w - 16));
  const top = r.bottom + 6 + h < innerHeight - 8 ? r.bottom + 6 : Math.max(8, r.top - h - 6);
  p.style.left = left + 'px'; p.style.top = top + 'px';
  hydrateImgs();
  const f = p.querySelector('[data-lkgo], [data-lkcopy], [data-lkget]'); if (f) f.focus();
}
function lkQuietCopy(v){
  const done = () => toast('열었어요. 주소도 복사해 뒀어요.');
  const old = () => { try { const t = document.createElement('textarea'); t.value = v; t.style.cssText = 'position:fixed;opacity:0;top:0;left:0'; document.body.appendChild(t); t.select(); const ok = document.execCommand('copy'); t.remove(); if (ok) done(); } catch (e){} };
  try { navigator.clipboard.writeText(v).then(done, old); } catch (e){ old(); }
}
async function lkCopy(v, el){
  try { await navigator.clipboard.writeText(v); toast('복사했어요.'); }
  catch (e){ if (el && el.select){ el.focus(); el.select(); } else if (el){ const sel = getSelection(); sel.removeAllRanges(); const rg = document.createRange(); rg.selectNodeContents(el); sel.addRange(rg); } toast('골라 두었어요. Ctrl+C로 복사해 주세요.'); }
}
document.addEventListener('click', async e => {
  const c = e.target.closest('[data-lk]');
  if (c && c.closest('#links, #unit-bar, .page')){
    if (e.ctrlKey || e.metaKey || e.shiftKey || e.button) return;
    const l0 = S.links.find(x => x.id === c.dataset.lk);
    if (l0 && lkKind(l0) === 'link' && /^https?:\/\//i.test(l0.url || '') && c.tagName === 'A'){ /* 링크는 바로 열고 주소도 복사해 둬요 */
      e.stopPropagation(); closeLkPop(); lkQuietCopy(l0.url); return; }
    e.preventDefault(); e.stopPropagation();
    if (LKP.id === c.dataset.lk && !$('#lk-pop').hidden){ closeLkPop(); return; }
    openLkPop(c.dataset.lk, c); return;
  }
  const p = $('#lk-pop'); if (p.hidden) return;
  if (!e.target.closest('#lk-pop')){ if (!e.target.closest('#big, .overlay')) closeLkPop(); return; }
  const l = S.links.find(x => x.id === LKP.id); if (!l){ closeLkPop(); return; }
  if (e.target.closest('[data-lkx]')){ closeLkPop(); return; }
  if (e.target.closest('[data-lkgo]')){ setTimeout(closeLkPop, 50); return; }
  const cp = e.target.closest('[data-lkcopy]');
  if (cp){ cp.dataset.lkcopy === 'url' ? lkCopy(l.url, p.querySelector('.lk-url')) : lkCopy(l.body, p.querySelector('.lk-body')); return; }
  const g = e.target.closest('[data-lkget]');
  if (g){
    const f = (l.files || []).find(x => x.fid === g.dataset.lkget); if (!f) return;
    await fileOpen(f, lkFdoc, g);
  }
}, true);
document.addEventListener('keydown', e => { if (e.key === 'Escape' && !$('#lk-pop').hidden){ const id = LKP.id; closeLkPop(); const b = document.querySelector(`[data-lk="${CSS.escape(id || '')}"]`); if (b) b.focus(); } });
/* 주소·글 칸: 글이 길어지면 늘어나고, 주소 한 줄이면 엔터로 바로 넣어요 */
document.addEventListener('paste', e => {
  const t = e.target; if (!(t.matches && t.matches('#l-title, .un-add input'))) return;
  const txt = (e.clipboardData || window.clipboardData).getData('text') || '';
  if ((txt.match(new RegExp(LK_URL_RE.source, 'gi')) || []).length < 2) return;
  e.preventDefault(); const ta = t.id === 'l-title' ? $('#l-url') : t.closest('form').querySelector('textarea');
  ta.value = txt.trim(); ta.rows = 6; ta.focus(); toast(`주소 ${lkSplitMany(txt).length}개를 찾았어요. "넣기"를 누르면 한꺼번에 들어가요.`);
});
document.addEventListener('input', e => { const t = e.target; if (t.matches && t.matches('.un-add textarea, #l-url')) t.rows = Math.min(6, Math.max(t.id === 'l-url' ? 2 : 1, t.value.split('\n').length)); });
document.addEventListener('keydown', e => {
  const t = e.target; if (!(t.matches && t.matches('.un-add textarea, #l-url')) || e.key !== 'Enter' || e.isComposing) return;
  const v = t.value.trim();
  if (e.ctrlKey || e.metaKey || (!e.shiftKey && v && !/\s/.test(v) && /^(https?:\/\/|[\w-]+\.)/i.test(v))){ e.preventDefault(); t.form.requestSubmit(); }
});
/* 여러 날 일정(시작~끝)도 그 사이 날짜마다 보여요 */
const evOn = k => S.events.filter(e => e.date === k || (e.end && e.date < k && k <= e.end));
const evSpan = e => e.end && e.end > e.date ? `${mdShort(e.date)}~${mdShort(e.end)}` : '';
function renderDay(){
  const dp = document.querySelector('.daypanel'); if (dp) dp.classList.toggle('is-today', S.selDate === ymd(today()) && !S.dayOpen);
  const gf = $('#ga-for'); if (gf){ const sd = S.selDate && S.selDate !== ymd(today()) ? fromYmd(S.selDate) : null; gf.textContent = sd ? `→ ${sd.getMonth() + 1}월 ${sd.getDate()}일(${WD[sd.getDay()]})` : '→ 오늘'; }
  const k = S.selDate;
  const isNow = k === ymd(today()); $('#day-title').innerHTML = (isNow ? '<span class="now-badge">오늘</span>' : '') + esc(fmtLong(k)); if (dp) dp.classList.toggle('is-now', isNow);
  $('#day-hol').textContent = HOLIDAYS[k] || '';
  const evs = evOn(k).sort(byTime);
  const tks = S.tasks.filter(t => t.due === k);
  const rows = evs.map(e => {
    const armed = S.armed === 'event:' + e.id;
    const kd = evKind(e);
    return `<div class="li ${e.done ? 'done' : ''}"><span class="time">${evSpan(e) || e.time || '종일'}</span><div class="main"><div class="title">${S.canWrite ? `<button type="button" class="linkbtn" data-act="event-edit" data-id="${e.id}" title="눌러서 고치기"><span class="kdot k-${kd}"></span>${esc(e.title)}</button>` : `<span class="kdot k-${kd}"></span>${esc(e.title)}`}${kd === 'submit' ? ` <button type="button" class="btn small" data-act="event-done" data-id="${e.id}" ${S.canWrite ? '' : 'disabled'}>${e.done ? '제출함 ✓' : '제출 끝냄'}</button>` : ''}</div>
      <div class="meta"><span class="chip acc">${esc(clsLabel(e.who || '전체'))}</span>${S.canWrite ? `<select class="ksel" data-ev-kind="${e.id}" aria-label="일정 색 바꾸기">${EV_KINDS.map(([k, n]) => `<option value="${k}" ${kd === k ? 'selected' : ''}>${n}</option>`).join('')}</select>` : `<span class="chip">${kindName(kd)}</span>`}</div></div>
      <div class="acts ic-acts">${gcalOn() && gcalHas('ev:' + e.id) ? '<span class="ic-cal" title="내 구글 캘린더에 넣었어요">📅</span>' : ''}${S.canWrite ? `${IC_E(`data-act="event-edit" data-id="${e.id}"`, '고치기 (캘린더 보내기도 여기서)')}${IC_X(`data-act="event-del" data-id="${e.id}"`, armed)}` : calBtn('ev:' + e.id)}</div></div>`;
  }).concat(tks.map(taskRow));
  $('#day-items').innerHTML = rows.length ? rows.join('') : `<p class="empty">이 날 학년 일정이 없어요.${S.canWrite ? ' 아래 넣기 칸에 적으면 이 날에 들어가요.' : ''}</p>`;
  const d = S.daily;
  if (!S.dailyDirty){
    $('#d-plan').value = d ? (d.plan || '') : '';
    $('#d-notice').value = d ? (d.notice || '') : '';
    S.dailyImgs = d && Array.isArray(d.imgs) ? d.imgs.slice() : [];
  }
  renderDailyThumbs();
  $('#d-meta').innerHTML = d && d.updatedAt ? `마지막 저장 ${author(d.updatedBy)} · <span class="mono">${new Date(d.updatedAt).toLocaleTimeString('ko-KR', {hour:'2-digit', minute:'2-digit'})}</span>` : (S.dailyDirty ? '저장하지 않은 내용이 있어요' : '');
}
function gaAutoType(v, p){ return !p.time && TASKY_RE.test(v.replace(/\s+$/, '')) ? 'task' : 'event'; }
function gaTypeOf(v, p){ return S.gaOverride || gaAutoType(v, p); }
function renderGaPreview(){
  const v = $('#ga-input').value.trim();
  if (!v){ $('#ga-preview').innerHTML = ''; S.gaOverride = null; return; }
  const p = parseLine(v), ty = gaTypeOf(v, p);
  S.gaType = ty;
  const chips = [`<button type="button" class="chip ga-type ${ty}" data-gatype title="눌러서 ${ty === 'task' ? '일정' : '할 일'}로 바꾸기"><b>${ty === 'task' ? '할 일' : '일정'}</b>로 들어가요${S.gaOverride ? '' : ' (자동)'} ⇄</button>`];
  if (ty === 'event'){
    chips.push(`<span class="chip acc">날짜 <b>${fmtMD(p.date || S.selDate)}${p.end ? ' ~ ' + fmtMD(p.end) : ''}</b>${p.date ? '' : ' (고른 날)'}</span>`);
    chips.push(`<span class="chip">시각 <b>${p.time || '종일'}</b></span>`);
    const kk = S.gaKind && S.gaKind !== 'auto' ? S.gaKind : guessKind(p.text);
    chips.push(`<span class="chip kchip k-${kk}"><i></i>${kindName(kk)}${S.gaKind && S.gaKind !== 'auto' ? '' : ' (자동)'}</span>`);
  } else {
    const selD = S.selDate && S.selDate !== ymd(today()) ? S.selDate : null;
    chips.push(`<span class="chip acc">마감 <b>${p.end ? fmtMD(p.end) : p.date ? fmtMD(p.date) : selD ? fmtMD(selD) + ' (고른 날)' : '없음'}</b></span>`);
    if (p.repeat) chips.push('<span class="chip">매년</span>');
    if (p.every) chips.push(`<span class="chip">↻ ${EVERY_NAME[p.every]}${p.eom ? ' 말일' : ''}</span>`);
    const kk = S.gaKind && S.gaKind !== 'auto' ? S.gaKind : guessKind(p.text);
    chips.push(`<span class="chip kchip k-${kk}"><i></i>${kindName(kk)}${S.gaKind && S.gaKind !== 'auto' ? '' : ' (자동)'}</span>`);
  }
  chips.push(`<span class="chip">대상 <b>${esc(p.who ? clsLabel(p.who) : '학년 전체')}</b></span>`);
  chips.push(`<span class="chip">내용 <b>${esc(p.text || '—')}</b></span>`);
  $('#ga-preview').innerHTML = chips.join('');
}
function renderGradeToday(){
  const d = today(), k = ymd(d);
  $('#th-m').textContent = `${d.getFullYear()}년 ${d.getMonth()+1}월`;
  $('#th-day').textContent = d.getDate();
  $('#th-wd').textContent = WD[d.getDay()] + '요일' + (HOLIDAYS[k] ? ' · ' + HOLIDAYS[k] : '');
  const evs = evOn(k).sort(byTime);
  const dueToday = S.tasks.filter(t => !t.done && t.due === k);
  const late = S.tasks.filter(t => !t.done && t.due && t.due < k);
  let h = evs.map(e => `<div class="th-ev"><span class="th-time">${evSpan(e) || e.time || '종일'}</span><span class="th-title">${S.canWrite ? `<button type="button" class="linkbtn" data-act="event-edit" data-id="${e.id}" title="눌러서 고치기" style="font-weight:inherit;color:inherit">${esc(e.title)}</button>` : esc(e.title)}</span>${e.who && e.who !== '전체' ? `<span class="chip acc">${esc(clsLabel(e.who))}</span>` : ''}</div>`).join('');
  /* 오늘 마감인 학년 할 일은 오른쪽 '이번 주까지 끝낼 일'에 보여요 */
  if (!h){
    const next = S.events.filter(e => e.date > k).sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : byTime(a, b))[0];
    h = `<p class="th-empty">오늘은 학년 일정이 없어요.</p>` + (next ? `<p class="hint" style="margin:0">다음 일정 · <span class="mono">${fmtMD(next.date)}</span> ${next.time ? next.time + ' ' : ''}${esc(next.title)}</p>` : '');
  }
  $('#th-list').innerHTML = h;
  renderWeekTasks();
  const dt = S.dailyToday;
  $('#th-alrim').innerHTML = dt && dt.notice ? esc(dt.notice) : (dt && dt.imgs && dt.imgs.length ? '' : '<span class="hint">아직 오늘 알림장이 없어요.</span>');
  $('#th-thumbs').innerHTML = thumbsHtml(dt && dt.imgs);
  renderMeal();
}
function weekEnd(){ const d = today(); return ymd(addDays(d, (7 - d.getDay()) % 7)); }
function weekFri(){ const d = today(); const n = (5 - d.getDay() + 7) % 7; return ymd(addDays(d, d.getDay() === 6 ? 6 : n)); }
const isMineWho = w => !w || w === '전체' || (S.profile.myClass && w === S.profile.myClass);
function dueHtml(mineOnly, lim){
  const k = ymd(today()), we0 = weekEnd(), we = ymd(addDays(fromYmd(we0), 7));
  const okWho = x => !mineOnly || isMineWho(x.who);
  const subs = S.events.filter(e => evKind(e) === 'submit' && e.date && e.date <= we && !e.done && e.date >= ymd(addDays(today(), -60)) && okWho(e)).map(e => ({id:e.id, title:e.title, due:e.date, time:e.time, who:e.who, ev:true}));
  const open = S.tasks.filter(t => !t.done && !t.hold && t.due && t.due <= we && okWho(t)).concat(subs).sort((a, b) => a.due < b.due ? -1 : a.due > b.due ? 1 : (a.prio === '높음' ? -1 : 1));
  const wkStart = ymd(addDays(fromYmd(we0), -6));
  const doneWk = S.tasks.filter(t => t.done && t.doneAt && ymd(new Date(t.doneAt)) >= wkStart && okWho(t)).concat(S.events.filter(e => e.done && e.doneAt && ymd(new Date(e.doneAt)) >= wkStart && okWho(e)));
  const holdN = S.tasks.filter(t => !t.done && t.hold && okWho(t)).length;
  const laterN = S.tasks.filter(t => !t.done && !t.hold && t.due && t.due > we && okWho(t)).length + S.events.filter(e => evKind(e) === 'submit' && !e.done && e.date > we && okWho(e)).length;
  const dis = S.canWrite ? '' : 'disabled';
  const row = t => {
    const n = dayDiff(t.due), late = n < 0;
    const lab = late ? `<span class="chip red">${-n}일 밀림</span>` : n === 0 ? '<span class="chip red">오늘</span>' : `<span class="chip">${WD[fromYmd(t.due).getDay()]} · D-${n}</span>`;
    if (t.ev) return `<div class="wk-t sub ${late ? 'late' : ''}"><button type="button" class="chk" data-act="event-done" data-id="${t.id}" aria-label="제출 끝냄" ${dis}></button>
      <div class="m"><span class="t"><span class="kdot k-submit"></span>${esc(t.title)}</span><span class="meta"><span class="chip ksub">제출 ${fmtMD(t.due)}${t.time ? ' ' + t.time : ''}</span>${late ? lab : n === 0 ? lab : ''}${t.who && t.who !== '전체' ? `<span class="chip acc">${esc(clsLabel(t.who))}</span>` : ''}</span></div></div>`;
    const tk = tkKind(t);
    return `<div class="wk-t ${late ? 'late' : ''} ${tk === 'submit' ? 'sub' : ''}"><button type="button" class="chk" data-act="task-toggle" data-id="${t.id}" aria-label="끝냄" ${dis}></button>
      <div class="m"><span class="t"><span class="kdot k-${tk}"></span>${t.prio === '높음' ? '★ ' : ''}${esc(t.title)}${t.every ? ` <small title="${EVERY_NAME[t.every]} 반복">↻</small>` : ''}</span><span class="meta">${tk === 'submit' ? `<span class="chip ksub">제출 ${fmtMD(t.due)}</span>${late || n === 0 ? lab : ''}` : lab}${t.who && t.who !== '전체' ? `<span class="chip acc">${esc(clsLabel(t.who))}</span>` : ''}</span></div>
      ${S.canWrite ? `<button type="button" class="btn small" data-act="task-defer" data-id="${t.id}" title="다음 주 같은 요일로 미루기">미루기</button><button type="button" class="btn small" data-act="task-hold" data-id="${t.id}" title="지금은 못 하는 일로 빼 두기">보류</button>` : ''}</div>`;
  };
  const grp = [['밀린 일', open.filter(t => t.due < k)], ['이번 주', open.filter(t => t.due >= k && t.due <= we0)], ['다음 주', open.filter(t => t.due > we0)]].filter(g => g[1].length);
  if (lim){
    const flat = []; grp.forEach(([n, l]) => l.forEach(t => flat.push([n, t])));
    const show = flat.slice(0, lim), more = flat.length - show.length;
    const html = show.length ? show.map(([n, t]) => `<div class="wk-cell"><span class="wk-gl ${n === '밀린 일' ? 'late' : ''}">${n}</span>${row(t)}</div>`).join('') + (more || holdN ? `<a class="wk-more" href="#tasks">${more ? `+${more}개 더` : ''}${more && holdN ? '<br>' : ''}${holdN ? `<small>보류 ${holdN}</small>` : ''}</a>` : '')
      : `<p class="th-empty" style="font-size:13.5px;margin:0">다음 주까지 끝낼 학년 일이 없어요.${laterN ? ` <a class="hint" href="#tasks">그 뒤 ${laterN}개 →</a>` : ''}</p>`;
    return {html, n:open.length, cols:show.length + (more || holdN ? 1 : 0)};
  }
  const html = (open.length ? grp.map(([n, l]) => `<h4 class="wk-g">${n} <span>${l.length}</span></h4>` + l.map(row).join('')).join('') : '<p class="th-empty" style="font-size:14px">다음 주까지 끝낼 학년 일이 없어요.</p>')
    + (laterN ? `<a class="hint wk-later" href="#tasks">그 뒤에 할 일 ${laterN}개 더 보기 →</a>` : '')
    + (holdN ? `<a class="hint wk-later" href="#tasks" data-hold-link="1">보류한 일 ${holdN}개 →</a>` : '')
    + (doneWk.length ? `<p class="hint wk-done">이번 주 끝낸 일 ${doneWk.length}개 · ${doneWk.slice(0, 4).map(t => esc(t.title)).join(', ')}${doneWk.length > 4 ? ' …' : ''}</p>` : '');
  return {html, n:open.length};
}
const WIDE_MQ = window.matchMedia ? matchMedia('(min-width:1500px)') : {matches:false};
function renderWeekTasks(){
  const wide = WIDE_MQ.matches, r = dueHtml(false, wide ? 3 : 0);
  $('#th-wk-n').textContent = r.n ? `${r.n}개 남음` : '';
  $('#th-wk').innerHTML = r.html; $('#th-wk').classList.toggle('row1', wide); $('#th-wk').style.setProperty('--n', r.cols || 1);
  if (S.space === 'me' || (S.space === 'grade' && S.page === 'main')) renderMeGrade();
}
/* 큰 모니터 학년 첫 화면: 학년 참고사항을 입력 칸 아래로 옮겨요 */
function placeGmemo(){
  if (gColsWant()){ gCols(); return; }
  const card = document.querySelector('.gmemo-card'), add = document.querySelector('#v-grade .addcard'); if (!card || !add) return;
  if (!placeGmemo.home) placeGmemo.home = {parent:card.parentElement, next:card.nextElementSibling};
  const wide = WIDE_MQ.matches && document.body.dataset.page === 'main';
  if (wide && card.previousElementSibling !== add) add.after(card);
  else if (!wide && card.parentElement !== placeGmemo.home.parent) placeGmemo.home.parent.insertBefore(card, placeGmemo.home.next);
}
try { WIDE_MQ.addEventListener('change', () => { renderWeekTasks(); placeGmemo(); }); } catch (e){}
function renderMeGrade(){
  const el = $('#me-grade'); if (!el) return;
  const my = S.profile.myClass;
  const r = dueHtml(true);
  $('#mg-due-n').textContent = r.n ? `${r.n}개` : '';
  $('#mg-due').innerHTML = r.html;
  const k = ymd(today()), until = ymd(addDays(today(), 7));
  const evs = S.events.filter(e => e.date >= k && e.date <= until && isMineWho(e.who) && evKind(e) !== 'submit').sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : byTime(a, b));
  $('#mg-ev').innerHTML = evs.length ? evs.map(e => `<li class="${e.done ? 'done' : ''}"><span class="d mono">${mdShort(e.date)}(${WD[fromYmd(e.date).getDay()]})</span><span class="t"><span class="kdot k-${evKind(e)}"></span>${esc(e.title)}${e.time ? ` <small class="mono">${e.time}</small>` : ''}${e.who && e.who !== '전체' ? ` <span class="chip acc">${esc(clsLabel(e.who))}</span>` : ''}</span></li>`).join('') : '<li class="hint">앞으로 7일 동안 학년 일정이 없어요.</li>';
  $('#mg-who').textContent = my ? `학년 전체 + ${my}` : '학년 전체 (명부 탭에서 맡은 반을 고르면 우리 반 일도 모여요)';
}
/* '우리 학년'(다가오는 일정 · 끝낼 일) 칸을 학년 공간 첫 화면에도 옮겨 보여요 */
let mgSlot = null;
/* 넓은 화면 학년 공간: 왼쪽·오른쪽 칸을 따로 쌓아서 한쪽이 길어져도 다른 쪽이 안 밀려요 */
const GCOL = {slots:new Map()};
function gColsWant(){ return S.space === 'grade' && S.page === 'main' && window.matchMedia('(min-width:1400px)').matches; }
function gColsRestore(){
  GCOL.slots.forEach((slot, el) => { if (slot.parentNode){ slot.parentNode.insertBefore(el, slot.nextSibling); slot.remove(); } });
  GCOL.slots.clear();
  ['g-lcol', 'g-rcol'].forEach(id => { const w = document.getElementById(id); if (w) w.remove(); });
}
function gCols(){
  const vg = $('#v-grade'); if (!vg) return;
  if (!gColsWant()){ if (document.getElementById('g-lcol')) gColsRestore(); return; }
  const mk = id => { let w = document.getElementById(id); if (!w){ w = document.createElement('div'); w.id = id; w.className = 'g-side'; vg.appendChild(w); } return w; };
  const put = (w, el) => { if (!el || el.parentNode === w) return; if (!GCOL.slots.has(el)){ const c = document.createComment('gcol'); el.parentNode.insertBefore(c, el); GCOL.slots.set(el, c); } else { const c = GCOL.slots.get(el); if (!c.parentNode || c.parentNode === w){ el.parentNode.insertBefore(c, el); } } w.appendChild(el); };
  const L = mk('g-lcol'), R = mk('g-rcol');
  [vg.querySelector('.pg-daily'), vg.querySelector('.addcard'), vg.querySelector('#me-grade')].forEach(el => put(L, el));
  [vg.querySelector('.gmemo-card'), vg.querySelector('.pg-notices')].forEach(el => put(R, el));
}
window.addEventListener('resize', () => { clearTimeout(gCols.t); gCols.t = setTimeout(() => { if (!gColsWant()) gColsRestore(); gCols(); }, 150); });
function mgHost(){
  if (!gColsWant() && document.getElementById('g-lcol')) gColsRestore();
  const el = $('#me-grade'); if (!el) return;
  if (!mgSlot){ mgSlot = document.createComment('me-grade'); el.parentNode.insertBefore(mgSlot, el); }
  const want = S.space === 'grade' && S.page === 'main';
  if (want && !$('#v-grade').contains(el)){ $('#v-grade').appendChild(el); renderMeGrade(); }
  else if (!want && $('#v-grade').contains(el)) mgSlot.parentNode.insertBefore(el, mgSlot.nextSibling);
  gCols();
}
function renderGrade(){ mgHost(); renderKindPick(); renderGMemo(); renderHeader(); renderTabList(); renderPageHead(); renderGradeToday(); renderCal(); renderDay(); renderTasks(); renderNotices(); renderLinks(); resolveNames(); }

/* ---------- me render ---------- */
function attLabel(a){ return a ? `${a.reason}${a.kind}` : ''; }
const mdShort = k => { const d = fromYmd(k); return `${d.getMonth()+1}/${d.getDate()}`; };
const covers = (e, k) => e.date === k || !!(e.end && e.date && e.date <= k && k <= e.end);
function prioTag(p){ return p === '높음' ? '<span class="prio-high">높음</span>' : p === '낮음' ? '<span class="prio-low">낮음</span>' : ''; }
function entryRow(e, showDate){
  const stu = (e.students || []).map(stuName).join(', ');
  const isTodo = e.cat === '할일';
  const left = isTodo ? `<button type="button" class="chk ${e.done ? 'on' : ''}" data-act="entry-toggle" data-id="${e.id}" aria-label="끝냄 표시"></button>`
    : `<span class="time">${showDate ? (e.date ? mdShort(e.date) + (e.end ? '~' + mdShort(e.end) : '') : '') : (e.end ? '~' + mdShort(e.end) : (e.time || ''))}</span>`;
  return `<div class="li entry ${isTodo && e.done ? 'done' : ''}">${left}
    <div class="main">
      <div class="meta" style="margin-top:0"><span class="pill" ${catStyle(e.cat)}>${e.cat}</span>${e.area ? `<span class="chip">${esc(e.area)}</span>` : ''}${e.hold ? '<span class="chip warn">보류</span>' : ''}${(e.cat === '상담' || e.cat === '학부모') && cnsWay(e.text) ? `<span class="chip way">${cnsWay(e.text)}</span>` : ''}${prioTag(e.prio)}${e.att ? `<span class="pill" ${catStyle('출결')}>${attLabel(e.att)}</span>` : ''}${(e.students || []).map(n => `<button type="button" class="stu-link" data-open-stu="${n}" title="학생 카드 열기">${esc(stuName(n))}</button>`).join('')}${(showDate || isTodo) && e.time ? `<span class="mono">${e.time}</span>` : ''}${isTodo && showDate && !e.date ? '<span>언젠가</span>' : ''}</div>
      <div class="title" style="font-weight:500">${linkify(esc(e.text)) || (e.imgs && e.imgs.length ? '' : '<span class="hint">(내용 없음)</span>')}</div>
      ${e.imgs && e.imgs.length ? `<div class="thumbs">${thumbsHtml(e.imgs)}</div>` : ''}
    </div>
    <div class="acts">${e.date && !(isTodo && e.done) ? calBtn('j:' + e.id) : ''}${IC_E(`data-act="entry-edit" data-id="${e.id}"`)}</div></div>`;
}
function myTodos(){
  const my = S.profile.myClass;
  const out = [];
  if (S.tdSrc !== 'grade') S.journal.filter(e => e.cat === '할일' && !e.done && !e.hold).forEach(e => out.push({src:'me', id:e.id, title:e.text, due:e.date || null, prio:e.prio || '보통', time:e.time, tag:e.area || '나', area:e.area || '', every:e.every}));
  if (S.tdSrc !== 'me') S.tasks.filter(t => !t.done && !t.hold && (t.who === '전체' || !t.who || (my && t.who === my))).forEach(t => out.push({src:'grade', id:t.id, title:t.title, due:t.due || null, prio:t.prio || '보통', tag:'학년 · ' + (t.who || '전체'), every:t.every}));
  return out;
}
function renderToday(){
  const k = ymd(today());
  const evs = evOn(k).sort(byTime);
  const sf = subjFor(k), sev = schoolEvents(k);
  $('#s-ev-n').textContent = evs.length + sev.length;
  const ttLine = sf.off ? `<li class="late"><span class="d">수업</span><span class="t">${esc(sf.off)}</span></li>`
    : (sf.s || []).some(Boolean) ? `<li><span class="d">시간표</span><span class="t mono">${esc((sf.s || []).filter(Boolean).join(' · '))}</span></li>` : '';
  const pls = planOn(k), gev = gEventsOn(k);
  $('#s-ev-n').textContent = evs.length + sev.length + pls.length + gev.length;
  const mls = S.profile.myClass ? lsOn(k, clsCanon(S.profile.myClass)) : [];
  $('#s-ev').innerHTML = ttLine + mls.map(l => `<li><span class="d">${lsPerLabel(l.pers)}</span><span class="t">${esc(l.prog)}${l.place ? ' · ' + esc(l.place) : ''}</span></li>`).join('') + '<li class="meal-today gas-only" hidden></li>' + pls.map(it => `<li><span class="d">평가</span><span class="t">${esc(it.name)}</span></li>`).join('') + gev.map(g => `<li><span class="d">${g.time || '구글'}</span><span class="t">${esc(g.title)} <span class="chip">구글</span></span></li>`).join('') + sev.map(t => `<li><span class="d">학교</span><span class="t">${esc(t)}</span></li>`).join('') +
    (evs.length ? evs.map(e => `<li><span class="d">${e.time || '종일'}</span><span class="t">${esc(e.title)}</span></li>`).join('') : (ttLine || sev.length ? '' : '<li class="hint">오늘은 일정이 없어요.</li>'));
  const src = S.tdSrc; S.tdSrc = 'all';
  const todo = myTodos().filter(t => t.src === 'me' && t.due && t.due <= ymd(addDays(today(), 2))).sort((a, b) => a.due < b.due ? -1 : a.due > b.due ? 1 : (a.prio === '높음' ? -1 : 1));
  const total = myTodos().filter(t => t.src === 'me').length; S.tdSrc = src;
  $('#s-tk-n').textContent = total;
  $('#s-tk').innerHTML = todo.length ? todo.slice(0, 5).map(t => {
    const n = dayDiff(t.due);
    return `<li class="${n < 0 ? 'late' : ''}"><span class="d">${n < 0 ? `${-n}일 지남` : n === 0 ? '오늘' : 'D-' + n}</span><span class="t">${t.prio === '높음' ? '★ ' : ''}${esc(t.title)}</span><span class="d">${t.src === 'me' ? '나' : '학년'}</span></li>`;
  }).join('') + (todo.length > 5 ? `<li class="hint">외 ${todo.length - 5}개</li>` : '') : `<li class="hint">${total ? '모레까지 마감인 일은 없어요. 전체 ' + total + '개는 "할 일 모아 보기"에서.' : '남은 할 일이 없어요.'}</li>`;
  const lateN = S.journal.filter(e => e.cat === '할일' && !e.done && e.date && e.date < k).length;
  if (lateN) $('#s-tk').insertAdjacentHTML('beforeend', `<li class="late"><span class="t">밀린 내 할 일 ${lateN}개</span><button type="button" class="btn small" data-act="late-today">모두 오늘로</button></li>`);
  renderMeal(); renderRoutine(); renderMeGrade();
  const js = S.journal.filter(e => covers(e, k) && e.cat !== '할일').sort(byTime);
  $('#s-j-n').textContent = js.length;
  const att = js.filter(e => e.att);
  $('#s-j').innerHTML = js.length ? (att.length ? att.map(e => `<li><span class="d">${attLabel(e.att)}</span><span class="t">${esc((e.students || []).map(stuName).join(', ') || e.text)}</span></li>`).join('') : '') +
    `<li class="hint">${att.length ? '그 밖의 기록 ' + (js.length - att.length) + '개' : '출결 특이사항 없음 · 기록 ' + js.length + '개'}</li>` : '<li class="hint">아직 오늘 기록이 없어요.</li>';
}
function renderNotes(force){
  if (!force && document.activeElement && document.activeElement.closest('#notes')) return;
  if (force) $$('#notes textarea[data-note]').forEach(t => { const n = (S.notes.items || []).find(x => x.id === t.dataset.note); if (n && n.text !== t.value){ n.text = t.value; saveNotes(); } });
  const items = S.notes.items || [];
  $('#notes').innerHTML = items.length ? items.map(n => `<div class="note-card" style="--nc:var(--n${(n.color || 0) % 4})">
    <textarea id="nt-${esc(n.id)}" data-note="${esc(n.id)}" rows="4" aria-label="메모 내용" placeholder="여기에 적어요 (사진은 Ctrl+V)">${esc(n.text)}</textarea>
    ${(u => u.length ? `<div class="nlinks">${u.map(x => `<a class="autolink" href="${esc(/^www\./i.test(x) ? 'https://' + x : x)}" target="_blank" rel="noopener noreferrer">${esc(x.replace(/^https?:\/\//, '').slice(0, 40))}${x.replace(/^https?:\/\//, '').length > 40 ? '…' : ''}</a>`).join('')}</div>` : '')((String(n.text || '').match(/(?:https?:\/\/|www\.)[^\s<]+[^\s<.,;:!?)\]'"]/gi) || []).slice(0, 5))}
    <div class="thumbs">${thumbsHtml(n.imgs, 'note|' + n.id)}</div>
    <div class="acts"><span class="mono">${n.createdAt ? fmtMD(ymd(new Date(n.createdAt))) : ''}</span><span><button type="button" data-pick="note:${esc(n.id)}">사진</button> <button type="button" data-act="note-del" data-id="${esc(n.id)}">다 했어요</button></span></div></div>`).join('')
    : '<p class="empty" style="grid-column:1/-1">"김선생님께 과학실 열쇠 돌려드리기"처럼 잠깐 붙여 둘 메모를 남겨 보세요.</p>';
  renderNotesDone();
}
function renderNotesDone(){
  const done = S.notes.done || [], btn = $('#note-done-btn'), box = $('#notes-done');
  if (!done.length) S.notesDoneOpen = false;
  btn.hidden = !done.length; btn.textContent = `해결한 메모 ${done.length}`;
  const open = !!S.notesDoneOpen && done.length > 0;
  btn.setAttribute('aria-expanded', open); box.hidden = !open;
  if (!open) return;
  box.innerHTML = `<h3>해결한 메모 <span class="hint">"다 했어요"를 누른 메모가 여기 모여요</span></h3>` + done.map(n => {
    const armed = S.armed === 'notedone:' + n.id;
    return `<div class="li nd"><div class="main"><div class="body">${esc(n.text || '(사진 메모)')}</div>${n.imgs && n.imgs.length ? `<div class="thumbs">${thumbsHtml(n.imgs)}</div>` : ''}
      <div class="meta mono">${n.createdAt ? fmtMD(ymd(new Date(n.createdAt))) + ' 적음' : ''}${n.doneAt ? ' · ' + fmtMD(ymd(new Date(n.doneAt))) + ' 해결' : ''}</div></div>
      <div class="acts"><button type="button" class="btn small" data-act="note-back" data-id="${esc(n.id)}">다시 붙이기</button>${IC_X(`data-act="note-purge" data-id="${esc(n.id)}"`, armed, '아주 지우기')}</div></div>`;
  }).join('');
}
function renderCats(){
  $('#j-cats').innerHTML = CATS.map(c => `<button type="button" data-cat="${c}" ${catStyle(c)} aria-pressed="${S.jForced === c}">${c}</button>`).join('') +
    `<span class="hint" style="align-self:center">분류를 고르지 않으면 내용을 보고 정해요. 중요한 일은 !높음</span>`;
}
function renderJPreview(){
  const v = $('#j-input').value.trim();
  if (!v){ $('#j-preview').innerHTML = ''; return; }
  const p = parseLine(v, {students:true});
  const cat = inferCat(p.text, p.tags, S.jForced, p.students.length > 0);
  const att = cat === '출결' ? inferAtt(p.text, p.students.length > 0) : null;
  const chips = [`<span class="chip">날짜 <b>${p.date ? fmtMD(p.date) : cat === '할일' ? '언젠가' : fmtMD(S.jDate)}</b></span>`];
  if (p.time) chips.push(`<span class="chip">시각 <b>${p.time}</b></span>`);
  chips.push(`<span class="pill" ${catStyle(cat)}>${cat}</span>`);
  if (p.prio) chips.push(`<span class="chip ${p.prio === '높음' ? 'red' : ''}">중요도 <b>${p.prio}</b></span>`);
  if (att) chips.push(`<span class="pill" ${catStyle('출결')}>${attLabel(att)}</span>`);
  if (p.students.length) chips.push(`<span class="chip">학생 <b>${esc(p.students.map(stuName).join(', '))}</b></span>`);
  chips.push(`<span class="chip">내용 <b>${esc(p.text || '—')}</b></span>`);
  $('#j-preview').innerHTML = chips.join('');
}
const DAYPATH = k => `data/users/${S.uid}/d-${k}`;
function renderDayBoard(){
  const k = S.jDate, d = S.day || {};
  $('#j-date-label').textContent = fmtLong(k);
  $('#j-date').value = k;
  const sf = subjFor(k);
  const tt = sf.s || [];
  $('#plan-off').hidden = !sf.off; $('#plan-off').textContent = sf.off ? `${sf.off} · 수업이 없는 날이에요` : '';
  $('#plan-src').textContent = sf.src === 'file' ? `${sf.week && sf.week.no ? sf.week.no + '주 ' : ''}시간표 파일에서 가져온 과목이에요. 이 날만 바꿔도 돼요.` : sf.src === 'basic' ? '기본 시간표에서 가져온 과목이에요.' : '시간표 탭에서 시간표 파일을 올리면 과목이 채워져요.';
  const sev = schoolEvents(k);
  $('#school-ev').innerHTML = sev.map(t => `<span class="chip school">학교 행사 · ${esc(t)}</span>`).join('') + planOn(k).map(it => `<span class="chip">평가 · ${esc(it.name)}</span>`).join('') + gEventsOn(k).map(g => `<span class="chip">구글 · ${g.time ? g.time + ' ' : ''}${esc(g.title)}</span>`).join('');
  if (WK.mode === 'week') renderWeek();
  const act = document.activeElement;
  if (!(act && act.closest('#plan'))){
    const plan = d.plan || [];
    let h = '<thead><tr><th>교시</th><th>과목</th><th>주제</th><th>준비물 · 메모 <span class="th-note" title="여기 적은 것이 교실 도구 아침 안내 시간표 옆에 그대로 떠요">☀ 아침 안내에 함께 보여요</span></th></tr></thead><tbody>';
    for (let i = 0; i < 6; i++){
      const p = plan[i] || {};
      const subj = p.s !== undefined && p.s !== null ? p.s : expand(tt[i]);
      if (i === lunchAt()) h += '<tr class="lunch"><td colspan="4">점심</td></tr>';
      h += `<tr><td>${i + 1}</td><td><input id="pl-s-${i}" data-pl="s" data-i="${i}" value="${esc(subj)}" placeholder="${esc(expand(tt[i]) || '과목')}" aria-label="${i + 1}교시 과목"></td><td><input id="pl-t-${i}" data-pl="t" data-i="${i}" value="${esc(p.t || '')}" aria-label="${i + 1}교시 주제"></td><td><input id="pl-p-${i}" data-pl="p" data-i="${i}" value="${esc(p.p || '')}" aria-label="${i + 1}교시 준비물·메모"></td></tr>`;
    }
    $('#plan').innerHTML = h + '</tbody>';
  }
  if (act !== $('#day-memo')) $('#day-memo').value = d.memo || '';
  if (act !== $('#chk-name')){ const di = dayChkItem(k); $('#chk-name').value = di ? (di.named ? di.name : '') : (d.checkName || ''); }
  const list = S.journal.filter(e => covers(e, k) && !(e.cat === '할일' && e.date !== k)).sort((a, b) => (a.cat === '할일') - (b.cat === '할일') || byTime(a, b));
  const att = list.filter(e => e.att);
  $('#j-att').innerHTML = att.length ? att.map(e => `<span class="chip red">${esc((e.students || []).map(stuName).join(', ') || '학생')} · ${attLabel(e.att)}</span>`).join('') : '';
  $('#j-list').innerHTML = list.length ? list.map(e => entryRow(e, false)).join('') :
    `<p class="empty">${k === ymd(today()) ? '오늘 기록이 아직 없어요. 위 칸에 "3번 지각 병원 다녀옴"처럼 한 줄로 적어 보세요.' : '이 날 기록이 없어요.'}</p>`;
  const roster = S.profile.roster || [];
  if (!roster.length){ $('#stu-table').innerHTML = '<p class="empty">"명부" 탭에서 명단을 넣으면 학생 표가 생겨요.</p>'; return; }
  const attBy = {};
  att.forEach(e => (e.students || []).forEach(n => { attBy[n] = (attBy[n] ? attBy[n] + ', ' : '') + attLabel(e.att); }));
  const dItem = dayChkItem(k), checks = dItem ? (S.sheet.values[dItem.id] || {}) : (d.checks || {});
  const attIx = attIndex();
  const cn = (dItem && dItem.named && dItem.name) || d.checkName || '과제';
  const done = roster.filter(r => checks[r.no]).length;
  $('#stu-table').innerHTML = `<div class="tablewrap"><table class="sheet"><thead><tr><th>번호</th><th>이름</th><th>출결</th><th>${esc(cn)}<span class="stat">${done}/${roster.length}</span></th></tr></thead><tbody>${roster.map(r => `<tr>
    <td class="mono">${r.no}</td><td class="name">${esc(r.name || '')}</td>
    <td>${attSelHtml(r.no, k, attIx)}</td>
    <td><button type="button" class="tick" data-act="day-check" data-no="${r.no}" aria-label="${r.no}번 ${esc(cn)}">${checks[r.no] ? '✓' : ''}</button></td></tr>`).join('')}</tbody></table></div>`;
}
function saveDay(){ const k = S.jDate; const data = Object.assign({}, S.day, {date:k}); queueSet(DAYPATH(k), () => data, false); }
function renderTodo(){
  const k = ymd(today()), wk = ymd(addDays(today(), 7));
  $$('#td-src button').forEach(b => b.setAttribute('aria-pressed', b.dataset.src === S.tdSrc));
  $('#td-high').checked = S.tdHigh;
  let items = myTodos();
  const areasUsed = TD_AREAS.filter(a => S.journal.some(e => e.cat === '할일' && !e.done && e.area === a));
  $('#td-area').hidden = !areasUsed.length;
  $('#td-area').innerHTML = [['all', '모든 분류']].concat(areasUsed.map(a => [a, a])).map(([k, n]) => `<button type="button" data-area="${k}" aria-pressed="${(S.tdArea || 'all') === k}">${n}</button>`).join('');
  if (S.tdArea && S.tdArea !== 'all') items = items.filter(i => i.src === 'me' && i.area === S.tdArea);
  if (S.tdHigh) items = items.filter(i => i.prio === '높음');
  const pr = p => p === '높음' ? 0 : p === '낮음' ? 2 : 1;
  items.sort((a, b) => (a.due || '9999') < (b.due || '9999') ? -1 : (a.due || '9999') > (b.due || '9999') ? 1 : pr(a.prio) - pr(b.prio));
  const groups = [
    ['late', '지났어요', items.filter(i => i.due && i.due < k)],
    ['today', '오늘', items.filter(i => i.due === k)],
    ['week', '7일 안에', items.filter(i => i.due && i.due > k && i.due <= wk)],
    ['later', '그 뒤', items.filter(i => i.due && i.due > wk)],
    ['none', '언젠가 (날짜 없음)', items.filter(i => !i.due)],
    ['hold', '보류', S.tdSrc === 'grade' ? [] : S.journal.filter(e => e.cat === '할일' && !e.done && e.hold && (!S.tdArea || S.tdArea === 'all' || e.area === S.tdArea)).map(e => ({src:'me', id:e.id, title:e.text, due:e.date || null, prio:e.prio || '보통', tag:e.area || '나', hold:true}))]
  ];
  const doneN = S.journal.filter(e => e.cat === '할일' && e.done).length;
  $('#td-donecount').textContent = doneN ? `끝낸 내 할 일 ${doneN}개` : '';
  const row = i => `<div class="li"><button type="button" class="chk" data-act="todo-toggle" data-src="${i.src}" data-id="${i.id}" aria-label="끝냄" ${i.src === 'grade' && !S.canWrite ? 'disabled' : ''}></button>
    <div class="main"><div class="title">${esc(i.title) || '<span class="hint">(내용 없음)</span>'}</div>
    <div class="meta">${prioTag(i.prio)}${i.due ? `<span class="mono">${fmtMD(i.due)}</span>` : ''}${i.time ? `<span class="mono">${i.time}</span>` : ''}<span class="chip ${i.src === 'grade' ? 'acc' : ''}">${esc(i.tag)}</span>${i.every ? `<span class="chip">↻ ${EVERY_NAME[i.every]}</span>` : ''}</div></div>
    <div class="acts">${i.src === 'me' && i.due && i.due < k ? `<button type="button" class="btn small" data-act="todo-today" data-id="${i.id}">오늘로</button>` : ''}${i.due ? calBtn((i.src === 'me' ? 'j:' : 'tk:') + i.id) : ''}
    ${i.src === 'me' ? `<button type="button" class="btn small" data-act="me-hold" data-id="${i.id}">${i.hold ? '다시 하기' : '보류'}</button>` : `<button type="button" class="btn small" data-act="task-hold" data-id="${i.id}" ${S.canWrite ? '' : 'disabled'}>보류</button>`}
    ${IC_E(`data-act="${i.src === 'me' ? 'entry-edit' : 'task-edit'}" data-id="${i.id}"`)}</div></div>`;
  const lateMine = items.filter(i => i.src === 'me' && i.due && i.due < k).length;
  const html = groups.filter(g => g[2].length).map(([key, name, list]) => `<div class="tdg ${key}"><h4>${name} <span class="n">${list.length}</span>${key === 'late' && lateMine ? `<span class="grow"></span><button type="button" class="btn small" data-act="late-today">내 것 모두 오늘로 (${lateMine})</button><button type="button" class="btn small" data-act="late-done">모두 끝냄</button>` : ''}</h4><div class="list">${list.map(row).join('')}</div></div>`).join('');
  $('#td-groups').innerHTML = html || '<p class="empty" style="margin-top:12px">남은 할 일이 없어요. 위 칸에 "금요일까지 계획서 올리기 !높음"처럼 적어 보세요.</p>';
}
function renderCns(){
  $$('#cns-filter button').forEach(b => b.setAttribute('aria-pressed', b.dataset.c === S.cnsF));
  $$('#cns-way button').forEach(b => b.setAttribute('aria-pressed', b.dataset.w === (S.cnsW || 'all')));
  const list = S.journal.filter(e => (S.cnsF === 'all' ? (e.cat === '상담' || e.cat === '학부모') : e.cat === S.cnsF) && (!S.cnsW || S.cnsW === 'all' || cnsWay(e.text) === S.cnsW))
    .sort((a, b) => (a.date || '') < (b.date || '') ? 1 : (a.date || '') > (b.date || '') ? -1 : -byTime(a, b));
  $('#cns-list').innerHTML = list.length ? list.map(e => entryRow(e, true)).join('') : '<p class="empty">아직 상담 기록이 없어요. "내일 15시 5번 학부모 상담 #상담"처럼 적으면 날짜까지 함께 남아요.</p>';
}
function renderTTWeek(){
  if (!S.ttMon) S.ttMon = mondayOf(ymd(today()));
  const mon = S.ttMon, w = weekAt(mon), tk = ymd(today());
  const x = S.ttIdx[mon], term = x ? S.ttplan.terms[x.ti] : null;
  const e = addDays(fromYmd(mon), 4);
  $('#tt-week-label').textContent = `${term && term.key !== 'manual' ? term.label.replace(/^\d{4}학년도 /, '') + ' ' : ''}${w && w.no ? w.no + '주 · ' : ''}${fromYmd(mon).getMonth()+1}.${fromYmd(mon).getDate()} ~ ${e.getMonth()+1}.${e.getDate()}`;
  renderTTNav();
  const ts = S.ttplan;
  $('#tt-source').textContent = ts.file ? `반영된 파일: ${ts.file}${ts.title ? ' · ' + ts.title : ''} · ${(ts.terms || []).filter(t => t.key !== 'manual').map(t => `${t.label} ${t.weeks.length}주`).join(', ')}` : '아직 올린 시간표 파일이 없어요.';
  if (document.activeElement && document.activeElement.closest('#tt-week')) return;
  if (document.activeElement !== $('#tt-note')) $('#tt-note').value = w ? (w.note || '') : '';
  $('#tt-note').disabled = !w;
  if (!w){
    $('#tt-week').innerHTML = `<p class="empty">이 주는 시간표 파일에 없어서 기본 시간표를 써요. <button type="button" class="btn small" data-act="tt-make">이 주 시간표 따로 만들기</button></p>`;
    return;
  }
  const days = [0, 1, 2, 3, 4].map(i => ({i, k:ymd(addDays(fromYmd(mon), i)), d:w.days[i] || {s:[]}}));
  let h = `<div class="tablewrap"><table class="ttw"><thead><tr><th>교시</th>${days.map(({i, k, d}) => `<th class="${k === tk ? 'today' : ''}">${WD[i + 1]}<small>${fromYmd(k).getMonth()+1}.${fromYmd(k).getDate()}</small><button type="button" class="dayact" data-act="tt-off" data-i="${i}">${d.off ? '수업일로' : '휴일로'}</button></th>`).join('')}</tr></thead><tbody>`;
  for (let p = 0; p < 6; p++){
    if (p === lunchAt()){ const on = days.filter(x => !x.d.off).length; h += `<tr class="lunch"><td class="p">점심</td>${on ? `<td colspan="${on}" style="background:var(--surface-2)"></td>` : ''}</tr>`; }
    h += `<tr><td class="p">${p + 1}</td>`;
    days.forEach(({i, d}) => {
      if (d.off){ if (p === 0) h += `<td class="off" rowspan="7"><input type="text" id="ttw-off-${i}" data-ttoff="${i}" value="${esc(d.off)}" aria-label="${WD[i + 1]}요일 휴일 이름"></td>`; return; }
      const v = (d.s || [])[p] || '';
      h += `<td class="${cellJD(i, p, v) ? 'jd' : ''}"><input type="text" id="ttw-${i}-${p}" data-tti="${i}" data-ttp="${p}" value="${esc(v)}" title="${esc(expand(v))}" aria-label="${WD[i + 1]}요일 ${p + 1}교시"></td>`;
    });
    h += '</tr>';
  }
  $('#tt-week').innerHTML = h + '</tbody></table></div>';
}
function weekLabel(mon){
  const x = S.ttIdx[mon]; if (!x) return '';
  const t = S.ttplan.terms[x.ti], w = t.weeks[x.wi];
  return `${t.key === 'manual' ? '직접' : t.label.replace(/^\d{4}학년도 /, '')} ${w.no ? w.no + '주' : ''}`.trim();
}
function renderTTNav(){
  const mon = S.ttMon;
  const opts = [];
  (S.ttplan.terms || []).forEach(t => {
    const ws = (t.weeks || []).slice().sort((a, b) => a.mon < b.mon ? -1 : 1);
    if (!ws.length) return;
    opts.push(`<optgroup label="${esc(t.key === 'manual' ? '직접 만든 주' : t.label)}">` + ws.map(w => {
      const e = addDays(fromYmd(w.mon), 4);
      return `<option value="${w.mon}" ${w.mon === mon ? 'selected' : ''}>${w.no ? w.no + '주 · ' : ''}${fromYmd(w.mon).getMonth()+1}.${fromYmd(w.mon).getDate()}~${e.getMonth()+1}.${e.getDate()}</option>`;
    }).join('') + '</optgroup>');
  });
  $('#ttw-pick').innerHTML = (S.ttIdx[mon] ? '' : '<option value="" selected>파일에 없는 주</option>') + opts.join('');
  $('#ttw-pick').hidden = !opts.length;
  if (document.activeElement !== $('#ttw-date')) $('#ttw-date').value = mon;
  $('#ttw-caltoggle').setAttribute('aria-expanded', S.ttCalOpen);
  $('#ttw-cal').hidden = !S.ttCalOpen;
  if (!S.ttCalOpen) return;
  if (!S.ttCal){ const d = fromYmd(mon); S.ttCal = new Date(d.getFullYear(), d.getMonth(), 1); }
  const m = S.ttCal, start = addDays(m, -m.getDay()), tk = ymd(today());
  const weeks = addDays(start, 35).getMonth() === m.getMonth() ? 6 : 5;
  let h = `<div class="head"><button type="button" class="btn small" data-act="mcal-prev" aria-label="지난달">‹</button><strong>${m.getFullYear()}. ${pad(m.getMonth()+1)}</strong><button type="button" class="btn small" data-act="mcal-next" aria-label="다음 달">›</button><span class="hint">날짜를 누르면 그 주로 가요</span></div>`;
  h += '<table class="mcal"><thead><tr><th></th>' + [...WD].map((w, i) => `<th class="${i === 0 ? 'sun' : i === 6 ? 'sat' : ''}">${w}</th>`).join('') + '</tr></thead><tbody>';
  for (let r = 0; r < weeks; r++){
    const rowMon = ymd(addDays(start, r * 7 + 1));
    h += `<tr class="${rowMon === mon ? 'sel' : ''}"><td class="wk">${esc(weekLabel(rowMon).replace(/^\S+ /, '')) || ''}</td>`;
    for (let c = 0; c < 7; c++){
      const d = addDays(start, r * 7 + c), k = ymd(d), sf = (c > 0 && c < 6) ? subjFor(k) : {};
      const cls = [d.getMonth() !== m.getMonth() ? 'out' : '', (c === 0 || HOLIDAYS[k] || sf.off) ? 'red' : c === 6 ? 'blue' : '', k === tk ? 'tdy' : '', schoolEvents(k).length ? 'ev' : ''].join(' ');
      const tip = [HOLIDAYS[k] || sf.off, ...schoolEvents(k)].filter(Boolean).join(', ');
      h += `<td class="${cls}"><button type="button" data-act="mcal-day" data-date="${k}" title="${esc(tip)}" aria-label="${d.getMonth()+1}월 ${d.getDate()}일${tip ? ', ' + esc(tip) : ''}">${d.getDate()}</button></td>`;
    }
    h += '</tr>';
  }
  $('#ttw-cal').innerHTML = h + '</tbody></table>';
}
function goTTWeek(mon){
  S.ttMon = mon;
  const d = fromYmd(mon); S.ttCal = new Date(d.getFullYear(), d.getMonth(), 1);
  const x = S.ttIdx[mon]; if (x) S.ttTerm = S.ttplan.terms[x.ti].key;
  renderTTWeek(); renderTTOverview();
}
/* 전담 선생님 과목: 과목 이름으로 골라 두면 시간표에 파랗게 표시하고 따로 세어요 */
const isJDSub = v => ((S.profile.tabPrefs || {}).jdSubs || []).includes(expand(v)) || Object.values((S.profile.tabPrefs || {}).jdSlots || {}).some(x => expand(x) === expand(v));
/* 칸 하나가 전담인지: 전담 시간(요일·교시)을 정해 두었으면 그 자리의 그 과목만, 아니면 과목 이름으로 */
const cellJD = (i, p, v) => { if (!v) return false; const sl = (S.profile.tabPrefs || {}).jdSlots || {}; return Object.keys(sl).length ? !!sl[i + '-' + p] && expand(sl[i + '-' + p]) === expand(v) : isJDSub(v); };
function renderTTOverview(){
  const terms = (S.ttplan.terms || []).filter(t => (t.weeks || []).length);
  if (!terms.length){ $('#tt-terms').innerHTML = ''; $('#tt-overview').innerHTML = '<p class="empty">시간표 파일을 올리면 학기 전체 시간표가 여기에 한눈에 보여요.</p>'; $('#tt-counts').innerHTML = ''; return; }
  const tk = ymd(today()), curMon = mondayOf(tk);
  if (!S.ttTerm || !terms.some(t => t.key === S.ttTerm)){
    const hit = terms.find(t => t.weeks.some(w => w.mon === curMon)) || terms.find(t => t.weeks.some(w => w.mon > curMon)) || terms[terms.length - 1];
    S.ttTerm = hit.key;
  }
  $('#tt-terms').innerHTML = terms.map(t => `<button type="button" data-ttterm="${esc(t.key)}" aria-pressed="${t.key === S.ttTerm}">${esc(t.key === 'manual' ? '직접 만든 주' : t.label.replace(/^\d{4}학년도 /, ''))}</button>`).join('');
  const term = terms.find(t => t.key === S.ttTerm);
  const weeks = term.weeks.slice().sort((a, b) => a.mon < b.mon ? -1 : 1);
  let h = '<div class="tablewrap"><table class="tto"><thead><tr><th rowspan="2">주</th><th rowspan="2">기간</th>' +
    [1, 2, 3, 4, 5].map(i => `<th colspan="6" class="dg">${WD[i]}</th>`).join('') + '<th rowspan="2">학교 행사</th></tr><tr class="per">' +
    [1, 2, 3, 4, 5].map(() => [1, 2, 3, 4, 5, 6].map(p => `<th class="${p === 1 ? 'dg' : ''}">${p}</th>`).join('')).join('') + '</tr></thead><tbody>';
  const counts = {}, jdCounts = {}, raw = {};
  weeks.forEach(w => {
    h += `<tr class="${w.mon === curMon ? 'cur' : ''} ${w.mon === S.ttMon ? 'sel' : ''}" data-act="tt-goweek" data-mon="${w.mon}"><td class="wk">${w.no || ''}</td><td class="rg">${esc(w.range || '')}</td>`;
    [0, 1, 2, 3, 4].forEach(i => {
      const d = w.days[i] || {s:[]}, k = ymd(addDays(fromYmd(w.mon), i));
      if (d.off){ h += `<td class="off dg" colspan="6">${esc(d.off)}</td>`; return; }
      const sub = d.s || [];
      for (let p = 0; p < 6; p++){
        const v = sub[p] || '';
        if (v) counts[expand(v)] = (counts[expand(v)] || 0) + 1;
        if (v) raw[expand(v)] = Object.assign(raw[expand(v)] || {}, {[v]:((raw[expand(v)] || {})[v] || 0) + 1});
        const jdc = cellJD(i, p, v); if (jdc) jdCounts[expand(v)] = (jdCounts[expand(v)] || 0) + 1;
        h += `<td class="s ${p === 0 ? 'dg' : ''} ${k === tk && v ? 'today' : ''} ${jdc ? 'jd' : ''}" data-ttc="${w.mon}|${i}|${p}" title="${esc(expand(v) || '')} · 눌러서 고치기">${esc(v)}</td>`;
      }
    });
    h += `<td class="nt">${esc((w.events || []).map(e => `${fromYmd(e.date).getMonth()+1}.${fromYmd(e.date).getDate()} ${e.text}`).join(' · '))}</td></tr>`;
  });
  $('#tt-overview').innerHTML = h + '</tbody></table></div>';
  const total = Object.values(counts).reduce((a, b) => a + b, 0);
  const jdN = Object.values(jdCounts).reduce((a, c) => a + c, 0);
  TTJ.raw = raw; TTJ.weeks = weeks;
  $('#tt-counts').innerHTML = `<span class="chip acc">${esc(term.key === 'manual' ? '직접 만든 주' : term.label.replace(/^\d{4}학년도 /, ''))} 과목별 시간 · 모두 <b>${total}</b></span>` +
    (jdN ? `<span class="chip">담임 <b>${total - jdN}</b></span><span class="chip jd">전담 <b>${jdN}</b></span>` : '') +
    Object.entries(counts).sort((a, b) => (isJDSub(a[0]) - isJDSub(b[0])) || b[1] - a[1]).map(([n, c]) => `<button type="button" class="chip jdt ${isJDSub(n) ? 'jd' : ''}" data-jdsub="${esc(n)}" aria-pressed="${isJDSub(n)}" title="${isJDSub(n) ? '전담 과목 (누르면 풀어요)' : '눌러서 전담 과목으로 표시'}">${esc(n)} <b>${c}</b></button>`).join('') +
    `<span class="hint" style="align-self:center">과목을 누르면 전담 과목으로 표시돼요(파란 굵은 글씨).</span>`;
  { /* 전담 과목 목표 시수 (학기마다) */
    const jds = Object.keys(counts).filter(isJDSub).concat(Object.keys(jdCounts).filter(n => !isJDSub(n))), tg = (((S.profile.tabPrefs || {}).jdTarget || {})[term.key]) || {};
    $('#tt-jdtgt').innerHTML = jds.length ? `<b class="jdt-h">전담 시수 맞추기 · ${esc(term.key === 'manual' ? '직접 만든 주' : term.label.replace(/^\d{4}학년도 /, ''))}</b>` + jds.map(n => {
      const c = jdCounts[n] || 0, t = +tg[n] || 0, d = c - t;
      const st = !t ? '<span class="hint">목표를 적어 주세요</span>' : d === 0 ? '<span class="jdt-st ok">딱 맞아요</span>' : d > 0 ? `<span class="jdt-st over">${d}시간 넘쳐요</span>` : `<span class="jdt-st short">${-d}시간 모자라요</span>`;
      return `<span class="jdt-row"><b>${esc(n)}</b> 지금 <b>${c}</b> / 목표 <input type="number" min="0" max="200" data-jdtgt="${esc(n)}" value="${t || ''}" aria-label="${esc(n)} 목표 시수" ${S.uid ? '' : 'disabled'}> ${st}</span>`;
    }).join('') : ''; }
  renderJDSlots();
}
/* 전담 시간 정하기: 요일·교시마다 전담 과목을 골라 두고, 학기 전체에 한꺼번에 채워요 */
const TTJ = {raw:{}, weeks:[]};
function renderJDSlots(){
  const el = $('#tt-jdslot-b'); if (!el) return;
  const tp = S.profile.tabPrefs || {}, sl = tp.jdSlots || {}, subs = [...new Set((tp.jdSubs || []).concat(Object.values(sl).map(expand)))];
  if (!subs.length){ el.innerHTML = '<p class="hint" style="margin:0">먼저 위 과목별 시간에서 전담 과목(예: 체육, 영어)을 눌러 주세요.</p>'; return; }
  if (el.contains(document.activeElement)) return;
  let h = '<div class="tablewrap"><table class="ttw jds"><thead><tr><th>교시</th>' + [1, 2, 3, 4, 5].map(d => `<th>${WD[d]}</th>`).join('') + '</tr></thead><tbody>';
  for (let p = 0; p < 6; p++){
    h += `<tr><td class="p">${p + 1}</td>` + [0, 1, 2, 3, 4].map(i => { const v = sl[i + '-' + p] || ''; return `<td class="${v ? 'jd' : ''}"><select data-jds="${i}-${p}" aria-label="${WD[i + 1]}요일 ${p + 1}교시 전담"><option value="">—</option>${subs.map(n => `<option ${expand(v) === n ? 'selected' : ''}>${esc(n)}</option>`).join('')}</select></td>`; }).join('') + '</tr>';
  }
  const n = Object.keys(sl).length;
  el.innerHTML = h + `</tbody></table></div><div class="row" style="margin-top:8px"><span class="hint grow">${n ? `전담 시간 ${n}칸을 정했어요. 이제 그 자리의 전담 과목만 전담으로 세어요(예: 생존수영 주간 담임 체육은 빼고).` : '칸을 고르면 그 시간만 전담으로 세어요.'}</span>${n ? '<button type="button" class="btn small primary" id="jds-fill">이 학기 모든 주를 이대로 채우기</button>' : ''}</div>`;
}
$('#tt-jdslot').addEventListener('change', e => {
  const sel = e.target.closest('[data-jds]'); if (!sel || !S.uid) return;
  const tp = S.profile.tabPrefs = S.profile.tabPrefs || {}, sl = tp.jdSlots = Object.assign({}, tp.jdSlots || {});
  if (sel.value) sl[sel.dataset.jds] = sel.value; else delete sl[sel.dataset.jds];
  saveProfile(); sel.blur(); renderTTWeek(); renderTTOverview();
});
$('#tt-jdslot').addEventListener('click', e => {
  const b = e.target.closest('#jds-fill'); if (!b || !S.uid) return;
  const sl = (S.profile.tabPrefs || {}).jdSlots || {}, weeks = TTJ.weeks || [];
  if (!twoStep(b, `${weeks.length}주 전체 덮어쓸까요?`)) return;
  const short = n => { const m = TTJ.raw[n] || {}; return Object.keys(m).sort((a, c) => m[c] - m[a])[0] || n; };
  let k = 0;
  weeks.forEach(w => Object.entries(sl).forEach(([key, n]) => { const [i, p] = key.split('-').map(Number); const d = w.days[i]; if (!d || d.off) return; d.s = d.s || []; while (d.s.length < 6) d.s.push(''); if (expand(d.s[p] || '') !== expand(n)){ d.s[p] = short(expand(n)); k++; } }));
  b.blur(); saveTtplan(); renderTTWeek(); renderTTOverview(); toast(k ? `${k}칸을 전담 시간표대로 바꿨어요. 휴일은 그대로 뒀어요.` : '이미 전담 시간표대로 되어 있어요.');
});
function renderTT(){
  renderTTWeek(); renderTTOverview();
  if (document.activeElement && document.activeElement.closest('#tt')) return;
  const tt = S.profile.timetable || {};
  let h = '<thead><tr><th>교시</th>' + [1, 2, 3, 4, 5].map(w => `<th>${WD[w]}</th>`).join('') + '</tr></thead><tbody>';
  for (let i = 0; i < 6; i++){
    h += `<tr><td class="mono">${i + 1}</td>` + [1, 2, 3, 4, 5].map(w => `<td><input type="text" id="tt-${w}-${i}" value="${esc((tt[w] || [])[i] || '')}" aria-label="${WD[w]}요일 ${i + 1}교시"></td>`).join('') + '</tr>';
  }
  $('#tt').innerHTML = h + '</tbody>';
}
/* 학생 카드 맨 위: 이 학생 명부 칸 (명부 탭의 칸 정리를 따라요). 보호자 연락처는 눌러야 보여요. */
const STUR = {show:null};
function stuRosBox(info){
  if (!info || info.no == null) return '';
  const cols = (ROS.m && ROS.m.cols ? ROS.m.cols() : ROS_F.map(([f, n]) => ({f, n, ex:-1})));
  if (!cols.length) return '';
  const dis = S.uid ? '' : 'disabled';
  const cell = c => {
    const v = c.ex < 0 ? info[c.f] : (info.x || {})[c.n];
    if (c.f === 'phone' && v && STUR.show !== info.no) return `<div class="f"><span>${esc(c.n)}</span><button type="button" class="btn small sr-show" data-srshow="${info.no}">•••• 눌러서 보기</button></div>`;
    return `<label class="f"><span>${esc(c.n)}</span><input type="text" data-srf="${esc(c.ex < 0 ? c.f : 'x:' + c.n)}" data-no="${info.no}" value="${esc(v ?? '')}" autocomplete="off" ${dis}></label>`;
  };
  return `<section class="sc stu-ros"><h4>명부 <small>여기서 바로 고쳐요 · 칸은 명부 표의 "칸 정리"를 따라요</small></h4><div class="sr-grid">${cols.map(cell).join('')}</div></section>`;
}
function renderStu(){
  const roster = S.profile.roster || [];
  if (!roster.length){ $('#stu-form').hidden = true; $('#stu-grid').innerHTML = ''; $('#stu-detail').innerHTML = '<p class="empty">"학생명부" 탭에서 명단을 넣으면 학생마다 기록이 모여요.</p>'; return; }
  const counts = {};
  S.journal.forEach(e => (e.students || []).forEach(n => { counts[n] = (counts[n] || 0) + 1; }));
  const fix = relinkCandidates();
  $('#stu-relink').hidden = !fix.length;
  if (fix.length) $('#stu-relink').innerHTML = `<span>학생 이름으로 적었지만 학생 카드에 아직 이어지지 않은 기록이 ${fix.length}개 있어요.</span><button type="button" class="btn small primary" id="relink-go">학생 카드에 이어 붙이기</button>`;
  if ((S.selStu === null || !roster.some(r => r.no === S.selStu)) && roster.length) S.selStu = roster[0].no;
  $('#stu-grid').style.setProperty('--rows', Math.ceil(roster.length / 2));
  $('#stu-grid').innerHTML = roster.map(r => `<button type="button" data-stu="${r.no}" aria-pressed="${S.selStu === r.no}"><span>${esc(stuName(r.no))}</span><span class="n">${counts[r.no] || 0}</span></button>`).join('');
  $('#stu-form').hidden = S.selStu === null;
  if (S.selStu !== null) $('#stu-input').placeholder = `${stuName(S.selStu)} 기록 적기 (예: 쉬는 시간 다툼 후 화해함)`;
  if (S.selStu === null){ $('#stu-detail').innerHTML = '<p class="hint">학생을 누르면 그 학생의 기록이 날짜순으로 모이고, 바로 적을 수 있어요.</p>'; return; }
  const no = S.selStu, info = (S.profile.roster || []).find(r => r.no === no) || {};
  if (STUR.show !== null && STUR.show !== no) STUR.show = null;
  const all = S.journal.filter(e => (e.students || []).includes(no)).sort((a, b) => a.date < b.date ? 1 : a.date > b.date ? -1 : -byTime(a, b));
  const catT = {}; all.forEach(e => { catT[e.cat] = (catT[e.cat] || 0) + 1; });
  const cat = S.stuCat || 'all';
  const list = cat === 'all' ? all : all.filter(e => e.cat === cat);
  const ae = document.activeElement;
  const keepHb = ae && ae.id === 'stu-hb';
  const facts = [info.sex, info.birth && '생일 ' + info.birth, info.prev && '이전 ' + info.prev, info.guardian && '보호자 ' + info.guardian, info.phone].filter(Boolean);
  const card = studentSummary(no);
  const hb = ((S.stuNotes || {}).hb || {})[no] || '';
  const head = `<div class="stu-head"><div class="nm"><button type="button" class="btn small" data-stu-nav="-1" aria-label="이전 학생">‹</button><strong>${esc(stuName(no))}</strong><button type="button" class="btn small" data-stu-nav="1" aria-label="다음 학생">›</button></div>
    <span class="grow"></span><button type="button" class="btn small gas-only" id="stu-print">학생 카드 인쇄</button></div>
    ${stuRosBox(info)}
    <div class="stu-cards">
      <section class="sc"><h4>출결 <small>${card.sy}</small></h4>${card.attHtml}</section>
      <section class="sc"><h4>평가·제출 <small>평가 · 체크리스트</small></h4>${card.evalHtml}</section>
      <section class="sc"><h4>누가기록 <small>${all.length}건</small></h4><div class="tally">${CATS.filter(c => catT[c]).map(c => `<span class="pill" ${catStyle(c)}>${c} ${catT[c]}</span>`).join('') || '<span class="hint">아직 없어요.</span>'}</div>
        <p class="hint" style="margin:6px 0 0">학급일지에 "${esc(info.name || no + '번')} …"처럼 이름이나 번호를 넣어 적으면 자동으로 여기 모여요.</p></section>
    </div>
    ${(() => { const hbs = all.filter(e => e.cat === '행발').sort((a, b) => (a.date || '') < (b.date || '') ? -1 : 1); return `<section class="sc hblog"><h4>행발 누가기록 <small>${hbs.length}건 · 학급일지에 "행발 ${esc(info.name || no + '번')} …"처럼 적으면 모여요</small></h4>${hbs.length ? `<ul class="hbl">${hbs.map(e => `<li><span class="mono">${e.date ? mdShort(e.date) : ''}</span><span>${esc(e.text)}</span></li>`).join('')}</ul><button type="button" class="btn small" id="hb-draft">아래 종합의견 초안에 모두 붙이기</button>` : '<p class="hint" style="margin:0">아직 행발 기록이 없어요.</p>'}</section>`; })()}
    <section class="sc hbbox"><h4>행동특성 및 종합의견 <small id="stu-hb-n">${hb.length}자</small></h4>
      <textarea id="stu-hb" rows="4" placeholder="아래 누가기록을 보며 행발 초안을 적어 두세요. 나만 볼 수 있어요." aria-label="행동특성 및 종합의견">${esc(hb)}</textarea></section>`;
  if (keepHb){ /* 쓰는 중에는 위쪽을 다시 그리지 않아요 */ $('#stu-tl').innerHTML = tlHtml(); return; }
  function tlHtml(){ return `<div class="seg stu-cats" role="group" aria-label="분류">${[['all', `전체 ${all.length}`]].concat(CATS.filter(c => catT[c]).map(c => [c, `${c} ${catT[c]}`])).map(([v, n]) => `<button type="button" data-stu-cat="${v}" aria-pressed="${cat === v}">${n}</button>`).join('')}</div>
    <div class="list">${list.length ? list.map(e => entryRow(e, true)).join('') : '<p class="empty">아직 이 학생 기록이 없어요.</p>'}</div>`; }
  $('#stu-detail').innerHTML = head + `<h3 class="stu-sub">누가기록</h3><div id="stu-tl">${tlHtml()}</div>`;
}
function relinkCandidates(){
  return S.journal.map(e => {
    const found = namesIn(' ' + (e.text || '') + ' ').filter(n => !(e.students || []).includes(n));
    const lead = (e.text || '').match(/^(출결|상담|생활|행발|행동발달|학부모|수업|메모)\s*[:·]?\s+/);
    if (!found.length && !(lead && e.cat === '메모')) return null;
    if (!found.length && !(e.students || []).length) return null;
    return {e, found, lead};
  }).filter(Boolean);
}
async function relinkNames(){
  const list = relinkCandidates(); if (!list.length) return;
  const col = S.db.doc(PROFILE()).collection('journal'); let n = 0;
  for (const {e, found, lead} of list){
    const students = (e.students || []).concat(found);
    const upd = {students};
    if (lead && (e.cat === '메모' || !e.cat)){ upd.cat = lead[1] === '행동발달' ? '행발' : lead[1]; upd.text = e.text.slice(lead[0].length); }
    const cat = upd.cat || e.cat;
    if (cat === '출결' && !e.att){ upd.cat = '출결'; upd.att = inferAtt(upd.text || e.text, true); }
    try { await col.doc(e.id).update(upd); n++; } catch (er){ wErr(er, false); break; }
  }
  toast(`${n}개 기록을 학생 카드에 이어 붙였어요.`);
}
function studentSummary(no){
  const sy = schoolYearOf(today());
  const ix = attIndex(), tot = ATT_COLS.map(() => 0), days = [];
  Object.keys(ix).forEach(k => { const [n, d] = k.split('|'); if (+n !== no || d < sy.from || d > sy.to) return; const a = ix[k]; const ci = ATT_COLS.findIndex(c => c[0] === a.kind && (c[1] === null || c[1] === a.reason)); if (ci >= 0) tot[ci]++; days.push([d, a]); });
  days.sort((a, b) => a[0] < b[0] ? 1 : -1);
  const attHtml = `<div class="atot">${ATT_COLS.map((c, i) => `<span class="${tot[i] ? 'has' : ''}"><b>${tot[i]}</b>${c[2]}</span>`).join('')}</div>` +
    (days.length ? `<ul class="mini">${days.slice(0, 6).map(([d, a]) => `<li><span class="mono">${mdShort(d)}</span> ${esc(attLabel(a))}${a.e.text ? ' · ' + esc(a.e.text) : ''}</li>`).join('')}${days.length > 6 ? `<li class="hint">외 ${days.length - 6}일 (출결 탭에서 모두 보기)</li>` : ''}</ul>` : '<p class="hint" style="margin:4px 0 0">개근 중이에요.</p>');
  const sd = sumData(), items = sd.items, vals = sd.values;
  const rows = items.map(it => {
    const v = (vals[it.id] || {})[no];
    let out = '', cls = '';
    if (it.type === 'check'){ out = v === true ? '제출' : '미제출' + (typeof v === 'string' && v ? ` (${esc(v)})` : ''); cls = v === true ? '' : 'miss'; }
    else if (it.type === 'score'){ const ns = Object.values(vals[it.id] || {}).map(Number).filter(n => !isNaN(n)); const avg = ns.length ? Math.round(ns.reduce((a, b) => a + b, 0) / ns.length * 10) / 10 : null; out = v !== undefined && v !== '' ? `<b>${esc(v)}</b>${avg !== null ? ` <small>반 평균 ${avg}</small>` : ''}` : '—'; }
    else out = v ? `<b>${esc(v)}</b>` : '—';
    return `<li class="${cls}"><span>${esc(it.name)}</span><span>${out}</span></li>`;
  }).join('');
  const ga = groupAverages(no).filter(x => x.avg !== null);
  const groupsOrder = [...new Set(items.map(it => it.group || ''))];
  const rowsArr = items.map((it, i) => ({it, html:rows.split('</li>')[i] + '</li>'}));
  const grouped = groupsOrder.map(g => { const rs = rowsArr.filter(x => (x.it.group || '') === g).map(x => x.html).join(''); const av = ga.find(x => x.g === g); return (g ? `<li class="gh"><span>${esc(g)}</span>${av ? `<span>평균 <b>${av.avg}</b></span>` : '<span></span>'}</li>` : '') + rs; }).join('');
  const evalHtml = items.length ? `<ul class="evl">${grouped}</ul>` : '<p class="hint">평가 탭에서 결과를 넣거나 체크리스트에 칸을 만들면 이 학생 결과가 여기 모여요.</p>';
  return {sy:sy.label, attHtml, evalHtml, tot};
}
const STUNOTES = () => `data/users/${S.uid}/stunotes`;
let hbTimer;
document.addEventListener('input', e => {
  if (e.target.id !== 'stu-hb' || !S.uid || S.selStu === null) return;
  const no = S.selStu, v = e.target.value;
  $('#stu-hb-n').textContent = v.length + '자';
  S.stuNotes = S.stuNotes || {hb:{}}; S.stuNotes.hb = Object.assign({}, S.stuNotes.hb, {[no]:v});
  clearTimeout(hbTimer); hbTimer = setTimeout(() => queueSet(STUNOTES(), () => ({hb:S.stuNotes.hb, updatedAt:Date.now()}), false), 700);
});
async function printStudent(no){
  if (no === null) return;
  const info = (S.profile.roster || []).find(r => r.no === no) || {}, c = studentSummary(no);
  const all = S.journal.filter(e => (e.students || []).includes(no)).sort((a, b) => a.date < b.date ? -1 : 1);
  const hb = ((S.stuNotes || {}).hb || {})[no] || '';
  printDoc(`<div class="pdoc"><h1 style="font-size:18pt;letter-spacing:.1em">학생 기록 카드</h1>
    <div class="meta"><span>${esc(classLabel())} ${esc(stuName(no))}</span><span>${esc([info.sex, info.birth].filter(Boolean).join(' · '))}</span><span>${c.sy}</span></div>
    <table><tr>${ATT_COLS.map(x => `<th>${x[2]}</th>`).join('')}</tr><tr>${c.tot.map(n => `<td>${n}</td>`).join('')}</tr></table>
    <h3 style="font-size:12pt;margin:6mm 0 2mm">평가·제출</h3><div style="font-size:10pt">${c.evalHtml}</div>
    <h3 style="font-size:12pt;margin:6mm 0 2mm">행동특성 및 종합의견</h3><div class="box">${esc(hb).replace(/\n/g, '<br>')}</div>
    <h3 style="font-size:12pt;margin:6mm 0 2mm">누가기록 (${all.length}건)</h3>
    <table><thead><tr><th style="width:16%">날짜</th><th style="width:10%">분류</th><th>내용</th></tr></thead><tbody>${all.map(e => `<tr><td>${e.date ? mdShort(e.date) : ''}${e.end ? '~' + mdShort(e.end) : ''}</td><td>${e.cat}</td><td style="text-align:left">${esc(e.text || '')}</td></tr>`).join('') || '<tr><td colspan="3">기록 없음</td></tr>'}</tbody></table></div>`);
}
/* 체크리스트: 칸은 늘 10개쯤 깔아 두고, 제목을 눌러 이름·종류를 정해요 */
const SH_MIN = 10, SH_LV = '매우 잘함, 잘함, 보통, 노력 요함';
const SH = {sel:new Set(), edit:null, arm:false};
const shLevels = v => v.split(/[,·\/]/).map(x => x.trim()).filter(Boolean).slice(0, 8);
function placeShPop(){
  const pop = $('#sh-pop'), btn = $(`#sheet [data-shh="${SH.edit === 'new' ? 'new' : CSS.escape(SH.edit)}"]`);
  if (!btn){ pop.hidden = true; return; }
  pop.hidden = false;
  const p = $('#p-sheet').getBoundingClientRect(), b = btn.getBoundingClientRect();
  const w = pop.offsetWidth || 320;
  pop.style.left = Math.max(0, Math.min(b.left - p.left, p.width - w)) + 'px';
  pop.style.top = (b.bottom - p.top + 4) + 'px';
}
function openShPop(id){
  if (!S.uid){ toast('로그인한 상태로 열어야 쓸 수 있어요.'); return; }
  SH.edit = id; SH.arm = false;
  const it = id === 'new' ? null : (S.sheet.items || []).find(x => x.id === id);
  $('#shp-name').value = it ? it.name : '';
  $('#shp-type').value = it && (it.type === 'check' || it.type === 'text') ? it.type : 'check';
  $('#shp-levels').value = it && it.levels ? it.levels.join(', ') : SH_LV;
  $('#shp-group').value = it ? (it.group || '') : '';
  $('#shp-lvwrap').hidden = $('#shp-type').value !== 'level';
  $('#shp-del').hidden = !it; $('#shp-move').hidden = !it;
  $('#shp-del').textContent = '칸 지우기'; $('#shp-save').textContent = '저장';
  renderSheet(); $('#shp-name').focus(); $('#shp-name').select();
}
function closeShPop(){ if (!SH.edit) return; SH.edit = null; SH.arm = false; $('#sh-pop').hidden = true; renderSheet(); }
$('#shp-type').addEventListener('change', e => { $('#shp-lvwrap').hidden = e.target.value !== 'level'; SH.arm = false; $('#shp-save').textContent = '저장'; });
$('#shp-cancel').onclick = closeShPop;
$('#shp-save').onclick = () => {
  const name = $('#shp-name').value.trim().slice(0, 40); if (!name){ toast('칸 제목을 적어 주세요.'); $('#shp-name').focus(); return; }
  const type = $('#shp-type').value, group = $('#shp-group').value.trim().slice(0, 30);
  const levels = type === 'level' ? shLevels($('#shp-levels').value) : null;
  if (type === 'level' && levels.length < 2){ toast('단계를 두 개 이상 쉼표로 적어 주세요.'); $('#shp-levels').focus(); return; }
  S.sheet.items = S.sheet.items || []; S.sheet.values = S.sheet.values || {};
  if (SH.edit === 'new'){
    const item = {id:'i' + Date.now().toString(36), name, type, createdAt:Date.now()};
    if (group) item.group = group; if (levels) item.levels = levels;
    S.sheet.items.push(item);
  } else {
    const it = S.sheet.items.find(x => x.id === SH.edit); if (!it){ closeShPop(); return; }
    const vals = S.sheet.values[it.id] || {}, hasVals = Object.keys(vals).length > 0;
    if (type !== it.type && hasVals && !SH.arm){ SH.arm = true; $('#shp-save').textContent = '적은 것 지우고 바꾸기'; toast('종류를 바꾸면 이 칸에 적은 것이 지워져요. 한 번 더 누르면 바꿔요.'); return; }
    if (type !== it.type) delete S.sheet.values[it.id];
    it.name = name; it.type = type; if (it.day) it.named = true;
    if (group) it.group = group; else delete it.group;
    if (levels) it.levels = levels; else delete it.levels;
  }
  SH.edit = null; $('#sh-pop').hidden = true; saveSheet(); renderSheet(); toast('칸을 저장했어요.');
};
$('#shp-del').onclick = () => {
  const id = SH.edit; if (!id || id === 'new') return;
  if (!twoStep($('#shp-del'), '정말 지울까요? (적은 것도 지워져요)')) return;
  S.sheet.items = S.sheet.items.filter(x => x.id !== id); delete S.sheet.values[id];
  SH.edit = null; $('#sh-pop').hidden = true; saveSheet(); renderSheet(); toast('칸을 지웠어요.');
};
$('#shp-move').addEventListener('click', e => {
  const b = e.target.closest('[data-shmv]'); if (!b) return;
  const a = S.sheet.items, i = a.findIndex(x => x.id === SH.edit); if (i < 0) return;
  const [it] = a.splice(i, 1), m = b.dataset.shmv;
  a.splice(m === 'first' ? 0 : m === 'last' ? a.length : Math.max(0, Math.min(a.length, i + Number(m))), 0, it);
  saveSheet(); renderSheet();
});
$('#sh-pop').addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.matches('input')){ e.preventDefault(); $('#shp-save').click(); } });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && SH.edit) closeShPop(); });
document.addEventListener('mousedown', e => { if (!SH.edit || !e.target.isConnected) return; if (e.target.closest('#sh-pop, [data-shh]')) return; closeShPop(); });
/* 체크리스트에 붙여넣기: 학생명부·엑셀에서 한 열(여러 줄)을 복사해 칸 하나에 붙이면 아래 학생들로 쭉 들어가요. 여러 열이면 오른쪽 칸으로도. */
document.addEventListener('paste', e => {
  const a = document.activeElement; if (!a || !a.closest || !a.closest('#sheet')) return;
  const cell = a.closest('[data-item][data-no]'); if (!cell || !S.uid) return;
  const txt = (e.clipboardData || window.clipboardData).getData('text') || '';
  if (!/[\n\t]/.test(txt.replace(/\s+$/, ''))) return;
  e.preventDefault();
  const rows = txt.replace(/\r/g, '').replace(/\n+$/, '').split('\n').map(l => l.split('\t'));
  const nos = [...new Set([...$$('#sheet tbody [data-no]')].map(x => x.dataset.no))];
  const items = S.sheet.items || [], ci0 = items.findIndex(x => x.id === cell.dataset.item), ri0 = nos.indexOf(cell.dataset.no);
  if (ci0 < 0 || ri0 < 0) return;
  const YES = /^(o|ㅇ|○|●|v|✓|✔|y|yes|제출|냄|완료|true|1|예)$/i, NO = /^(x|ㅌ|×|-|미제출|안냄|false|0)$/i;
  let n = 0, cut = 0;
  rows.forEach((cols, ri) => cols.forEach((raw, ci) => {
    const it = items[ci0 + ci], no = nos[ri0 + ri]; if (!it || no == null){ cut++; return; }
    const m = S.sheet.values[it.id] = Object.assign({}, S.sheet.values[it.id]), v = raw.trim();
    if (it.type === 'check'){ if (!v || NO.test(v)) delete m[no]; else if (YES.test(v)) m[no] = true; else m[no] = v.slice(0, 60); }
    else if (it.type === 'score'){ if (v === '') delete m[no]; else if (!isNaN(Number(v))) m[no] = Number(v); }
    else { if (v) m[no] = v.slice(0, 200); else delete m[no]; }
    n++;
  }));
  saveSheet(); renderSheet();
  toast(`${rows.length}줄을 붙여 넣었어요.${cut ? ` (칸이나 학생이 모자라서 ${cut}칸은 뺐어요)` : ''} 체크 칸은 O·✓·제출은 체크, 다른 말은 미제출 사유로 들어가요.`);
});
function shBulk(id, val){
  const roster = S.profile.roster || [], who = SH.sel.size ? roster.filter(r => SH.sel.has(r.no)) : roster;
  const it = (S.sheet.items || []).find(x => x.id === id); if (!it || !who.length) return;
  const m = S.sheet.values[id] = S.sheet.values[id] || {};
  who.forEach(r => { if (val === '__clear' || val === '') delete m[r.no]; else m[r.no] = val === '__on' ? true : it.type === 'score' ? Number(val) : val; });
  saveSheet(); renderSheet();
  toast(`${SH.sel.size ? who.length + '명' : '모두'}에게 ${val === '__clear' || val === '' ? '비웠어요' : val === '__on' ? '✓를 넣었어요' : `"${val}"을(를) 넣었어요`}.`);
}
function renderSheet(){
  renderPlanBox();
  $('#sh-groups').innerHTML = [...new Set((S.sheet.items || []).map(it => it.group).filter(Boolean))].map(g => `<option value="${esc(g)}">`).join('');
  const roster = S.profile.roster || [], items = S.sheet.items || [], vals = S.sheet.values || {};
  $('#sh-missing').checked = S.onlyMissing;
  if (!roster.length){ $('#sheet').innerHTML = '<p class="empty">체크리스트를 쓰려면 먼저 "명부"를 넣어 주세요.</p>'; return; }
  const has = (it, no) => { const v = (vals[it.id] || {})[no]; return it.type === 'check' ? v === true : (v !== undefined && v !== null && v !== '' && v !== false); };
  let rows = roster;
  if (S.onlyMissing) rows = roster.filter(r => items.some(it => !has(it, r.no)));
  const head = items.map(it => {
    const got = roster.filter(r => has(it, r.no));
    let stat = `${roster.length - got.length}명 남음`;
    if (it.type === 'check') stat = `제출 ${got.length} · 미제출 ${roster.length - got.length}`;
    if (it.type === 'level'){ const c = {}; got.forEach(r => { const v = vals[it.id][r.no]; c[v] = (c[v] || 0) + 1; }); stat = (it.levels || []).map(l => `${l} ${c[l] || 0}`).join(' · ') + (got.length < roster.length ? ` · 남음 ${roster.length - got.length}` : ''); }
    if (it.type === 'score' && got.length){
      const nums = got.map(r => Number(vals[it.id][r.no])).filter(n => !isNaN(n));
      if (nums.length) stat = `평균 ${Math.round(nums.reduce((a, b) => a + b, 0) / nums.length * 10) / 10} · 최고 ${Math.max(...nums)} · 최저 ${Math.min(...nums)}`;
    }
    const bulk = it.type === 'check' ? `<select class="sh-bulk" data-shbulk="${it.id}" aria-label="${esc(it.name)} 한꺼번에"><option value="">한꺼번에 ▾</option><option value="__on">✓ 냈어요</option><option value="__clear">비우기</option></select>`
      : it.type === 'level' ? `<select class="sh-bulk" data-shbulk="${it.id}" aria-label="${esc(it.name)} 한꺼번에"><option value="">한꺼번에 ▾</option>${(it.levels || []).map(l => `<option value="${esc(l)}">${esc(l)}</option>`).join('')}<option value="__clear">비우기</option></select>`
      : `<input class="sh-bulk" data-shbulkt="${it.id}" ${it.type === 'score' ? 'inputmode="decimal"' : ''} placeholder="한꺼번에 쓰기" aria-label="${esc(it.name)} 한꺼번에 쓰기">`;
    return `<th class="sh-col${SH.edit === it.id ? ' on' : ''}"><button type="button" class="sh-hbtn" data-shh="${it.id}" title="눌러서 칸 제목·종류 고치기">${it.day ? `<small class="mono">${mdShort(it.day)}</small> ` : ''}${esc(it.name)}<span class="ed" aria-hidden="true">✎</span></button>
      <span class="stat">${it.type === 'check' ? '' : ({score:'점수', level:'단계', text:'글'}[it.type] || '') + ' · '}${stat}</span>${bulk}</th>`;
  }).join('') + Array.from({length:Math.max(1, SH_MIN - items.length)}, (_, i) => `<th class="sh-col sh-blank${SH.edit === 'new' && i === 0 ? ' on' : ''}"><button type="button" class="sh-hbtn" data-shh="new" title="눌러서 새 칸 만들기">${i === 0 ? '+ 칸 제목' : ''}</button></th>`).join('');
  const blanks = '<td class="sh-empty"></td>'.repeat(Math.max(1, SH_MIN - items.length));
  const body = rows.map(r => `<tr class="${SH.sel.has(r.no) ? 'picked' : ''}"><td class="sel"><input type="checkbox" data-shsel="${r.no}" ${SH.sel.has(r.no) ? 'checked' : ''} aria-label="${esc(r.name || r.no + '번')} 고르기"></td><td class="mono">${r.no}</td><td class="name">${esc(r.name || '')}</td>${items.map(it => {
    const v = (vals[it.id] || {})[r.no];
    if (it.type === 'check') return `<td class="subm"><div class="row"><button type="button" class="tick" data-act="tick" data-item="${it.id}" data-no="${r.no}" aria-label="${r.no}번 ${esc(it.name)} 제출">${v === true ? '✓' : ''}</button>${v === true ? '' : `<input type="text" class="why" id="why-${it.id}-${r.no}" data-item="${it.id}" data-no="${r.no}" data-why="1" value="${esc(typeof v === 'string' ? v : '')}" placeholder="미제출 사유" aria-label="${r.no}번 미제출 사유">`}</div></td>`;
    if (it.type === 'level') return `<td><select class="lv" id="lv-${it.id}-${r.no}" data-item="${it.id}" data-no="${r.no}" aria-label="${r.no}번 ${esc(it.name)}"><option value=""></option>${(it.levels || []).map(l => `<option ${v === l ? 'selected' : ''}>${esc(l)}</option>`).join('')}</select></td>`;
    return `<td><input class="${it.type === 'text' ? 'txt' : ''}" ${it.type === 'score' ? 'type="number" inputmode="decimal"' : 'type="text"'} data-item="${it.id}" data-no="${r.no}" value="${esc(v ?? '')}" aria-label="${r.no}번 ${esc(it.name)}"></td>`;
  }).join('')}${blanks}</tr>`).join('');
  const grs = [...new Set(items.filter(it => it.type === 'score' && it.group).map(it => it.group))];
  const avgHead = grs.map(g => { const al = roster.map(r => groupAverages(r.no).find(x => x.g === g)).filter(x => x && x.avg !== null).map(x => x.avg); return `<th class="avg">${esc(g)} 평균<span class="stat">반 ${al.length ? Math.round(al.reduce((a, b) => a + b, 0) / al.length * 10) / 10 : '—'}</span></th>`; }).join('');
  const body2 = grs.length ? rows.map((r, ri) => body.split('</tr>')[ri] + grs.map(g => { const x = groupAverages(r.no).find(y => y.g === g); return `<td class="avg">${x && x.avg !== null ? x.avg : ''}</td>`; }).join('') + '</tr>').join('') : body;
  const allOn = rows.length && rows.every(r => SH.sel.has(r.no));
  $('#sheet').innerHTML = (SH.sel.size ? `<p class="hint" style="margin:0 0 6px"><b>${SH.sel.size}명</b> 골랐어요. "한꺼번에"는 이 학생들에게만 들어가요. <button type="button" class="btn small" id="sh-sel-clear">고르기 풀기</button></p>` : '')
    + `<div class="tablewrap"><table class="sheet"><thead><tr><th class="sel"><input type="checkbox" id="sh-sel-all" ${allOn ? 'checked' : ''} aria-label="모두 고르기"></th><th>번호</th><th>이름</th>${head}${avgHead}</tr></thead><tbody>${body2 || `<tr><td colspan="${items.length + 4}" class="hint">모두 냈어요.</td></tr>`}</tbody></table></div>`;
  if (SH.edit) placeShPop();
}
function renderRoster(){
  if (ROS.m) ROS.m.render();
  renderRosterQuick();
}
function renderRosterQuick(){
  if (document.activeElement && document.activeElement.closest('#p-roster .quick')) return;
  $('#r-class').innerHTML = classOptions(S.profile.myClass, false);
  $('#r-text').value = (S.profile.roster || []).map(r => [r.no, r.name, r.sex].filter(Boolean).join(' ')).join('\n');
}
/* 학생명부: 표에서 이름을 누르면 오른쪽에 그 학생 카드 (예전 '학생별' 화면은 여기로 합쳐져요) */
const RC = {open:false};
function rosSplitSetup(){
  const pr = $('#p-roster'); if (!pr || pr.dataset.split) return; pr.dataset.split = '1';
  const left = document.createElement('div'); left.className = 'ros-left';
  while (pr.firstChild) left.appendChild(pr.firstChild);
  const right = document.createElement('div'); right.className = 'ros-right';
  right.appendChild($('#p-stu'));
  pr.append(left, right);
}
function rosOpenCard(no){ S.selStu = no; S.stuCat = 'all'; RC.open = true; if (S.meTab !== 'roster') go('me-roster'); else renderMe();
  setTimeout(() => { const rr = $('#p-roster .ros-right'); if (rr && window.innerWidth < 1200) rr.scrollIntoView({block:'start', behavior:'smooth'}); }, 50); }
const stuShown = () => S.space === 'me' && S.meTab === 'roster' && RC.open && S.selStu != null;
function renderMe(){ mgHost();
  if (isJD() && (S.meTab === 'jday' || S.meTab === 'jles')) S.meTab = JV.v === 'detail' ? 'jles' : 'jday';
  if (S.meTab === 'stu' && !isJD()){ S.meTab = 'roster'; RC.open = S.selStu != null; }
  rosSplitSetup();
  $$('.jv-seg [data-jv]').forEach(b => b.setAttribute('aria-pressed', b.dataset.jv === JV.v));
  renderHeader();
  $('#me-off').hidden = S.privateOk || !S.privateOffMsg;
  $('#me-on').hidden = !S.privateOk && !!S.privateOffMsg;
  if (S.privateOffMsg) $('#me-off-text').textContent = S.privateOffMsg;
  $$('#me-tabs button').forEach(b => { b.setAttribute('aria-selected', b.dataset.tab === S.meTab); const m = MPAGES.find(x => x[2] === b.dataset.tab); if (m){ if (!b.dataset.def) b.dataset.def = b.textContent; b.textContent = (S.profile.pageNames || {})[m[0]] || b.dataset.def; } });
  ['day', 'plan', 'todo', 'stu', 'cns', 'att', 'sheet', 'tt', 'budget', 'roster', 'mops', 'jday', 'jtt', 'jles', 'jprog', 'jcls', 'eval', 'ctab'].forEach(t => { $('#p-' + t).hidden = S.meTab !== t; });
  $('#p-stu').hidden = !stuShown(); $('#p-roster').classList.toggle('split', stuShown());
  placeStuCol();
  $('#me-top').hidden = S.meTab !== 'day';
  renderToday(); renderNotes(); renderCats(); renderJPreview(); renderStage('j'); renderStage('cns'); renderStage('stu');
  ({day:renderDayBoard, plan:renderPlanPage, todo:renderTodo, stu:renderStu, cns:renderCns, att:renderAtt, sheet:renderSheet, tt:renderTT, budget:() => BUD.m && BUD.m.render(), roster:() => { renderRoster(); if (stuShown()) renderStu(); }, mops:() => renderOps(OPM), jday:renderJDay, jtt:renderJTT, jles:renderJLes, jprog:renderJProg, jcls:renderJCls, eval:renderEval, ctab:() => { placeTabCard(); renderTabPage(); }})[S.meTab]();
}
function renderAll(){ renderGrade(); if (S.space === 'me') renderMe(); fitGrade(); }
/* 학년 공간 첫 화면: 남은 화면 높이에 딱 맞춰요 (위쪽 높이가 바뀌어도 전체 스크롤이 안 생기게) */
function fitGrade(){
  const g = $('#v-grade'); if (!g) return;
  if (!(S.space === 'grade' && document.body.dataset.page === 'main' && innerWidth >= 1200)){ if (g.style.getPropertyValue('--gh')) g.style.removeProperty('--gh'); return; }
  const top = g.getBoundingClientRect().top + scrollY, mb = parseFloat(getComputedStyle($('main.wrap') || document.body).paddingBottom) || 12;
  const v = Math.max(560, Math.floor(innerHeight - top - mb - 2)) + 'px';
  if (g.style.getPropertyValue('--gh') !== v) g.style.setProperty('--gh', v);
}
let fitRaf = 0;
const fitSoon = () => { if (fitRaf) return; fitRaf = requestAnimationFrame(() => { fitRaf = 0; fitGrade(); }); };
addEventListener('resize', fitSoon);
try { const ro = new ResizeObserver(fitSoon); ['.today-hero', '.space-intro', '.top', '.banner'].forEach(q => $$(q).forEach(el => ro.observe(el))); } catch (e){}

/* ---------- data ---------- */
const docs = snap => snap.docs.map(d => Object.assign({id:d.id}, d.data()));
/* 처음 열 때 기록을 받는 동안 위쪽 가운데에 "불러오는 중" 알림 */
let loadPillT = 0;
function loadPill(){
  let el = document.getElementById('load-pill');
  if (!el){ el = document.createElement('div'); el.id = 'load-pill'; el.setAttribute('role', 'status'); el.innerHTML = '<span class="lp-spin" aria-hidden="true"></span><span>기록을 불러오는 중이에요… 잠시만 기다려 주세요</span>'; el.hidden = true; document.body.appendChild(el); }
  clearTimeout(loadPillT);
  if (S.pending.size) loadPillT = setTimeout(() => { el.hidden = !S.pending.size; }, 400);
  else el.hidden = true;
}
function listen(ref, key, onData){
  S.pending.add(key); loadPill();
  S.reg = S.reg || {}; S.liveSnap = S.liveSnap || {};
  S.reg[key] = onData;
  return ref.onSnapshot(snap => {
    if (!snap.metadata.fromCache){ S.pending.delete(key); loadPill(); if (!S.pending.size) banner(''); }
    S.liveSnap[key] = snap;
    if (S.arc && ARC_KEYS[key]) return;
    onData(snap);
  }, e => {
    S.pending.delete(key); loadPill();
    if (e && e.code === 'revoked') banner('접근 권한이 바뀌어 더 이상 불러올 수 없어요.');
    else banner('일부 기록을 불러오지 못했어요. 페이지를 다시 열어 주세요.');
  });
}
const PROFILE = () => `data/users/${S.uid}/profile`;
const SHEET = () => `data/users/${S.uid}/sheet`;
const NOTES = () => `data/users/${S.uid}/notes`;
function listenDay(){
  if (!S.db || !S.uid) return;
  if (S.unsubDay) S.unsubDay();
  const k = S.jDate; S.day = {};
  S.unsubDay = S.db.doc(DAYPATH(k)).onSnapshot(snap => {
    if (k !== S.jDate || busy(DAYPATH(k))) return;
    S.day = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {};
    if ((S.day.plan || []).some(x => x && x.m)){ /* 예전 아침 안내 메모 → 준비물·메모 칸으로 합치기 */
      S.day.plan = S.day.plan.map(x => { if (!x || !x.m) return x; const y = Object.assign({}, x); y.p = [y.p, y.m].filter(Boolean).join(', '); delete y.m; return y; });
      if (S.uid) saveDay();
    }
    try { renderRoutine(); } catch (e){}
    if (S.space === 'me' && S.meTab === 'day') renderDayBoard();
    if (S.space === 'me' && S.meTab === 'plan') renderPlanPage();
    if (S.space === 'me' && S.meTab === 'jday') renderJDay();
    if (S.space === 'me' && S.meTab === 'jles') renderJLes(true);
  }, () => {});
}
function listenDaily(){
  if (S.unsubDaily) S.unsubDaily();
  S.daily = null; S.dailyDirty = false; S.dailyImgs = []; S.dailyDrops = [];
  const k = S.selDate;
  S.unsubDaily = S.db.doc('daily/' + k).onSnapshot(snap => {
    if (k !== S.selDate) return;
    S.daily = snap.exists ? snap.data() : null;
    if (busy('daily/' + k)) return;
    renderDay(); resolveNames();
  }, () => {});
}
function startListening(){
  const db = S.db;
  listen(db.doc('grade/settings'), 'settings', snap => { if (snap.exists){ S.settings = Object.assign({gradeName:'3학년', classCount:4, lunchAfter:3}, snap.data()); try { localStorage.setItem('gyomu.gradeName', S.settings.gradeName || ''); } catch (e){} } renderHeader(); renderPageHead(); renderMeal(); renderRoutine(); if (S.space === 'me') renderMe(); else if (S.page === 'budget') BUD.g.render(); else if (S.page === 'roster') ROS.g.render(); });
  listen(db.collection('events'), 'events', snap => { S.events = docs(snap); renderGradeToday(); renderCal(); renderDay(); renderTasks(); if (S.space === 'me') renderToday(); gcalSoon(); });
  listen(db.collection('tasks'), 'tasks', snap => { S.tasks = docs(snap); gcalSoon(); renderGradeToday(); renderCal(); renderDay(); renderTasks(); if (S.space === 'me'){ renderToday(); if (S.meTab === 'todo') renderTodo(); if (S.meTab === 'jday') renderJDay(); } });
  db.doc('daily/' + ymd(today())).onSnapshot(snap => { S.dailyToday = snap.exists ? snap.data() : null; renderGradeToday(); resolveNames(); }, () => {});
  listen(db.collection('notices'), 'notices', snap => { S.notices = docs(snap); renderNotices(); resolveNames(); });
  listen(db.collection('links'), 'links', snap => { S.links = docs(snap); renderLinks(); });
  listen(db.collection('lessons'), 'lessons', snap => { S.lessons = docs(snap); renderLessons(); renderCal(); if (S.space === 'me') renderToday(); });
  listen(db.doc('grade/jdtt'), 'jdtt', snap => { LS.jd = snap.exists ? ((snap.data() || {}).map || {}) : {}; renderLessons(); });
  listen(db.collection('ops'), 'ops', snap => { S.ops = docs(snap); if (S.page === 'ops') renderOps(); });
  listen(db.collection('phrases'), 'phrases', snap => { S.phG = docs(snap); if (S.page === 'ops') renderPhrases(); });
  listen(db.doc('grade/units'), 'gunits', snap => { if (busy('grade/units')) return; S.gunits = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {}; renderLinks(); });
  listen(db.doc('grade/memo'), 'gmemo', snap => { S.gmemo = snap.exists ? snap.data() : {}; renderGMemo(); });
  listen(db.collection('budget'), 'budget', snap => { S.budG = docs(snap); if (S.page === 'budget' && S.space === 'grade') BUD.g.render(); if (S.space === 'me' && S.meTab === 'budget') BUD.m.render(); });
  listen(db.collection('surveys'), 'surveys', snap => { S.surveys = docs(snap); renderSurvey(); svBadges(); });
  listen(db.collection('surveyv'), 'surveyv', snap => { S.surveyv = docs(snap); renderSurvey(); svBadges(); });
  listen(db.doc('grade/banpy'), 'banpy', snap => { if (!busy('grade/banpy')) S.banpy = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {}; renderBanpy(); });
  listen(db.collection('roster'), 'roster', snap => {
    const m = {}; docs(snap).forEach(d => { m[d.id] = d; });
    Object.keys(S.rosG || {}).forEach(k => { if (busy('roster/' + k)) m[k] = S.rosG[k]; });
    S.rosG = m;
    if (S.profileLoaded) rosterAutoSync('grade');
    if (S.page === 'roster' && S.space === 'grade') ROS.g.render();
    if (S.space === 'me' && S.meTab === 'roster') ROS.m.render();
    renderSurvey(); renderBanpy();
  });
  listen(db.collection('tabs'), 'tabs', snap => { S.tabs = docs(snap); renderStrip(); renderTabList(); renderTabPage(); });
  if (S.page === 'tab') listenRows();
  listenDaily();
  startPrivate();
  setTimeout(() => { if (S.pending.size) banner('기록을 불러오는 데 시간이 걸리고 있어요. 인터넷 연결을 확인해 주세요.'); }, 10000);
}
/* 나의 공간 기록 받기 (계정을 늦게 알게 돼도 다시 부를 수 있어요) */
function startPrivate(){
  if (!S.uid || S.privStarted) return;
  S.privStarted = true;
  const db = S.db;
    listen(db.doc(PROFILE()), 'profile', snap => {
      if (busy(PROFILE())) return;
      const wasJD = isJD();
      S.profile = Object.assign({myClass:'', roster:[]}, snap.exists ? snap.data() : {});
      if (S.pendRoute){ const pr = S.pendRoute; S.pendRoute = null; S.pendDone = true; try { history.replaceState(null, '', '#' + pr); } catch (e){} applyRoute(pr); }
      else if (wasJD !== isJD() && S.space === 'me'){ applyRoute(S.route); }
      if (!snap.metadata.fromCache){ S.profileLoaded = true; setTimeout(maybeShowNews, 600); }
      renderHeader(); renderTasks(); if (S.space === 'me') renderMe();
    });
    listen(db.doc(ROUTINE()), 'routine', snap => {
      if (busy(ROUTINE())) return;
      S.routine = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {items:[], done:{}};
      if (!Array.isArray(S.routine.items)) S.routine.items = []; if (!S.routine.done) S.routine.done = {}; if (!S.routine.extra) S.routine.extra = {};
      renderRoutine();
    });
    if (GAS) listen(db.doc(GCALP()), 'gcal', snap => {
      if (busy(GCALP())) return;
      const first = !S.gcal;
      S.gcal = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {target:'app', show:false, sent:{}};
      if (!S.gcal.sent) S.gcal.sent = {};
      if (first){ loadGEvents(); gcalSoon(); }
    });
    listen(db.doc(STUNOTES()), 'stunotes', snap => {
      if (busy(STUNOTES())) return;
      S.stuNotes = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {hb:{}};
      if (!S.stuNotes.hb) S.stuNotes.hb = {};
      if (stuShown() && !(document.activeElement && document.activeElement.id === 'stu-hb')) renderStu();
    });
    listen(db.doc(EVP()), 'evalplan', snap => {
      if (busy(EVP())) return;
      S.ev = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {imgs:[]}; if (!Array.isArray(S.ev.imgs)) S.ev.imgs = []; if (!Array.isArray(S.ev.items)) S.ev.items = [];
      S.evLoaded = true; migSheetToEval();
      if (S.space === 'me' && S.meTab === 'eval' && !(document.activeElement && document.activeElement.closest('#ev-form'))) renderEval();
    });
    listen(db.doc(JDP()), 'jd', snap => {
      if (busy(JDP())) return;
      S.jd = jdNorm(snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {});
      renderHeader();
      if (S.space === 'me' && S.meTab === 'jtt' && !(document.activeElement && document.activeElement.closest('#p-jtt'))) renderJTT();
      if (S.space === 'me' && S.meTab === 'jday') renderJDay();
    });
    listen(db.doc(JLP()), 'jdles', snap => {
      if (busy(JLP())) return;
      S.jl = jlNorm(snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {});
      const ae = document.activeElement;
      if (S.space === 'me' && S.meTab === 'jles' && !(ae && ae.closest('#jl-add'))) renderJProg();
      if (S.space === 'me' && S.meTab === 'jles' && !(ae && ae.closest('#jl-rows'))) renderJLes(true);
      if (S.space === 'me' && S.meTab === 'jprog') renderJProg();
      if (S.space === 'me' && S.meTab === 'jday') renderJDay();
    });
    listen(db.doc(JCP()), 'jdcls', snap => {
      if (busy(JCP())) return;
      S.jc = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {};
      if (!S.jc.c) S.jc.c = {};
      if (S.space === 'me' && S.meTab === 'jcls' && !(document.activeElement && document.activeElement.closest('#jc-main'))) renderJCls();
    });
    listen(db.doc(PROFILE()).collection('phrases'), 'mphrases', snap => { S.phM = docs(snap); if (S.page === 'ops') renderPhrases(); });
    listen(db.doc(PROFILE()).collection('ops'), 'mops', snap => { S.mops = docs(snap); if (S.space === 'me' && S.meTab === 'mops') renderOps(OPM); });
    listen(db.doc(PROFILE()).collection('tabs'), 'mtabs', snap => { S.mtabs = docs(snap); renderStrip(); if (inTabView() && S.tabMine) renderTabPage(); });
    listen(db.doc(PROFILE()).collection('budget'), 'mbudget', snap => { S.budM = docs(snap); if (S.space === 'me' && S.meTab === 'budget') BUD.m.render(); });
    listen(db.doc(PROFILE()).collection('journal'), 'journal', snap => { S.journal = docs(snap); if (S.space === 'me') renderMe(); renderRoutine(); gcalSoon(); attTidySoon(); });
    listen(db.doc(NOTES()), 'notes', snap => {
      if (busy(NOTES())) return;
      S.notes = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {items:[]};
      if (!Array.isArray(S.notes.items)) S.notes.items = [];
      if (!Array.isArray(S.notes.done)) S.notes.done = [];
      if (S.space === 'me') renderNotes();
    });
    listenDay();
    listen(db.doc(TTPLAN()), 'ttplan', snap => {
      if (busy(TTPLAN())) return;
      S.ttplan = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {terms:[]};
      if (!Array.isArray(S.ttplan.terms)) S.ttplan.terms = [];
      buildTtIdx(); renderPageHead();
      if (S.space === 'me' && !(document.activeElement && document.activeElement.closest('#p-tt'))) renderMe();
    });
    listen(db.doc(SHEET()), 'sheet', snap => {
      if (busy(SHEET())) return;
      S.sheet = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {items:[], values:{}};
      if (!S.sheet.items) S.sheet.items = []; if (!S.sheet.values) S.sheet.values = {};
      S.sheetLoaded = true; migSheetToEval();
      if (S.space === 'me' && S.meTab === 'day') renderDayBoard();
      if (S.space === 'me' && S.meTab === 'sheet' && !(document.activeElement && document.activeElement.closest('#sheet'))) renderSheet();
    });
}
async function boot(){
  if (window.__GAS_MODE) document.body.classList.add('gas');
  renderAll();
  const C = window.claude;
  if (!C || !C.use){ banner(window.__GAS_PREVIEW ? '미리보기 화면이라 기록이 비어 있어요. 구글 Apps Script에 설치한 뒤 웹 앱 주소로 열면 기록이 보여요.' : '이 페이지는 claude.ai에서 열어야 기록을 불러오고 저장할 수 있어요.'); return; }
  const [db, user, dl] = await Promise.all([C.use('db'), C.use('user'), C.use('downloads')]);
  S.db = db; S.user = user; S.dl = dl;
  try { S.assets = await C.use('assets'); } catch (e){ S.assets = null; }
  if (!db){
    banner('로그인한 상태로 열어야 기록을 불러오고 저장할 수 있어요.');
    S.canWrite = false; document.body.classList.add('ro');
    S.privateOffMsg = '로그인한 상태로 열면 나만 보는 학급일지를 쓸 수 있어요.'; renderAll(); return;
  }
  if (user){
    S.uid = await user.id();
    S.isOwner = await user.isOwner();
    const cw = await user.can('data.write');
    if (cw === false){ S.canWrite = false; document.body.classList.add('ro'); renderStrip(); if (window.__gasNoGrade) gradePickSoon(); else banner('학년 공간은 읽기만 할 수 있어요. 함께 고치려면 만든 선생님께 편집자로 초대해 달라고 해 주세요.'); }
  }
  if (S.uid) S.privateOk = true;
  else S.privateOffMsg = '이 화면에서는 나의 공간을 쓸 수 없어요. 초대받은 계정으로 로그인해서 열어 주세요.';
  startListening(); renderAll();
  if (!S.uid) setTimeout(maybeShowNews, 1200);
  setTimeout(() => { if (!newsChecked){ S.profileLoaded = true; maybeShowNews(); } }, 12000);
}

/* ---------- actions ---------- */
async function addEvent(p){
  try { const d0 = p.date || S.selDate; const ref = await S.db.collection('events').add({date:d0, end:p.end && p.end > d0 ? p.end : null, time:p.time || null, title:p.text, who:p.who || '전체', kind:S.gaKind && S.gaKind !== 'auto' ? S.gaKind : guessKind(p.text), createdBy:S.uid, createdAt:Date.now()}); if (ref && ref.id) setTimeout(() => addAfter('ev:' + ref.id, '#cal-also-g'), 300); }
  catch (e){ wErr(e, true); return false; }
  return true;
}
async function addTask(p){
  const kind = p.kind || guessKind(p.text);
  try { await S.db.collection('tasks').add({title:p.text, due:p.end || p.date, who:p.who || '전체', repeat:p.repeat, every:p.every || null, eom:!!p.eom, prio:p.prio || '보통', kind, done:false, note:'', createdBy:S.uid, createdAt:Date.now()}); }
  catch (e){ wErr(e, true); return false; }
  return true;
}
function arm(key){
  if (S.armed === key) return true;
  S.armed = key; renderAll(); renderTabPage();
  clearTimeout(arm.t); arm.t = setTimeout(() => { S.armed = null; renderAll(); renderTabPage(); }, 4000);
  return false;
}
function saveProfile(){ queueSet(PROFILE(), () => ({motto:S.profile.motto || '', myClass:S.profile.myClass || '', roster:S.profile.roster || [], rosterExtra:S.profile.rosterExtra || [], rosterSync:!!S.profile.rosterSync, tabPrefs:S.profile.tabPrefs || {}, seenVersion:S.profile.seenVersion || '', timetable:S.profile.timetable || {}, pageNames:S.profile.pageNames || {}, role:S.profile.role || '', updatedAt:Date.now()}), false); }
function saveNotes(){ queueSet(NOTES(), () => ({items:S.notes.items, done:S.notes.done || []}), false); }
function saveSheet(){ queueSet(SHEET(), () => S.sheet, false); }
function openDlg(id){ $(id).hidden = false; const f = $(id).querySelector('input,select,textarea'); if (f) f.focus(); }
function closeDlgs(){ $$('.overlay').forEach(o => { o.hidden = true; }); S.armed = null; }

document.addEventListener('click', async ev => {
  if (ev.target.closest('#lightbox')){ $('#lightbox').hidden = true; return; }
  const timg = ev.target.closest('.thumb img'); if (timg && !timg.closest('.gm-imgs')){ openLightbox(timg.getAttribute('src')); return; }
  const rmb = ev.target.closest('[data-rmimg]'); if (rmb){ await removeImg(rmb.dataset.rmimg, +rmb.dataset.i); return; }
  const pk = ev.target.closest('[data-pick]'); if (pk){ pickImages(pk.dataset.pick); return; }
  const ic = ev.target.closest('.imgcell'); if (ic && S.canWrite){ pickImages(`cell:${ic.dataset.row}:${ic.dataset.col}`); return; }
  const sw = ev.target.closest('.switch button'); if (sw){ go(sw.dataset.space === 'me' ? 'me' : 'grade'); return; }
  const tpl = ev.target.closest('[data-tpl]'); if (tpl){ S.newTpl = tpl.dataset.tpl; renderTplPicker(); return; }
  const colx = ev.target.closest('[data-colx]'); if (colx){ syncEditCols(); const c = S.editCols[+colx.dataset.colx]; c.hidden = !c.hidden; renderEditCols(); return; }
  const cell = ev.target.closest('.cell'); if (cell){ S.dayOpen = true; S.selDate = cell.dataset.date; renderCal(); listenDaily(); renderDay(); renderGaPreview(); if (S.page === 'main' && innerWidth >= 1200 && S.canWrite) setTimeout(() => { const gi = $('#ga-input'); if (gi) gi.focus({preventScroll:true}); }, 0); return; }
  if (ev.target.closest('[data-close]')){ closeDlgs(); return; }
  const hl = ev.target.closest('[data-hold-link]'); if (hl){ S.taskFilter = 'hold'; $$('#task-filter button').forEach(b => b.setAttribute('aria-pressed', b.dataset.f === 'hold')); setTimeout(renderTasks, 0); }
  const tf = ev.target.closest('#task-filter button'); if (tf){ S.taskFilter = tf.dataset.f; $$('#task-filter button').forEach(b => b.setAttribute('aria-pressed', b === tf)); renderTasks(); return; }
  const tab = ev.target.closest('#me-tabs button'); if (tab){ go(MPAGES.find(x => x[2] === tab.dataset.tab)[0]); return; }
  const cat = ev.target.closest('#j-cats button'); if (cat){ S.jForced = S.jForced === cat.dataset.cat ? null : cat.dataset.cat; renderCats(); renderJPreview(); $('#j-input').focus(); return; }
  const stu = ev.target.closest('#stu-grid button'); if (stu){ S.selStu = +stu.dataset.stu; S.stuCat = 'all'; renderStu(); return; }
  const cb = ev.target.closest('[data-cal]'); if (cb){ cb.disabled = true; gcalToggle(cb.dataset.cal).finally(() => { cb.disabled = false; gCalSlot(); }); return; }
  const os = ev.target.closest('[data-open-stu]'); if (os){ rosOpenCard(+os.dataset.openStu); return; }
  const sc = ev.target.closest('[data-stu-cat]'); if (sc){ S.stuCat = sc.dataset.stuCat; renderStu(); return; }
  const sn = ev.target.closest('[data-stu-nav]'); if (sn){ const ro = S.profile.roster || []; const i = ro.findIndex(r => r.no === S.selStu); const nx = ro[(i + (+sn.dataset.stuNav) + ro.length) % ro.length]; if (nx){ S.selStu = nx.no; renderStu(); } return; }
  if (ev.target.closest('#stu-print')){ printStudent(S.selStu); return; }
  if (ev.target.closest('#hb-draft')){
    const no = S.selStu; const ta = $('#stu-hb'); if (!ta) return;
    const add = S.journal.filter(e => e.cat === '행발' && (e.students || []).includes(no)).sort((a, b) => (a.date || '') < (b.date || '') ? -1 : 1).map(e => e.text.trim()).filter(t => t && !ta.value.includes(t));
    if (!add.length){ toast('새로 붙일 행발 기록이 없어요.'); return; }
    ta.value = (ta.value.trim() ? ta.value.trim() + '\n' : '') + add.join('\n'); ta.dispatchEvent(new Event('input', {bubbles:true})); ta.focus(); toast(`${add.length}개를 초안에 붙였어요. 다듬어 주세요.`); return;
  }
  if (ev.target.closest('#relink-go')){ relinkNames(); return; }
  const ttt = ev.target.closest('[data-ttterm]'); if (ttt){ S.ttTerm = ttt.dataset.ttterm; renderTTOverview(); return; }
  const tds = ev.target.closest('#td-src button'); if (tds){ S.tdSrc = tds.dataset.src; renderTodo(); return; }
  const cf = ev.target.closest('#cns-filter button'); if (cf){ S.cnsF = cf.dataset.c; renderCns(); return; }
  const tt = ev.target.closest('#tool-tabs button'); if (tt){ showTool(tt.dataset.tool); return; }
  const pm = ev.target.closest('[data-min]'); if (pm){ timerSet(+pm.dataset.min * 60); return; }
  const a = ev.target.closest('[data-act]'); if (!a) return;
  const id = a.dataset.id, act = a.dataset.act;
  if (act === 'task-toggle'){
    const t = S.tasks.find(x => x.id === id); if (!t) return;
    try { await S.db.doc('tasks/' + id).update({done:!t.done, doneAt:!t.done ? Date.now() : null}); if (!t.done) spawnNext('task', t); } catch (e){ wErr(e, true); }
  } else if (act === 'event-done'){
    const e = S.events.find(x => x.id === id); if (!e) return;
    try { await S.db.doc('events/' + id).update({done:!e.done, doneAt:!e.done ? Date.now() : null}); toast(e.done ? '다시 남은 제출로 돌렸어요.' : '제출 끝! 달력에도 줄이 그어져요.'); } catch (er){ wErr(er, true); }
  } else if (act === 'task-hold'){
    const t = S.tasks.find(x => x.id === id); if (!t) return;
    try { await S.db.doc('tasks/' + id).update({hold:!t.hold, holdAt:!t.hold ? Date.now() : null}); toast(t.hold ? '다시 할 일로 돌렸어요.' : '보류로 빼 두었어요. 할 일 → "보류"에서 다시 꺼낼 수 있어요.'); } catch (e){ wErr(e, true); }
  } else if (act === 'me-hold'){
    const e0 = S.journal.find(x => x.id === id); if (!e0) return;
    try { await S.db.doc(PROFILE()).collection('journal').doc(id).update({hold:!e0.hold}); toast(e0.hold ? '다시 할 일로 돌렸어요.' : '보류로 빼 두었어요.'); } catch (er){ wErr(er, false); }
  } else if (act === 'task-defer'){
    const t = S.tasks.find(x => x.id === id); if (!t) return;
    const base = t.due && t.due >= ymd(today()) ? fromYmd(t.due) : today();
    const nd = ymd(addDays(base, 7));
    try { await S.db.doc('tasks/' + id).update({due:nd, deferred:(t.deferred || 0) + 1}); toast(`${fmtMD(nd)}로 미뤘어요.`); } catch (e){ wErr(e, true); }
  } else if (act === 'task-edit'){
    const t = S.tasks.find(x => x.id === id); if (!t) return;
    S.editTask = id; S.armed = null;
    $('#t-title').value = t.title || ''; $('#t-due').value = t.due || ''; $('#t-who').innerHTML = classOptions(t.who || '전체');
    $('#t-repeat').checked = !!t.repeat; $('#t-note').value = t.note || ''; $('#t-every').value = t.every === 'm' && t.eom ? 'me' : (t.every || '');
    $('#t-del').textContent = '삭제'; $('#t-del').classList.remove('armed');
    $$('#t-form input,#t-form select,#t-form textarea').forEach(el => { el.disabled = !S.canWrite; });
    openDlg('#dlg-task');
  } else if (act === 'event-edit'){
    const e = S.events.find(x => x.id === id); if (!e || !S.canWrite) return;
    S.editEvent = id;
    $('#g-title').value = e.title || ''; $('#g-date').value = e.date || ''; $('#g-time').value = e.time || ''; $('#g-end').value = e.end || '';
    $('#g-who').innerHTML = classOptions(e.who || '전체');
    $('#g-kind').innerHTML = EV_KINDS.map(([k, n]) => `<option value="${k}" ${evKind(e) === k ? 'selected' : ''}>${n}</option>`).join('');
    $('#g-del').textContent = '삭제'; $('#g-del').classList.remove('armed');
    gCalSlot();
    openDlg('#dlg-event'); setTimeout(() => $('#g-title').focus(), 30);
  } else if (act === 'event-del'){
    if (arm('event:' + id)){ S.armed = null; try { await S.db.doc('events/' + id).delete(); toast('일정을 지웠어요.'); } catch (e){ wErr(e, true); } }
  } else if (act === 'notice-del'){
    if (arm('notice:' + id)){ S.armed = null; const n = S.notices.find(x => x.id === id); try { await S.db.doc('notices/' + id).delete(); toast('공지를 지웠어요.'); (n && n.imgs || []).forEach(dropImage); } catch (e){ wErr(e, true); } }
  } else if (act === 'notice-done'){
    const n = S.notices.find(x => x.id === id); if (!n) return;
    try { await S.db.doc('notices/' + id).update({done:!n.done, doneAt:n.done ? 0 : Date.now()}); toast(n.done ? '진행 중인 공지로 되돌렸어요.' : '끝난 공지로 옮겼어요. 첫 화면에는 안 보여요.'); } catch (e){ wErr(e, true); }
  } else if (act === 'notice-pin'){
    const n = S.notices.find(x => x.id === id); if (!n) return;
    try { await S.db.doc('notices/' + id).update({pinned:!n.pinned}); } catch (e){ wErr(e, true); }
  } else if (act === 'link-del'){
    if (arm('link:' + id)){ S.armed = null; const gone = S.links.find(x => x.id === id); try { await S.db.doc('links/' + id).delete(); if (gone){ (gone.imgs || []).forEach(dropImage); (gone.files || []).forEach(lkDropFile); } closeLkPop(); } catch (e){ wErr(e, true); } }
  } else if (act === 'entry-toggle'){
    const e = S.journal.find(x => x.id === id); if (!e) return;
    try { await S.db.doc(PROFILE()).collection('journal').doc(id).update({done:!e.done}); if (!e.done) spawnNext('entry', e); } catch (er){ wErr(er, false); }
  } else if (act === 'entry-edit'){
    const e = S.journal.find(x => x.id === id); if (!e) return;
    S.editEntry = id; S.armed = null;
    $('#e-date').value = e.date || ''; $('#e-time').value = e.time || ''; $('#e-end').value = e.end || '';
    $('#e-cat').innerHTML = CATS.map(c => `<option ${c === e.cat ? 'selected' : ''}>${c}</option>`).join('');
    $('#e-stu').value = (e.students || []).join(', '); $('#e-text').value = e.text || '';
    S.editImgs = (e.imgs || []).slice(); S.editDrops = []; renderEditThumbs();
    $('#e-del').textContent = '삭제'; $('#e-del').classList.remove('armed');
    openDlg('#dlg-entry');
  } else if (act === 'tick'){
    const it = a.dataset.item, no = a.dataset.no;
    S.sheet.values[it] = S.sheet.values[it] || {};
    if (S.sheet.values[it][no] === true) delete S.sheet.values[it][no]; else S.sheet.values[it][no] = true;
    renderSheet(); saveSheet();
  } else if (act === 'tt-make'){
    if (!S.uid) return; ensureWeek(S.ttMon); saveTtplan(); renderTTWeek(); renderTTOverview();
  } else if (act === 'mcal-prev' || act === 'mcal-next'){
    S.ttCal = new Date(S.ttCal.getFullYear(), S.ttCal.getMonth() + (act === 'mcal-next' ? 1 : -1), 1); renderTTNav();
  } else if (act === 'mcal-day'){
    const m0 = S.ttCal; goTTWeek(mondayOf(a.dataset.date)); S.ttCal = m0; renderTTNav();
  } else if (act === 'tt-goweek'){
    goTTWeek(a.dataset.mon);
    $('#tt-week-label').scrollIntoView({block:'start', behavior:'smooth'});
  } else if (act === 'tt-off'){
    const w = weekAt(S.ttMon); if (!w || !S.uid) return;
    const d = w.days[+a.dataset.i];
    if (d.off){ delete d.off; d.s = d.s && d.s.length ? d.s : ['', '', '', '', '', '']; }
    else d.off = HOLIDAYS[ymd(addDays(fromYmd(S.ttMon), +a.dataset.i))] || '휴업일';
    saveTtplan(); renderTTWeek(); renderTTOverview();
  } else if (act === 'acct'){
    closeDlgs(); openAcct();
  } else if (act === 'grade-pick'){
    openGradePick();
  } else if (act === 'late-today' || act === 'late-done'){
    if (act === 'late-done' && !twoStep(a, '정말 모두 끝냄?')) return;
    bulkLate(act === 'late-today' ? 'today' : 'done');
  } else if (act === 'board-me'){
    openBoard(S.jDate || ymd(today()));
  } else if (act === 'board-grade'){
    openBoard(S.page === 'daily' || S.page === 'calendar' ? S.selDate : ymd(today()));
  } else if (act === 'extract'){
    EX.to = a.dataset.to || 'event'; EX.items = []; renderExtract(); $('#ex-info').textContent = ''; openDlg('#dlg-extract');
  } else if (act === 'att-cell'){
    if (!S.uid){ toast('로그인한 상태로 열어야 적을 수 있어요.'); return; }
    openAttCell(+a.dataset.no, a.dataset.date);
  } else if (act === 'led-csv'){
    const m = attMonthStart(), all = $('#led-all').checked;
    save(`${a.dataset.led === 'abs' ? '결석신고서관리대장' : '교외체험학습대장'}_${all ? schoolYearOf(m).label : m.getFullYear() + '-' + pad(m.getMonth() + 1)}.csv`, csv(ledgerCsv(a.dataset.led)));
  } else if (act === 'led-print'){
    printLedger(a.dataset.led);
  } else if (act === 'led-move'){
    const trip = a.dataset.trip === '1';
    try { await S.db.doc(PROFILE()).collection('journal').doc(id).update({doc:{trip}}); toast(trip ? '교외체험학습 대장으로 옮겼어요.' : '결석신고서 대장으로 옮겼어요.'); } catch (er){ wErr(er, false); }
  } else if (act === 'led-form'){
    printAbsenceForm(a.dataset.id, +a.dataset.no);
  } else if (act === 'newtab'){
    openNewTab();
  } else if (act === 'tabarrange'){
    $('#dlg-tabs').hidden = false; renderTabArrange();
  } else if (act === 'cell-tick'){
    const r = S.rows.find(x => x.id === a.dataset.row); if (!r) return;
    const cur = (r.cells || {})[a.dataset.col];
    try { await S.db.doc(`${tabBase()}/${S.tabId}/rows/${a.dataset.row}`).update({cells:{[a.dataset.col]:!cur}}); } catch (er){ wErr(er, true); }
  } else if (act === 'row-del'){
    if (arm('row:' + id)){ S.armed = null; const r = S.rows.find(x => x.id === id); try { await S.db.doc(`${tabBase()}/${S.tabId}/rows/${id}`).delete(); Object.values((r && r.cells) || {}).forEach(v => { if (Array.isArray(v)) v.forEach(dropImage); }); } catch (er){ wErr(er, true); } }
    else renderTabPage();
  } else if (act === 'todo-toggle'){
    if (a.dataset.src === 'me'){ try { await S.db.doc(PROFILE()).collection('journal').doc(id).update({done:true}); toast('끝냈어요.'); spawnNext('entry', S.journal.find(x => x.id === id)); } catch (er){ wErr(er, false); } }
    else { try { await S.db.doc('tasks/' + id).update({done:true, doneAt:Date.now()}); toast('학년 할 일을 끝냈어요.'); spawnNext('task', S.tasks.find(x => x.id === id)); } catch (er){ wErr(er, true); } }
  } else if (act === 'todo-today'){
    try { await S.db.doc(PROFILE()).collection('journal').doc(id).update({date:ymd(today())}); } catch (er){ wErr(er, false); }
  } else if (act === 'att-fill'){
    const inp = $('#j-input'); const pre = a.dataset.no + '번 ';
    if (!inp.value.startsWith(pre)) inp.value = pre + inp.value.replace(/^\d{1,2}번\s*/, '');
    if (S.jDate !== ymd(today()) && !/\d{1,2}\s*[\/.]\s*\d{1,2}/.test(inp.value)) inp.value += `${fromYmd(S.jDate).getMonth()+1}/${fromYmd(S.jDate).getDate()} `;
    inp.focus(); inp.setSelectionRange(inp.value.length, inp.value.length); renderJPreview();
    inp.scrollIntoView({block:'center', behavior:'smooth'});
  } else if (act === 'day-check'){
    if (!S.uid) return;
    const it = dayChkItem(S.jDate, true), m = S.sheet.values[it.id] = Object.assign({}, S.sheet.values[it.id]), no = a.dataset.no;
    if (m[no] === true) delete m[no]; else m[no] = true;
    dayChkTidy(S.jDate); saveSheet(); renderDayBoard();
  } else if (act === 'note-del'){
    const gone = S.notes.items.find(n => n.id === id);
    S.notes.items = S.notes.items.filter(n => n.id !== id);
    if (gone){ S.notes.done = [Object.assign({}, gone, {doneAt:Date.now()})].concat(S.notes.done || []).slice(0, 300); }
    renderNotes(true); saveNotes(); toast('해결한 메모로 옮겼어요. 메모 칸 위 "해결한 메모"에서 볼 수 있어요.');
  } else if (act === 'note-back'){
    const n = (S.notes.done || []).find(x => x.id === id); if (!n) return;
    S.notes.done = S.notes.done.filter(x => x.id !== id);
    const b = Object.assign({}, n); delete b.doneAt; S.notes.items = [b].concat(S.notes.items || []);
    renderNotes(true); saveNotes(); toast('메모를 다시 붙였어요.');
  } else if (act === 'note-purge'){
    if (!arm('notedone:' + id)){ renderNotesDone(); return; }
    S.armed = null;
    const n = (S.notes.done || []).find(x => x.id === id);
    S.notes.done = (S.notes.done || []).filter(x => x.id !== id); renderNotesDone(); saveNotes(); toast('메모를 완전히 지웠어요.');
    (n && n.imgs || []).forEach(dropImage);
  } else if (act === 'item-del'){
    if (arm('item:' + id)){ S.armed = null; S.sheet.items = S.sheet.items.filter(x => x.id !== id); delete S.sheet.values[id]; renderSheet(); saveSheet(); }
    else renderSheet();
  }
});

$('#ga-event').onclick = () => { S.gaType = 'event'; setTimeout(renderKindPick, 0); $('#ga-event').setAttribute('aria-pressed', 'true'); $('#ga-task').setAttribute('aria-pressed', 'false'); $('#ga-input').placeholder = '예: 11/20 8:40 3학년 현장체험학습'; renderGaPreview(); $('#ga-input').focus(); };
$('#ga-task').onclick = () => { S.gaType = 'task'; setTimeout(renderKindPick, 0); $('#ga-task').setAttribute('aria-pressed', 'true'); $('#ga-event').setAttribute('aria-pressed', 'false'); $('#ga-input').placeholder = '예: 다음 주 금요일까지 동의서 수합 @2반 #매년'; renderGaPreview(); $('#ga-input').focus(); };
$('#ga-input').addEventListener('input', renderGaPreview);
$('#ga-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const v = $('#ga-input').value.trim(); if (!v || !S.db) return;
  const p = parseLine(v);
  if (!p.text){ toast('내용을 함께 적어 주세요.'); return; }
  S.gaType = gaTypeOf(v, p);
  if (S.gaType === 'task' && !p.date && S.selDate && S.selDate !== ymd(today())) p.date = S.selDate; /* 날짜를 골라 두고 적은 할 일은 그날이 마감 */
  const ok = S.gaType === 'event' ? await addEvent(p) : await addTask(Object.assign(p, S.gaKind && S.gaKind !== 'auto' ? {kind:S.gaKind} : {}));
  if (ok){
    $('#ga-input').value = ''; S.gaOverride = null; renderGaPreview();
    const d = p.date || (S.gaType === 'event' ? S.selDate : null);
    toast(S.gaType === 'event' ? `${fmtMD(d)}${p.end ? ' ~ ' + fmtMD(p.end) : ''} 일정에 넣었어요.` : '할 일에 넣었어요.');
    if (d){ const dd = fromYmd(d); if (dd.getMonth() !== S.month.getMonth() || dd.getFullYear() !== S.month.getFullYear()){ S.month = new Date(dd.getFullYear(), dd.getMonth(), 1); renderCal(); } }
  }
});
function renderTkPreview(){
  const v = $('#tk-input').value.trim();
  if (!v){ $('#tk-preview').textContent = '날짜를 적으면 마감일, "@2반"은 담당 반, "!높음"은 중요 표시로 들어가요.'; return; }
  const p = parseLine(v);
  $('#tk-preview').textContent = `마감 ${p.date ? fmtMD(p.date) : '없음'} · ${kindName(guessKind(p.text))} · 담당 ${p.who || '전체'}${p.prio === '높음' ? ' · 중요' : ''}${p.repeat ? ' · 매년 반복' : ''} · ${p.text || '(내용을 적어 주세요)'}`;
}
$('#tk-input').addEventListener('input', renderTkPreview);
$('#th-wk-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const v = $('#th-wk-input').value.trim(); if (!v || !S.db) return;
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  const p = parseLine(v); if (!p.text){ toast('할 일 내용을 적어 주세요.'); return; }
  if (!p.date) p.date = weekFri();
  if (await addTask(p)){ $('#th-wk-input').value = ''; toast(`${fmtMD(p.date)}까지 할 일로 넣었어요.`); }
});
$('#tk-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const v = $('#tk-input').value.trim(); if (!v || !S.db) return;
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  const p = parseLine(v);
  if (!p.text){ toast('할 일 내용을 적어 주세요.'); return; }
  if (await addTask(p)){ $('#tk-input').value = ''; renderTkPreview(); toast(p.date ? `${fmtMD(p.date)}까지 할 일로 넣었어요.` : '할 일에 넣었어요.'); }
});
renderTkPreview();
function calWeekShift(n){ const d = addDays(fromYmd(S.selDate), n); S.selDate = ymd(d); S.month = new Date(d.getFullYear(), d.getMonth(), 1); renderCal(); if (S.db) listenDaily(); renderDay(); }
$('#cal-prev').onclick = () => { if (S.calView === 'week') return calWeekShift(-7); S.month = new Date(S.month.getFullYear(), S.month.getMonth()-1, 1); renderCal(); };
$('#cal-next').onclick = () => { if (S.calView === 'week') return calWeekShift(7); S.month = new Date(S.month.getFullYear(), S.month.getMonth()+1, 1); renderCal(); };
document.addEventListener('change', async e => { const s0 = e.target.closest('[data-tk-kind]'); if (!s0) return; try { await S.db.doc('tasks/' + s0.dataset.tkKind).update({kind:s0.value}); } catch (er){ wErr(er, true); } });
$('#day-items').addEventListener('change', async e => { const s0 = e.target.closest('[data-ev-kind]'); if (!s0) return; try { await S.db.doc('events/' + s0.dataset.evKind).update({kind:s0.value}); } catch (er){ wErr(er, true); } });
$('#cal-view').addEventListener('click', e => { const b = e.target.closest('[data-v]'); if (!b) return; S.calView = b.dataset.v; try { localStorage.setItem('calView', S.calView); } catch (er){} renderCal(); });
try { S.calView = localStorage.getItem('calView') || 'month'; } catch (e){ S.calView = 'month'; }
$('#ga-preview').addEventListener('click', e => { const b = e.target.closest('[data-gatype]'); if (!b) return; S.gaOverride = S.gaType === 'task' ? 'event' : 'task'; renderGaPreview(); $('#ga-input').focus(); });
$('#ga-kind').addEventListener('click', e => { const b = e.target.closest('[data-kind]'); if (!b) return; S.gaKind = b.dataset.kind; renderKindPick(); renderGaPreview(); });
$('#cal-today').onclick = () => { const d = today(); S.month = new Date(d.getFullYear(), d.getMonth(), 1); S.selDate = ymd(d); renderCal(); if (S.db) listenDaily(); renderDay(); };

['#d-plan', '#d-notice'].forEach(s => $(s).addEventListener('input', () => { if (!S.dailyDirty){ S.dailyDirty = true; $('#d-meta').textContent = '저장하지 않은 내용이 있어요'; } }));
$('#d-save').onclick = () => {
  if (!S.db) return;
  const k = S.selDate, plan = $('#d-plan').value, notice = $('#d-notice').value;
  S.dailyDirty = false;
  const imgs = S.dailyImgs.slice(), drops = S.dailyDrops.splice(0);
  queueSet('daily/' + k, () => ({date:k, plan, notice, imgs, updatedBy:S.uid, updatedAt:Date.now()}), true);
  drops.forEach(dropImage);
  toast(`${fmtMD(k)} 일일계획·알림장을 저장했어요.`);
};
$('#d-big').onclick = async () => {
  $('#big-title').textContent = `${fmtLong(S.selDate)} 알림장`;
  $('#big-body').textContent = $('#d-notice').value || (S.dailyImgs.length ? '' : '아직 알림장이 비어 있어요.');
  $('#big-imgs').innerHTML = S.dailyImgs.map(r => `<img data-img="${esc(imgKey(r))}" ${imgUrl(r) ? `src="${esc(imgUrl(r))}"` : ''} alt="알림장 사진">`).join('');
  bigHost(); $('#big').hidden = false;
  S.bigMode = ''; $('#big-hint').textContent = '글을 눌러 고쳐 쓸 수 있어요 · 여기서 고친 내용은 저장되지 않아요';
};
$('#big-close').onclick = async () => { $('#big').hidden = true; try { if (document.fullscreenElement) await document.exitFullscreen(); } catch (e) {} };

$('#n-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const body = $('#n-body').value.trim();
  const title = $('#n-title').value.trim() || (body.split('\n').map(x => x.trim()).find(Boolean) || '').slice(0, 30) || (S.stage.notice.length ? '사진 공지' : '');
  if (!title){ toast('제목이나 내용을 적어 주세요.'); return; }
  const poll = mkPoll($('#n-poll').value, $('#n-multi').checked);
  if ($('#n-poll').value.trim() && !poll){ toast('투표는 고를 것을 두 줄 이상 적어 주세요.'); return; }
  const kind = $('#n-kind').value === 'auto' ? guessNk(title + ' ' + body) : $('#n-kind').value;
  try { await S.db.collection('notices').add(Object.assign({title, body, kind, imgs:S.stage.notice.slice(), pinned:$('#n-pin').checked, createdBy:S.uid, createdAt:Date.now()}, poll ? {poll} : {})); }
  catch (e){ wErr(e, true); return; }
  $('#n-poll').value = ''; $('#n-multi').checked = false; $('#n-pollbox').open = false;
  S.stage.notice = []; renderStage('notice');
  $('#n-title').value = ''; $('#n-body').value = ''; $('#n-pin').checked = false; $('#n-details').open = false; toast('공지를 올렸어요.');
});
$('#l-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const subj = $('#l-subj').value || guessSubj($('#l-title').value + ' ' + $('#l-url').value);
  const ok = await lkAddText($('#l-title'), $('#l-url'), subj, ''); if (ok === true) toast('자료를 넣었어요.');
});

$('#t-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const id = S.editTask; if (!id || !S.canWrite) return;
  const title = $('#t-title').value.trim(); if (!title){ toast('할 일을 적어 주세요.'); return; }
  try { await S.db.doc('tasks/' + id).update({title, due:$('#t-due').value || null, who:$('#t-who').value, repeat:$('#t-repeat').checked, every:({w:'w', m:'m', me:'m'})[$('#t-every').value] || null, eom:$('#t-every').value === 'me', note:$('#t-note').value.trim()}); closeDlgs(); toast('저장했어요.'); }
  catch (e){ wErr(e, true); }
});
/* 잘못 들어간 할 일 ↔ 일정 옮기기 (고치던 내용 그대로) */
$('#t-toev').onclick = async () => {
  const id = S.editTask, t = S.tasks.find(x => x.id === id); if (!t || !S.canWrite) return;
  const title = $('#t-title').value.trim() || t.title, date = $('#t-due').value || t.due || S.selDate || ymd(today());
  try {
    await S.db.collection('events').add({date, end:null, time:null, title, who:$('#t-who').value || t.who || '전체', kind:t.kind || guessKind(title), createdBy:S.uid, createdAt:Date.now()});
    await S.db.doc('tasks/' + id).delete(); closeDlgs(); S.editTask = null; toast(`${fmtMD(date)} 일정으로 옮겼어요.`);
  } catch (er){ wErr(er, true); }
};
$('#g-totk').onclick = async () => {
  const id = S.editEvent, e = S.events.find(x => x.id === id); if (!e || !S.canWrite) return;
  const title = $('#g-title').value.trim() || e.title, due = $('#g-end').value || $('#g-date').value || e.end || e.date;
  try {
    await S.db.collection('tasks').add({title, due, who:$('#g-who').value || e.who || '전체', repeat:false, every:null, eom:false, prio:'보통', kind:$('#g-kind').value || null, done:false, note:'', createdBy:S.uid, createdAt:Date.now()});
    await S.db.doc('events/' + id).delete(); closeDlgs(); S.editEvent = null; toast(`${fmtMD(due)}까지 할 일로 옮겼어요.`);
  } catch (er){ wErr(er, true); }
};
$('#t-del').onclick = async () => {
  const b = $('#t-del');
  if (!b.classList.contains('armed')){ b.classList.add('armed'); b.textContent = '한 번 더 누르면 삭제'; return; }
  try { await S.db.doc('tasks/' + S.editTask).delete(); closeDlgs(); toast('할 일을 지웠어요.'); } catch (e){ wErr(e, true); }
};

$('#j-input').addEventListener('input', renderJPreview);
/* 길게 쓰면 옆으로 밀리지 않고 아래로 늘어나요. Enter는 적기, Shift+Enter는 줄 바꿈 */
const jGrow = () => { const t = $('#j-input'); if (!t.value){ t.style.height = ''; return; } t.style.height = 'auto'; t.style.height = t.scrollHeight + 2 + 'px'; };
$('#j-input').addEventListener('input', jGrow);
$('#j-input').addEventListener('keydown', e => { if (e.key === 'Enter' && !e.shiftKey && !e.isComposing){ e.preventDefault(); $('#j-form').requestSubmit(); } });
$('#j-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  if (!S.db || !S.uid){ toast('로그인한 상태로 열어야 기록할 수 있어요.'); return; }
  const v = $('#j-input').value.trim(); if (!v && !S.stage.j.length) return;
  const p = parseLine(v, {students:true});
  const cat = inferCat(p.text, p.tags, S.jForced, p.students.length > 0);
  const entry = {date:p.date || (cat === '할일' ? null : S.jDate), end:p.end || null, time:p.time || null, cat, text:cat === '출결' ? attClean(p.text) : p.text, students:p.students,
    att:cat === '출결' ? inferAtt(p.text, p.students.length > 0) : null, prio:p.prio || '보통', area:areaOf(p), imgs:S.stage.j.slice(), every:cat === '할일' ? p.every || null : null, eom:!!p.eom, done:false, createdAt:Date.now()};
  try { await S.db.doc(PROFILE()).collection('journal').add(entry); }
  catch (e){ wErr(e, false); return; }
  $('#j-input').value = ''; jGrow(); S.jForced = null; S.stage.j = []; renderStage('j'); renderCats(); renderJPreview();
  if (cat === '할일') toast(entry.date ? `${fmtMD(entry.date)} 할 일로 적었어요.` : '언젠가 할 일로 적었어요.');
  else if (entry.date !== S.jDate) toast(`${fmtMD(entry.date)}에 적었어요.`); else toast('적었어요.');
});
const setJDate = k => { blurIn('#p-day'); S.jDate = k; listenDay(); renderDayBoard(); renderJPreview(); };
$('#j-prev').onclick = () => setJDate(ymd(addDays(fromYmd(S.jDate), -1)));
$('#j-next').onclick = () => setJDate(ymd(addDays(fromYmd(S.jDate), 1)));
$('#j-today').onclick = () => setJDate(ymd(today()));
$('#j-date').addEventListener('change', e => { if (e.target.value) setJDate(e.target.value); });
$('#j-export').onclick = () => {
  const rows = [['날짜','시각','분류','번호','이름','출결','내용','중요도','끝냄']];
  S.journal.slice().sort((a, b) => (a.date || '9') < (b.date || '9') ? -1 : (a.date || '9') > (b.date || '9') ? 1 : byTime(a, b)).forEach(e => {
    const nos = e.students && e.students.length ? e.students : [null];
    nos.forEach(n => { const r = n === null ? null : (S.profile.roster || []).find(x => x.no === n);
      rows.push([e.date || '언젠가', e.time || '', e.cat, n ?? '', r ? r.name || '' : '', attLabel(e.att), e.text, e.prio || '', e.cat === '할일' ? (e.done ? 'O' : '') : '']); });
  });
  save(`학급일지_${ymd(today())}.csv`, csv(rows));
};

$('#g-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const id = S.editEvent, title = $('#g-title').value.trim(), date = $('#g-date').value;
  if (!id) return; if (!title){ toast('내용을 적어 주세요.'); $('#g-title').focus(); return; }
  if (!date){ toast('날짜를 골라 주세요.'); $('#g-date').focus(); return; }
  try {
    const end = $('#g-end').value; if (end && end < date){ toast('끝나는 날이 시작 날보다 앞이에요.'); $('#g-end').focus(); return; }
    await S.db.doc('events/' + id).update({title, date, end:end && end > date ? end : null, time:$('#g-time').value || null, who:$('#g-who').value || '전체', kind:$('#g-kind').value, updatedAt:Date.now(), updatedBy:S.uid});
    closeDlgs(); S.editEvent = null; toast(date !== S.selDate ? `${fmtMD(date)}로 옮겼어요.` : '일정을 고쳤어요.');
  } catch (er){ wErr(er, true); }
});
$('#g-del').addEventListener('click', async () => {
  const id = S.editEvent; if (!id) return;
  const b = $('#g-del'); if (!b.classList.contains('armed')){ b.classList.add('armed'); b.textContent = '정말 삭제'; return; }
  try { await S.db.doc('events/' + id).delete(); closeDlgs(); S.editEvent = null; toast('일정을 지웠어요.'); } catch (er){ wErr(er, true); }
});
$('#e-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const id = S.editEntry; if (!id) return;
  const text = $('#e-text').value.trim(), cat = $('#e-cat').value;
  const students = $('#e-stu').value.split(/[,\s]+/).map(x => parseInt(x, 10)).filter(n => !isNaN(n));
  const orig = S.journal.find(x => x.id === id) || {};
  const d0 = $('#e-date').value || (cat === '할일' ? null : S.jDate), e0 = $('#e-end').value || null;
  const upd = {date:d0, end:e0 && d0 && e0 > d0 ? e0 : null, time:$('#e-time').value || null, cat, text:cat === '출결' ? attClean(text) : text, students, att:cat === '출결' ? (inferAtt(text, students.length > 0) || orig.att || null) : null};
  upd.imgs = S.editImgs.slice();
  try { await S.db.doc(PROFILE()).collection('journal').doc(id).update(upd); S.editDrops.splice(0).forEach(dropImage); closeDlgs(); toast('고쳤어요.'); } catch (e){ wErr(e, false); }
});
$('#e-del').onclick = async () => {
  const b = $('#e-del');
  if (!b.classList.contains('armed')){ b.classList.add('armed'); b.textContent = '한 번 더 누르면 삭제'; return; }
  const en = S.journal.find(x => x.id === S.editEntry);
  try { await S.db.doc(PROFILE()).collection('journal').doc(S.editEntry).delete(); closeDlgs(); toast('기록을 지웠어요.'); [...((en && en.imgs) || []), ...S.editDrops.splice(0)].forEach(dropImage); } catch (e){ wErr(e, false); }
};

async function addEntryFrom(stageName, inputSel, opts){
  if (!S.db || !S.uid){ toast('로그인한 상태로 열어야 기록할 수 있어요.'); return; }
  const v = $(inputSel).value.trim(); if (!v && !S.stage[stageName].length) return;
  const p = parseLine(v, {students:true});
  const students = p.students.slice(); if (opts.student != null && !students.includes(opts.student)) students.unshift(opts.student);
  const cat = opts.cat || inferCat(p.text, p.tags, null, students.length > 0);
  const entry = {date:p.date || ymd(today()), end:p.end || null, time:p.time || null, cat, text:cat === '출결' ? attClean(p.text) : p.text, students,
    att:cat === '출결' ? inferAtt(p.text, students.length > 0) : null, prio:p.prio || '보통', area:areaOf(p), imgs:S.stage[stageName].slice(), every:cat === '할일' ? p.every || null : null, eom:!!p.eom, done:false, createdAt:Date.now()};
  try { const ref = await S.db.doc(PROFILE()).collection('journal').add(entry); if (ref && ref.id && inputSel === '#j-input' && entry.date) setTimeout(() => addAfter('j:' + ref.id, '#cal-also-j'), 300); } catch (e){ wErr(e, false); return; }
  $(inputSel).value = ''; S.stage[stageName] = []; renderStage(stageName); toast(`${fmtMD(entry.date)} ${cat} 기록으로 적었어요.`);
}
$('#cns-form').addEventListener('submit', ev => { ev.preventDefault(); addEntryFrom('cns', '#cns-input', {cat:$('#cns-cat').value}).then(() => { cnsPrev(); cnsGrow(); }); });
/* 상담 칸: 번호·이름 알아본 것을 아래에 보여 주고, 길게 쓰면 아래로 늘어나요 */
function cnsPrev(){
  const v = $('#cns-input').value.trim(), el = $('#cns-preview'); if (!v){ el.innerHTML = ''; return; }
  const p = parseLine(v, {students:true});
  el.innerHTML = [`<span class="chip">날짜 <b>${fmtMD(p.date || ymd(today()))}</b></span>`, p.time ? `<span class="chip">시각 <b>${p.time}</b></span>` : '',
    p.students.length ? `<span class="chip">학생 <b>${esc(p.students.map(stuName).join(', '))}</b></span>` : '<span class="chip red">학생을 못 찾았어요 · 번호(5번)나 이름을 써 주세요</span>',
    `<span class="chip">내용 <b>${esc(p.text || '—')}</b></span>`].join('');
}
const cnsGrow = () => { const t = $('#cns-input'); if (!t.value){ t.style.height = ''; return; } t.style.height = 'auto'; t.style.height = t.scrollHeight + 2 + 'px'; };
$('#cns-input').addEventListener('input', () => { cnsPrev(); cnsGrow(); });
$('#cns-input').addEventListener('keydown', e => { if (e.key === 'Enter' && !e.shiftKey && !e.isComposing){ e.preventDefault(); $('#cns-form').requestSubmit(); } });
$('#stu-close').onclick = () => { RC.open = false; renderMe(); };
$('#p-stu').addEventListener('click', e => { const b = e.target.closest('[data-srshow]'); if (!b) return; STUR.show = +b.dataset.srshow; renderStu(); setTimeout(() => { const el = $('#p-stu [data-srf="phone"]'); if (el) el.focus(); }, 0); });
$('#p-stu').addEventListener('change', e => {
  const el = e.target.closest('[data-srf]'); if (!el || !S.uid) return;
  const no = +el.dataset.no, f = el.dataset.srf; let v = el.value.trim();
  const list = (S.profile.roster || []).map(x => Object.assign({}, x, x.x ? {x:Object.assign({}, x.x)} : {}));
  const s0 = list.find(x => x.no === no); if (!s0) return;
  if (f === 'no'){ const n = parseInt(v, 10); if (!(n > 0) || list.some(x => x !== s0 && x.no === n)){ toast(n > 0 ? `${n}번은 이미 있어요.` : '번호를 숫자로 적어 주세요.'); el.value = s0.no; return; } s0.no = n; list.sort((a, b) => (a.no || 999) - (b.no || 999)); S.profile.roster = list; S.selStu = n; saveProfile(); renderMe(); rosterAutoSync('mine'); toast('번호를 바꿨어요.'); return; }
  if (f === 'birth') v = normBirth(v); else if (f === 'phone') v = normPhone(v); else if (f === 'sex') v = normSex(v);
  if (f.startsWith('x:')){ s0.x = s0.x || {}; if (v) s0.x[f.slice(2)] = v; else delete s0.x[f.slice(2)]; }
  else if (v) s0[f] = v; else delete s0[f];
  S.profile.roster = list; saveProfile(); renderHeader(); rosterAutoSync('mine');
  el.value = v; toast('명부에 저장했어요.'); if (ROS.m) ROS.m.render();
});
$('#stu-form').addEventListener('submit', ev => { ev.preventDefault(); if (S.selStu === null) return; addEntryFrom('stu', '#stu-input', {student:S.selStu}); });

$('#sh-missing').addEventListener('change', e => { S.onlyMissing = e.target.checked; renderSheet(); });
$('#sheet').addEventListener('click', e => {
  const h = e.target.closest('[data-shh]'); if (h){ SH.edit === h.dataset.shh ? closeShPop() : openShPop(h.dataset.shh); return; }
  if (e.target.id === 'sh-sel-clear'){ SH.sel.clear(); renderSheet(); }
});
$('#sheet').addEventListener('change', e => {
  if (e.target.id === 'sh-sel-all'){ const rs = S.profile.roster || []; if (e.target.checked) rs.forEach(r => SH.sel.add(r.no)); else SH.sel.clear(); renderSheet(); return; }
  if (e.target.matches('[data-shsel]')){ const no = Number(e.target.dataset.shsel); e.target.checked ? SH.sel.add(no) : SH.sel.delete(no); renderSheet(); return; }
  const bk = e.target.closest('[data-shbulk], [data-shbulkt]');
  if (bk){ const id = bk.dataset.shbulk || bk.dataset.shbulkt, v = bk.value.trim().slice(0, 60); if (bk.dataset.shbulk && !v) return; if (bk.dataset.shbulkt && !v) return; shBulk(id, v); return; }
  const inp = e.target.closest('input[data-item], select[data-item]'); if (!inp) return;
  const it = inp.dataset.item, no = inp.dataset.no, v = inp.value.trim();
  S.sheet.values[it] = S.sheet.values[it] || {};
  if (v === '') delete S.sheet.values[it][no];
  else S.sheet.values[it][no] = inp.type === 'number' ? Number(v) : v;
  saveSheet();
  if (!(e.relatedTarget)) setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#sheet'))) renderSheet(); }, 0);
});

function parseRosterLines(lines){
  return lines.map(l => {
    let sex = null;
    l = l.replace(/[(\[]?\s*(여|남)(자)?\s*[)\]]?\s*$/, (_, x) => { sex = x; return ''; }).trim();
    const m = l.match(/^(\d{1,3})\s*(?:번)?[\s.)\]\-:]*(.*)$/);
    return m ? {no:+m[1], name:m[2].trim(), sex} : {no:null, name:l, sex};
  });
}
$('#r-renum').onclick = () => {
  const lines = $('#r-text').value.split('\n').map(l => l.trim()).filter(Boolean);
  if (!lines.length){ toast('먼저 명단을 적어 주세요.'); return; }
  const rs = parseRosterLines(lines);
  if (!rs.some(r => r.sex)){ toast('이름 뒤에 "여" 또는 "남"을 붙여 주세요. 예: 김민지 여'); return; }
  let f = parseInt($('#r-fstart').value, 10) || 1, m = parseInt($('#r-mstart').value, 10) || 41;
  const fs = rs.filter(r => r.sex === '여'), ms = rs.filter(r => r.sex === '남'), etc = rs.filter(r => !r.sex);
  fs.forEach(r => { r.no = f++; }); etc.forEach(r => { r.no = f++; }); ms.forEach(r => { r.no = m++; });
  $('#r-text').value = [...fs, ...etc, ...ms].map(r => [r.no, r.name, r.sex].filter(Boolean).join(' ')).join('\n');
  toast('번호를 다시 매겼어요. 확인하고 "명단 저장"을 눌러 주세요.');
};
$('#r-numbers').onclick = () => {
  const n = Math.max(1, Math.min(60, parseInt($('#r-count').value, 10) || 0));
  if (!parseInt($('#r-count').value, 10)){ toast('인원을 적어 주세요.'); return; }
  $('#r-text').value = Array.from({length:n}, (_, i) => String(i + 1)).join('\n');
};
$('#r-save').onclick = () => {
  if (!S.uid){ toast('로그인한 상태로 열어야 저장할 수 있어요.'); return; }
  const lines = $('#r-text').value.split('\n').map(l => l.trim()).filter(Boolean);
  const roster = []; let next = 1; const seen = new Set();
  for (const r0 of parseRosterLines(lines)){
    let no = r0.no ?? next;
    while (seen.has(no)) no++;
    seen.add(no); next = no + 1;
    const old = S.profile.roster || [];
    const prev = old.find(o => o.no === no && (!r0.name || !o.name || o.name === r0.name)) || (r0.name && old.find(o => o.name === r0.name)) || {};
    roster.push(Object.assign({}, prev, {no, name:r0.name}, r0.sex ? {sex:r0.sex} : {}));
  }
  roster.sort((a, b) => a.no - b.no);
  S.profile.roster = roster; S.profile.myClass = $('#r-class').value;
  saveProfile(); renderHeader(); renderTasks(); if (ROS.m) ROS.m.render(); toast(`명단 ${roster.length}명을 저장했어요.`);
};
$('#r-class').addEventListener('change', () => { if (!S.uid) return; S.profile.myClass = $('#r-class').value; saveProfile(); renderHeader(); renderTasks(); renderToday(); });

$('#open-settings').onclick = async () => {
  if (window.__GAS_MODE && S.user && S.uid){ $('#st-myname-wrap').hidden = false; const ps = await S.user.profiles([S.uid]); $('#st-myname').value = (ps[S.uid] && ps[S.uid].name) || ''; }
  $('#st-role').value = isJD() ? 'jd' : ''; $('#st-role-wrap').hidden = !S.uid;
  $('#st-name').value = S.settings.gradeName || ''; $('#st-count').value = S.settings.classCount || 4; $('#st-cnames').value = clsNames().filter(Boolean).join(', '); $('#st-lunch').value = String(lunchAt());
  if (GAS){ const ne = S.settings.neis; $('#ne-cur').textContent = ne ? `지금 학교: ${ne.name}` : '아직 학교를 정하지 않았어요.'; NE.schools = null; $('#ne-res').innerHTML = '<option value="">학교를 찾아 골라 주세요</option>'; const g = S.gcal || {}; $('#gc-target').value = g.target || 'app'; $('#gc-show').checked = !!g.show; }
  $$('#st-form input, #st-form select, #st-form textarea').forEach(el => { el.disabled = !S.canWrite; });
  openDlg('#dlg-settings');
};
$('#st-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const gradeName = $('#st-name').value.trim() || '3학년';
  const classNames = $('#st-cnames').value.split(/[,，\n]+/).map(x => x.trim()).filter(Boolean).slice(0, 20);
  const classCount = classNames.length || Math.max(1, Math.min(20, parseInt($('#st-count').value, 10) || 4));
  const lunchAfter = parseInt($('#st-lunch').value, 10) || 3;
  if (window.__GAS_MODE && S.uid && $('#st-myname').value.trim()){ try { await S.db.doc('members/' + S.uid).set({name:$('#st-myname').value.trim()}); } catch (e){} }
  const extra = {};
  if (GAS && NE.schools && $('#ne-res').value !== ''){ const sc = NE.schools[+$('#ne-res').value]; if (sc) extra.neis = {office:sc.office, code:sc.code, name:sc.name}; }
  if (GAS && S.uid){ S.gcal = S.gcal || {sent:{}}; const t = $('#gc-target').value, sh = $('#gc-show').checked; if (t !== (S.gcal.target || 'app') || sh !== !!S.gcal.show){ if (t !== (S.gcal.target || 'app') && Object.keys(S.gcal.sent || {}).length) toast('이미 넣은 기록은 원래 캘린더에 남아 있어요. 새로 넣는 것부터 바뀐 캘린더로 가요.'); S.gcal.target = t; S.gcal.show = sh; saveGcal(); loadGEvents(); } }
  if (!S.canWrite && !Object.keys(extra).length){ closeDlgs(); return; }
  try { await S.db.doc('grade/settings').set(Object.assign({}, S.settings, {gradeName, classCount, classNames, lunchAfter}, extra)); NE.meal = {}; closeDlgs(); toast('설정을 바꿨어요.'); } catch (e){ wErr(e, true); }
});
$('#export-grade').onclick = () => {
  const rows = [['종류','날짜','시각','대상','내용','끝냄','매년','다음엔']];
  S.events.slice().sort((a, b) => a.date < b.date ? -1 : 1).forEach(e => rows.push(['일정', e.date, e.time || '', e.who || '전체', e.title, '', '', '']));
  S.tasks.forEach(t => rows.push(['할 일', t.due || '', '', t.who || '전체', t.title, t.done ? 'O' : '', t.repeat ? 'O' : '', t.note || '']));
  S.notices.forEach(n => rows.push(['공지', n.createdAt ? ymd(new Date(n.createdAt)) : '', '', '', n.title + (n.body ? ' — ' + n.body : ''), '', '', '']));
  save(`${S.settings.gradeName || '학년'}_학년기록_${ymd(today())}.csv`, csv(rows));
};
$('#export-repeat').onclick = () => {
  const rows = [['할 일','올해 마감','맡은 반','다음엔']];
  S.tasks.filter(t => t.repeat).sort((a, b) => (a.due || '9') < (b.due || '9') ? -1 : 1).forEach(t => rows.push([t.title, t.due || '', t.who || '전체', t.note || '']));
  save(`매년반복업무_${S.settings.gradeName || '학년'}_${today().getFullYear()}.csv`, csv(rows));
};

$('#plan').addEventListener('change', e => {
  const inp = e.target.closest('[data-pl]'); if (!inp || !S.uid) return;
  const plan = [];
  const base = (subjFor(S.jDate).s || []).map(expand);
  const prev = (S.day && S.day.plan) || [];
  for (let i = 0; i < 6; i++) plan.push(Object.assign({}, prev[i] || {}, {s:(v => v === (base[i] || '') ? null : v)($('#pl-s-' + i).value.trim()), t:$('#pl-t-' + i).value.trim(), p:$('#pl-p-' + i).value.trim()}));
  if (inp.dataset.pl === 's'){ const i = +inp.dataset.i, v = inp.value.trim(); if (v !== (base[i] || '') && ttSetSubj(S.jDate, i, v)) plan[i].s = null; }
  S.day.plan = plan; saveDay();
});
$('#day-memo').addEventListener('change', e => { if (!S.uid) return; S.day.memo = e.target.value; saveDay(); });
$('#chk-name').addEventListener('change', e => {
  if (!S.uid) return; const v = e.target.value.trim().slice(0, 30), k = S.jDate;
  if (v){ const it = dayChkItem(k, true); it.name = v; it.named = true; }
  else { const it = dayChkItem(k); if (it){ it.named = false; it.name = '과제'; } }
  if (S.day.checkName){ S.day.checkName = ''; saveDay(); }
  dayChkTidy(k); saveSheet(); renderDayBoard();
});
/* 학급일지 학생 표의 체크 칸 = 체크리스트의 그날 칸. 뭔가 체크했거나 이름을 적은 날만 남아요. */
function dayChkItem(k, make){
  S.sheet.items = S.sheet.items || []; S.sheet.values = S.sheet.values || {};
  let it = S.sheet.items.find(x => x.day === k);
  if (!it && S.day && S.jDate === k && ((S.day.checks && Object.keys(S.day.checks).length) || S.day.checkName)){
    /* 예전 방식으로 그날 문서에만 있던 체크를 옮겨 와요 */
    it = {id:'d' + k.replace(/-/g, ''), name:S.day.checkName || '과제', named:!!S.day.checkName, type:'check', day:k, createdAt:Date.now()};
    S.sheet.items.push(it); S.sheet.values[it.id] = Object.assign({}, S.day.checks || {});
    S.day.checks = {}; S.day.checkName = ''; saveDay(); saveSheet();
  }
  if (!it && make){ it = {id:'d' + k.replace(/-/g, ''), name:'과제', named:false, type:'check', day:k, createdAt:Date.now()}; S.sheet.items.push(it); }
  return it || null;
}
function dayChkTidy(k){
  const it = S.sheet.items.find(x => x.day === k); if (!it) return;
  const has = Object.values(S.sheet.values[it.id] || {}).some(v => v === true || (typeof v === 'string' && v));
  if (!has && !it.named){ S.sheet.items = S.sheet.items.filter(x => x !== it); delete S.sheet.values[it.id]; }
}
$('#note-add').onclick = () => {
  if (!S.uid){ toast('로그인한 상태로 열어야 메모를 쓸 수 있어요.'); return; }
  const id = 'n' + Date.now().toString(36);
  S.notes.items.push({id, text:'', color:S.notes.items.length % 4, createdAt:Date.now()});
  renderNotes(); saveNotes();
  const t = document.getElementById('nt-' + id); if (t) t.focus();
};
$('#notes').addEventListener('change', e => {
  const t = e.target.closest('textarea[data-note]'); if (!t) return;
  const n = S.notes.items.find(x => x.id === t.dataset.note); if (!n) return;
  n.text = t.value; saveNotes();
});
$('#notes').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#notes'))) renderNotes(); }, 0));
$('#td-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  if (!S.db || !S.uid){ toast('로그인한 상태로 열어야 적을 수 있어요.'); return; }
  const v = $('#td-input').value.trim(); if (!v) return;
  const p = parseLine(v);
  if (!p.text){ toast('할 일을 함께 적어 주세요.'); return; }
  try { await S.db.doc(PROFILE()).collection('journal').add({date:p.date, time:p.time, cat:'할일', text:p.text, students:[], att:null, prio:p.prio || '보통', area:areaOf(p), every:p.every || null, eom:!!p.eom, done:false, createdAt:Date.now()}); }
  catch (e){ wErr(e, false); return; }
  $('#td-input').value = ''; toast(p.date ? `${fmtMD(p.date)} 할 일로 적었어요.` : '언젠가 할 일로 적었어요.');
});
$('#td-high').addEventListener('change', e => { S.tdHigh = e.target.checked; renderTodo(); });
$('#tt-upload').onclick = () => { const f = $('#tt-file'); f.value = ''; f.click(); };
$('#tt-file').addEventListener('change', e => { const f = e.target.files && e.target.files[0]; if (f) importHwp(f); });
const ttDrop = $('.tt-upload');
['dragenter', 'dragover'].forEach(t => ttDrop.addEventListener(t, e => { e.preventDefault(); ttDrop.classList.add('drag'); }));
['dragleave', 'drop'].forEach(t => ttDrop.addEventListener(t, e => { e.preventDefault(); ttDrop.classList.remove('drag'); }));
ttDrop.addEventListener('drop', e => { const f = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0]; if (f) importHwp(f); });
const ttShift = n => goTTWeek(ymd(addDays(fromYmd(S.ttMon || mondayOf(ymd(today()))), n)));
$('#ttw-prev').onclick = () => ttShift(-7);
$('#ttw-next').onclick = () => ttShift(7);
$('#ttw-now').onclick = () => goTTWeek(mondayOf(ymd(today())));
$('#ttw-pick').addEventListener('change', e => { if (e.target.value) goTTWeek(e.target.value); });
$('#ttw-date').addEventListener('change', e => {
  const v = e.target.value; if (!v) return;
  goTTWeek(mondayOf(v));
  const sf = subjFor(v), wd = fromYmd(v).getDay();
  toast(wd === 0 || wd === 6 ? `${fmtMD(v)}은 주말이라 그 주 시간표를 보여 드려요.` : sf.off ? `${fmtMD(v)} · ${sf.off}` : `${fmtMD(v)} · ${(sf.s || []).filter(Boolean).map(expand).join(', ') || '시간표 없음'}`);
});
$('#ttw-caltoggle').onclick = () => { S.ttCalOpen = !S.ttCalOpen; if (S.ttCalOpen){ const d = fromYmd(S.ttMon); S.ttCal = new Date(d.getFullYear(), d.getMonth(), 1); } renderTTNav(); };
$('#tt-week').addEventListener('change', e => {
  if (!S.uid) return;
  const w = weekAt(S.ttMon); if (!w) return;
  const inp = e.target;
  if (inp.dataset.ttoff !== undefined){ const d = w.days[+inp.dataset.ttoff]; d.off = inp.value.trim() || '휴일'; }
  else if (inp.dataset.tti !== undefined){ const d = w.days[+inp.dataset.tti]; d.s = d.s || []; while (d.s.length < 6) d.s.push(''); d.s[+inp.dataset.ttp] = inp.value.trim(); inp.title = expand(inp.value); }
  else return;
  saveTtplan(); renderTTOverview();
});
/* 학기 전체 시간표: 칸을 누르면 그 자리에서 과목을 고쳐요 */
$('#tt-jdtgt').addEventListener('change', e => {
  const i = e.target.closest('[data-jdtgt]'); if (!i || !S.uid) return;
  const tp = S.profile.tabPrefs = S.profile.tabPrefs || {}, all = tp.jdTarget = Object.assign({}, tp.jdTarget || {}), tk = S.ttTerm;
  all[tk] = Object.assign({}, all[tk] || {}, {[i.dataset.jdtgt]:Math.max(0, parseInt(i.value, 10) || 0)});
  saveProfile(); renderTTOverview();
});
$('#tt-counts').addEventListener('click', e => {
  const b = e.target.closest('[data-jdsub]'); if (!b || !S.uid) return;
  const n = b.dataset.jdsub, tp = S.profile.tabPrefs = S.profile.tabPrefs || {}, cur = tp.jdSubs || [];
  tp.jdSubs = cur.includes(n) ? cur.filter(x => x !== n) : cur.concat([n]);
  saveProfile(); renderTTWeek(); renderTTOverview(); toast(tp.jdSubs.includes(n) ? `${n}을(를) 전담 과목으로 표시했어요.` : `${n} 전담 표시를 풀었어요.`);
});
$('#tt-overview').addEventListener('click', e => {
  const td = e.target.closest('td[data-ttc]'); if (!td || !S.uid || td.querySelector('input')) { if (td) e.stopPropagation(); return; }
  e.stopPropagation();
  const [mon, i, p] = td.dataset.ttc.split('|'), w = weekAt(mon); if (!w) return;
  const d = w.days[+i] = w.days[+i] || {s:[]}, cur = (d.s || [])[+p] || '';
  const inp = document.createElement('input'); inp.type = 'text'; inp.value = cur; inp.className = 'tto-in'; inp.maxLength = 12; inp.setAttribute('aria-label', `${WD[+i + 1]}요일 ${+p + 1}교시 과목`);
  td.innerHTML = `<span class="tto-ghost">${esc(cur) || '　'}</span>`; td.classList.add('tto-ed'); td.appendChild(inp); /* 칸 너비는 그대로, 입력칸은 칸 위에 겹쳐요 */ inp.focus(); inp.select();
  let done = false;
  const fin = ok => { if (done) return; done = true; const v = inp.value.trim();
    if (ok && v !== cur){ d.s = d.s || []; while (d.s.length < 6) d.s.push(''); d.s[+p] = v; saveTtplan(); if (mon === S.ttMon) renderTTWeek(); toast(`${fmtMD(ymd(addDays(fromYmd(mon), +i)))} ${+p + 1}교시를 ${v ? expand(v) : '빈칸'}(으)로 바꿨어요.`); }
    renderTTOverview(); };
  inp.addEventListener('keydown', ev => { if (ev.key === 'Enter'){ ev.preventDefault(); fin(true); } else if (ev.key === 'Escape'){ ev.preventDefault(); fin(false); } });
  inp.addEventListener('blur', () => fin(true));
}, true);
$('#tt-week').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#tt-week'))) renderTTWeek(); }, 0));
$('#tt-note').addEventListener('change', e => {
  const w = weekAt(S.ttMon); if (!w || !S.uid) return;
  w.note = e.target.value; w.events = parseNoteEvents(w.note, w.mon); saveTtplan(); renderTTOverview(); toast('이 주 학교 행사를 저장했어요.');
});
$('#tt-save').onclick = () => {
  if (!S.uid){ toast('로그인한 상태로 열어야 저장할 수 있어요.'); return; }
  const tt = {};
  [1, 2, 3, 4, 5].forEach(w => { tt[w] = []; for (let i = 0; i < 6; i++) tt[w].push($(`#tt-${w}-${i}`).value.trim()); });
  S.profile.timetable = tt; saveProfile(); toast('시간표를 저장했어요.');
};
$('#th-big').onclick = async () => {
  $('#big-title').textContent = `${fmtLong(ymd(today()))} 알림장`;
  const dti = (S.dailyToday && S.dailyToday.imgs) || [];
  $('#big-body').textContent = (S.dailyToday && S.dailyToday.notice) || (dti.length ? '' : '아직 오늘 알림장이 비어 있어요.');
  $('#big-imgs').innerHTML = dti.map(r => `<img data-img="${esc(imgKey(r))}" ${imgUrl(r) ? `src="${esc(imgUrl(r))}"` : ''} alt="알림장 사진">`).join('');
  bigHost(); $('#big').hidden = false;
  S.bigMode = ''; $('#big-hint').textContent = '글을 눌러 고쳐 쓸 수 있어요 · 여기서 고친 내용은 저장되지 않아요';
};
$('#th-write').onclick = () => {
  const d = today(); S.selDate = ymd(d); S.month = new Date(d.getFullYear(), d.getMonth(), 1);
  renderCal(); if (S.db) listenDaily(); renderDay();
  $('#d-notice').scrollIntoView({block:'center', behavior:'smooth'}); setTimeout(() => $('#d-notice').focus(), 300);
};

$('#tab-table').addEventListener('change', async e => {
  const inp = e.target.closest('input[data-row]'); if (!inp || !tabCan()) return;
  let v = inp.value.trim();
  if (inp.type === 'number') v = v === '' ? null : Number(v);
  if (v === '') v = null;
  try { await S.db.doc(`${tabBase()}/${S.tabId}/rows/${inp.dataset.row}`).update({cells:{[inp.dataset.col]:v}}); } catch (er){ wErr(er, true); }
});
$('#tab-table').addEventListener('keydown', e => {
  const inp = e.target.closest('input[data-row]'); if (!inp || e.key !== 'Enter') return;
  e.preventDefault();
  const all = $$(`#tab-table [data-col="${inp.dataset.col}"]`); const i = all.indexOf(inp);
  if (all[i + 1]) all[i + 1].focus(); else inp.blur();
});
$('#tab-table').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#tab-table'))) renderTabPage(); }, 0));
$('#row-add').onclick = async () => {
  if (!S.db || !S.tabId) return;
  const ref = S.db.collection(`${tabBase()}/${S.tabId}/rows`).doc();
  S.focusRow = ref.id;
  try { await ref.set({cells:{}, order:Date.now(), createdBy:S.uid}); } catch (er){ S.focusRow = null; wErr(er, true); }
};
$('#tab-export').onclick = () => {
  const t = curTabs().find(x => x.id === S.tabId); if (!t) return;
  const cols = (t.cols || []).filter(c => !c.hidden);
  const rows = [cols.map(c => c.name)];
  S.rows.slice().sort((a, b) => (a.order || 0) - (b.order || 0)).forEach(r => rows.push(cols.map(c => { const v = cellVal(r, c); return c.type === 'check' ? (v ? 'O' : '') : c.type === 'image' ? (Array.isArray(v) && v.length ? `사진 ${v.length}장` : '') : v; })));
  save(`${t.name}_${ymd(today())}.csv`, csv(rows));
};
$('#nt-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const tpl = TEMPLATES.find(t => t.key === S.newTpl) || TEMPLATES[0];
  const name = $('#nt-name').value.trim() || (tpl.key === 'blank' ? '새 탭' : tpl.name);
  const mine = !!S.newTabMine, ref = S.db.collection(mine ? `${PROFILE()}/tabs` : 'tabs').doc();
  try { await ref.set({name, cols:tpl.cols.map(([n, t]) => ({id:cid(), name:n, type:t})), createdAt:Date.now(), createdBy:S.uid}); }
  catch (er){ wErr(er, !mine); return; }
  closeDlgs(); toast(`"${name}" 탭을 만들었어요.${mine ? ' 나만 보는 탭이에요.' : ''}`); go((mine ? 'm-' : 't-') + ref.id);
});
$('#tab-addimg').onclick = async () => {
  const tb = curTabs().find(x => x.id === S.tabId); if (!tb) return;
  const cols = (tb.cols || []).map(c => Object.assign({}, c));
  const old = cols.find(c => c.type === 'image');
  if (old) old.hidden = false; else cols.push({id:cid(), name:'사진', type:'image'});
  try { await S.db.doc(tabBase() + '/' + S.tabId).update({cols}); toast('사진 칸을 만들었어요. 칸을 누르거나 사진을 복사해 Ctrl+V로 붙여 넣어요.'); } catch (er){ wErr(er, true); }
};
$('#tab-edit').onclick = () => {
  const t = curTabs().find(x => x.id === S.tabId); if (!t) return;
  S.editCols = JSON.parse(JSON.stringify(t.cols || []));
  $('#tb-name').value = t.name || ''; renderEditCols(); fillBudgetForm(t);
  $('#tb-del').textContent = '탭 지우기'; $('#tb-del').classList.remove('armed');
  openDlg('#dlg-tab');
};
$('#tb-addcol').onclick = () => { syncEditCols(); S.editCols.push({id:cid(), name:'새 열', type:'text'}); renderEditCols(); const n = $('#tbc-name-' + (S.editCols.length - 1)); if (n){ n.focus(); n.select(); } };
$('#tb-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  syncEditCols();
  const name = $('#tb-name').value.trim() || '이름 없는 탭';
  try { await S.db.doc(tabBase() + '/' + S.tabId).update({name, cols:S.editCols, budget:readBudgetForm()}); closeDlgs(); toast('탭을 고쳤어요.'); } catch (er){ wErr(er, true); }
});
async function deleteTab(id){
  const mine = S.tabMine && S.tabId === id, base = mine ? `${PROFILE()}/tabs` : 'tabs';
  if (mine ? !S.uid : !S.canWrite){ toast('고칠 권한이 없어요.'); return; }
  const t = (mine ? S.mtabs || [] : S.tabs).find(x => x.id === id);
  try {
    const snap = await S.db.collection(`${base}/${id}/rows`).get();
    for (const d of snap.docs){ const cells = (d.data() || {}).cells || {}; Object.values(cells).forEach(v => { if (Array.isArray(v)) v.forEach(dropImage); }); await S.db.doc(`${base}/${id}/rows/${d.id}`).delete(); }
    await S.db.doc(base + '/' + id).delete();
    closeDlgs(); toast(`"${(t && t.name) || '탭'}" 탭을 지웠어요.`);
    if (S.route === 't-' + id) go('grade');
    if (S.route === 'm-' + id) go('me');
  } catch (er){ wErr(er, true); }
}
$('#tb-del').onclick = () => {
  const b = $('#tb-del');
  if (!b.classList.contains('armed')){ b.classList.add('armed'); b.textContent = '줄까지 모두 지워져요. 한 번 더 누르기'; return; }
  deleteTab(S.tabId);
};
$('#tab-del').onclick = () => { const b = $('#tab-del'); if (!twoStep(b, S.tabMine ? '줄까지 모두 지워져요. 한 번 더 누르기' : '모든 선생님 화면에서 지워져요. 한 번 더 누르기')) return; deleteTab(S.tabId); };
$('#tablist').addEventListener('click', e => { const b = e.target.closest('[data-tab-del]'); if (!b) return; if (!twoStep(b, '정말 지우기')) return; deleteTab(b.dataset.tabDel); });
const shiftDay = n => {
  const d = addDays(fromYmd(S.selDate), n); S.selDate = ymd(d);
  if (d.getMonth() !== S.month.getMonth() || d.getFullYear() !== S.month.getFullYear()) S.month = new Date(d.getFullYear(), d.getMonth(), 1);
  renderCal(); if (S.db) listenDaily(); renderDay();
};
$('#day-prev').onclick = () => shiftDay(-1);
$('#day-next').onclick = () => shiftDay(1);
$('#day-today').onclick = () => { S.dayOpen = false; S.selDate = ymd(addDays(today(), 0)); shiftDay(0); };

/* ---------- print (구글 버전에서만) ---------- */
function printDoc(html){
  const pa = $('#printarea'); pa.innerHTML = html; pa.hidden = false;
  document.body.classList.add('printing');
  const done = () => { document.body.classList.remove('printing'); pa.hidden = true; pa.innerHTML = ''; window.removeEventListener('afterprint', done); };
  window.addEventListener('afterprint', done);
  setTimeout(() => { try { window.print(); } catch (e){ toast('이 화면에서는 인쇄할 수 없어요.'); } setTimeout(done, 1500); }, 60);
}

/* ---------- 공문·메시지에서 일정 뽑기 ---------- */
const EX = {items:[], to:'event'};
function extractItems(text, to){
  const out = [], seen = new Set();
  text.replace(/\r/g, '').split('\n').forEach(line => {
    const raw = line.trim(); if (raw.length < 3) return;
    const clean = raw.replace(/^[\s\-–—•·○●◦▶▷►※*>□■◇◆☞✔✓]+/, '').replace(/^\(?\d{1,2}[).]\s+(?!\d)/, '').replace(/^[가-하][.)]\s+/, '');
    const p = parseLine(clean);
    if (!p.date) return;
    let t = (p.text || '').replace(/^\s*\(?\d{1,2}[).]\s+/, '').replace(/\(\s*[월화수목금토일]\s*\)/g, ' ').replace(/\s+/g, ' ').replace(/^[\s,.:·\-~]+|[\s,.:·\-~]+$/g, '').trim();
    if (!t) return;
    const key = p.date + '|' + t; if (seen.has(key)) return; seen.add(key);
    let kind = to === 'mine' ? 'mine' : /까지|제출|마감|회신|수합|입력|발송|신청|보고|완료/.test(raw) ? 'task' : 'event';
    if (kind !== 'mine' && !S.canWrite) kind = 'mine';
    out.push({on:true, date:p.date, end:p.end, time:p.time || '', text:t, kind, src:raw});
  });
  return out;
}
function renderExtract(){
  const it = EX.items;
  if (!it.length){ $('#ex-list').innerHTML = ''; $('#ex-count').textContent = ''; $('#ex-add').disabled = true; return; }
  const opts = k => (S.canWrite ? `<option value="event" ${k === 'event' ? 'selected' : ''}>학년 일정</option><option value="task" ${k === 'task' ? 'selected' : ''}>학년 할 일</option>` : '') + `<option value="mine" ${k === 'mine' ? 'selected' : ''}>내 할 일</option>`;
  $('#ex-list').innerHTML = `<div class="tablewrap"><table class="ex"><thead><tr><th></th><th>날짜</th><th>시각</th><th>내용</th><th>넣을 곳</th></tr></thead><tbody>${it.map((x, i) => `<tr class="${x.on ? '' : 'off'}">
    <td><input type="checkbox" id="ex-on-${i}" data-ex="${i}" data-f="on" ${x.on ? 'checked' : ''} aria-label="${i + 1}번째 넣기"></td>
    <td><input type="date" id="ex-d-${i}" data-ex="${i}" data-f="date" value="${x.date}">${x.end ? `<span class="src">~ ${fmtMD(x.end)}까지</span>` : ''}</td>
    <td><input type="time" id="ex-t-${i}" data-ex="${i}" data-f="time" value="${x.time}"></td>
    <td><input type="text" id="ex-x-${i}" data-ex="${i}" data-f="text" value="${esc(x.text)}"><span class="src">${esc(x.src)}</span></td>
    <td><select id="ex-k-${i}" data-ex="${i}" data-f="kind">${opts(x.kind)}</select></td></tr>`).join('')}</tbody></table></div>`;
  const n = it.filter(x => x.on).length;
  $('#ex-count').textContent = `${it.length}개 찾음 · ${n}개 고름`;
  $('#ex-add').disabled = !n; $('#ex-add').textContent = `고른 것 넣기 (${n})`;
}
$('#ex-run').onclick = () => {
  EX.items = extractItems($('#ex-text').value, EX.to);
  $('#ex-info').textContent = EX.items.length ? '날짜·시각·내용을 고치고, 넣지 않을 줄은 체크를 풀어 주세요.' : '날짜가 있는 줄을 찾지 못했어요. "11월 25일", "11.25" 같은 날짜가 들어 있는지 확인해 주세요.';
  renderExtract();
};
$('#ex-list').addEventListener('change', e => {
  const el = e.target.closest('[data-ex]'); if (!el) return;
  const x = EX.items[+el.dataset.ex], f = el.dataset.f;
  x[f] = f === 'on' ? el.checked : el.value;
  if (f === 'on') renderExtract();
});
$('#ex-add').onclick = async () => {
  if (!S.db){ toast('기록을 저장할 수 없는 화면이에요.'); return; }
  const pick = EX.items.filter(x => x.on && x.date && x.text.trim());
  let ok = 0;
  $('#ex-add').disabled = true;
  for (const x of pick){
    try {
      if (x.kind === 'event') await S.db.collection('events').add({date:x.date, time:x.time || null, title:x.text.trim() + (x.end ? ` (~${mdShort(x.end)})` : ''), who:'전체', kind:guessKind(x.text), createdBy:S.uid, createdAt:Date.now()});
      else if (x.kind === 'task') await S.db.collection('tasks').add({title:x.text.trim(), due:x.end || x.date, who:'전체', repeat:false, prio:'보통', done:false, note:'', createdBy:S.uid, createdAt:Date.now()});
      else { if (!S.uid) throw {code:'invalid_argument'}; await S.db.doc(PROFILE()).collection('journal').add({date:x.end || x.date, end:null, time:x.time || null, cat:'할일', text:x.text.trim(), students:[], att:null, prio:'보통', imgs:[], done:false, createdAt:Date.now()}); }
      ok++;
    } catch (e){ wErr(e, x.kind !== 'mine'); break; }
  }
  if (ok){ toast(`${ok}개를 넣었어요.`); closeDlgs(); $('#ex-text').value = ''; EX.items = []; renderExtract(); $('#ex-info').textContent = ''; }
  else $('#ex-add').disabled = false;
};

/* ---------- 출결 ---------- */
const ATT_MARK = {결석:'결', 지각:'지', 조퇴:'조', 결과:'과'};
const ATT_COLS = [['결석', '질병', '질병결석'], ['결석', '미인정', '미인정결석'], ['결석', '기타', '기타결석'], ['결석', '출석인정', '출석인정결석'], ['지각', null, '지각'], ['조퇴', null, '조퇴'], ['결과', null, '결과']];
function isSchoolDay(k){ const d = fromYmd(k), w = d.getDay(); if (w === 0 || w === 6 || HOLIDAYS[k]) return false; return !subjFor(k).off; }
function daysBetween(a, b){ const out = []; for (let d = fromYmd(a); ymd(d) <= b; d = addDays(d, 1)) out.push(ymd(d)); return out; }
const schoolDaysBetween = (a, b) => daysBetween(a, b).filter(isSchoolDay);
function attEntries(){ return S.journal.filter(e => e.att && e.att.kind && e.date && (e.students || []).length); }
function attIndex(){
  const ix = {};
  attEntries().forEach(e => {
    const days = e.end ? schoolDaysBetween(e.date, e.end) : [e.date];
    e.students.forEach(no => days.forEach(k => { ix[no + '|' + k] = {kind:e.att.kind, reason:e.att.reason, e}; }));
  });
  return ix;
}
function attMonthStart(){ if (!S.attMonth){ const d = today(); S.attMonth = new Date(d.getFullYear(), d.getMonth(), 1); } return S.attMonth; }
function monthDays(){
  const m = attMonthStart(), last = new Date(m.getFullYear(), m.getMonth() + 1, 0);
  const all = daysBetween(ymd(m), ymd(last));
  const sch = all.filter(isSchoolDay);
  return {all, sch, first:ymd(m), last:ymd(last)};
}
function schoolYearOf(d){ const y = d.getMonth() >= 2 ? d.getFullYear() : d.getFullYear() - 1; return {from:`${y}-03-01`, to:`${y + 1}-02-${new Date(y + 1, 2, 0).getDate()}`, label:`${y}학년도`}; }
function renderAtt(){
  const m = attMonthStart(), {sch, first, last} = monthDays(), tk = ymd(today());
  $('#att-month').textContent = `${m.getFullYear()}년 ${m.getMonth() + 1}월 출석부`;
  $('#att-days').textContent = `수업일수 ${sch.length}일`;
  $('#att-legend').innerHTML = '<span><b>결</b> 결석 · <b>지</b> 지각 · <b>조</b> 조퇴 · <b>과</b> 결과</span><span><b class="mk-질병">파랑</b> 질병 · <b class="mk-미인정">빨강</b> 미인정 · <b class="mk-기타">주황</b> 기타 · <b class="mk-출석인정">초록</b> 출석인정</span>';
  const roster = S.profile.roster || [];
  if (!roster.length){ $('#att-grid').innerHTML = '<p class="empty">"명단" 탭에서 우리 반 명단을 넣으면 출석부가 만들어져요.</p>'; }
  else {
    const ix = attIndex();
    const dayCount = {};
    let h = `<div class="tablewrap"><table class="attg"><thead><tr><th>학생</th>${sch.map(k => { const d = fromYmd(k); return `<th class="${k === tk ? 'today' : ''}">${d.getDate()}<small>${WD[d.getDay()]}</small></th>`; }).join('')}${ATT_COLS.map((c, i) => `<th class="st ${i === 0 ? 'st0' : ''}" title="${c[2]}">${c[1] ? c[1] + '<br>' + c[0] : c[0]}</th>`).join('')}</tr></thead><tbody>`;
    const sum = ATT_COLS.map(() => ({days:0, who:[]}));
    roster.forEach(r => {
      const tot = ATT_COLS.map(() => 0);
      h += `<tr><td class="nm"><span class="mono">${r.no}</span>${esc(r.name || '')}</td>`;
      sch.forEach(k => {
        const a = ix[r.no + '|' + k];
        if (a){ const ci = ATT_COLS.findIndex(c => c[0] === a.kind && (c[1] === null || c[1] === a.reason)); if (ci >= 0) tot[ci]++; if (a.kind === '결석') dayCount[k] = (dayCount[k] || 0) + 1; }
        h += `<td><button type="button" data-act="att-cell" data-no="${r.no}" data-date="${k}" class="${a ? 'mk-' + a.reason : ''}" ${a ? `data-tip="${esc(`${r.no}번 ${r.name || ''} · ${fmtMD(k)}\n${attLabel(a)}${a.e.text ? '\n사유: ' + a.e.text.replace(/\s+/g, ' ').slice(0, 120) : ''}`)}"` : ''} aria-label="${r.no}번 ${fromYmd(k).getDate()}일 ${a ? esc(attLabel(a)) : '출석'}">${a ? ATT_MARK[a.kind] || '·' : ''}</button></td>`;
      });
      h += tot.map((n, i) => `<td class="tot ${n ? 'has' : ''} ${i === 0 ? 'st0' : ''}">${n || ''}</td>`).join('') + '</tr>';
      tot.forEach((n, i) => { if (n){ sum[i].days += n; sum[i].who.push(`${r.no}번 ${r.name || ''} ${n}${ATT_COLS[i][0] === '결석' ? '일' : '번'}`); } });
    });
    /* 이번 달 한 줄 통계: 종류마다 몇 명, 며칠 */
    const clean = roster.length - new Set(sum.flatMap(x => x.who.map(w => w.split('번')[0]))).size;
    const chips = sum.map((x, i) => x.who.length ? `<span class="att-st mk-${ATT_COLS[i][1] || ''}" data-tip="${esc(x.who.join('\n'))}"><b>${ATT_COLS[i][2]}</b> ${x.who.length}명 · ${x.days}${ATT_COLS[i][0] === '결석' ? '일' : '번'}</span>` : '').join('');
    h = `<div class="att-sum"><span class="hint">이번 달</span>${chips || '<span class="hint">결석·지각·조퇴·결과가 한 번도 없어요.</span>'}<span class="att-st ok"><b>기록 없는 학생</b> ${clean}명</span></div>` + h;
    h += `</tbody><tfoot><tr><td class="nm">결석 인원</td>${sch.map(k => `<td>${dayCount[k] || ''}</td>`).join('')}<td colspan="${ATT_COLS.length}"></td></tr></tfoot></table></div>`;
    $('#att-grid').innerHTML = h;
  }
  renderLedgers();
}
function prevSchoolDay(k){ let d = fromYmd(k); for (let i = 0; i < 20; i++){ d = addDays(d, -1); const x = ymd(d); const w = d.getDay(); if (w !== 0 && w !== 6 && !HOLIDAYS[x]) return x; } return ymd(addDays(fromYmd(k), -1)); }
/* 출석인정결석 중 교외체험학습만 체험학습 대장으로 (감염병·경조사 등은 결석신고서 대장). 글에 체험학습·여행 등이 있으면 체험학습으로 보고, 대장에서 직접 옮길 수도 있어요 */
function isTrip(e){
  if (!e.att || e.att.reason !== '출석인정') return false;
  const d = e.doc || {};
  if (typeof d.trip === 'boolean') return d.trip;
  return /체험\s*학습|여행|견학|현장\s*학습|교외/.test(e.text || '');
}
function ledgerRows(type){
  const all = $('#led-all').checked;
  const {first, last} = monthDays();
  const sy = schoolYearOf(attMonthStart());
  const [lo, hi] = all ? [sy.from, sy.to] : [first, last];
  return attEntries().filter(e => e.att.kind === '결석' && (type === 'trip' ? isTrip(e) : !isTrip(e)))
    .filter(e => e.date <= hi && (e.end || e.date) >= lo)
    .flatMap(e => e.students.map(no => ({e, no})))
    .sort((a, b) => a.e.date < b.e.date ? -1 : a.e.date > b.e.date ? 1 : a.no - b.no);
}
const stuNm = no => { const r = (S.profile.roster || []).find(x => x.no === no); return r ? r.name || '' : ''; };
const entryDays = e => e.end ? schoolDaysBetween(e.date, e.end).length : 1;
const tripTitle = t => String(t || '').replace(/(교외\s*)?체험\s*학습(\s*신청)?/g, '').replace(/^[\s,·:-]+|[\s,·:-]+$/g, '').replace(/\s{2,}/g, ' ');
function renderLedgers(){
  const ae0 = document.activeElement; if (ae0 && ae0.closest('.ledger') && ae0.matches('input[type="text"], textarea')) return;
  const f = (e, k, ph) => `<input type="text" id="lf-${e.id}-${k}" data-led-e="${e.id}" data-led-f="${k}" value="${esc((e.doc || {})[k] ?? (k === 'reason' ? e.text || '' : k === 'title' ? tripTitle(e.text) : ''))}" placeholder="${ph}" aria-label="${ph}">`;
  const ck = (e, k = 'done', l = '서류 완결') => `<input type="checkbox" id="lf-${e.id}-${k}" data-led-e="${e.id}" data-led-f="${k}" ${(e.doc || {})[k] ? 'checked' : ''} aria-label="${l}">`;
  const abs = ledgerRows('abs');
  $('#led-abs').innerHTML = abs.length ? `<div class="tablewrap"><table class="led"><thead><tr><th>번호</th><th>이름</th><th>기간</th><th>일수</th><th>종류</th><th>사유(질병명)</th><th>증빙서류</th><th>제출 완료</th><th>신고서</th></tr></thead><tbody>${abs.map(({e, no}) => `<tr>
    <td class="n">${no}</td><td>${esc(stuNm(no))}</td><td class="n">${mdShort(e.date)}${e.end ? '~' + mdShort(e.end) : ''}</td><td class="n">${entryDays(e)}</td><td>${esc(e.att.reason)}결석</td>
    <td>${f(e, 'reason', '사유')}</td><td>${f(e, 'proof', '진단서·처방전·학부모 의견서')}</td><td class="ck">${ck(e, 'neis', '제출 완료')}</td>
    <td class="n"><button type="button" class="btn small gas-only" data-act="led-form" data-id="${e.id}" data-no="${no}">인쇄</button>${e.att.reason === '출석인정' ? `<button type="button" class="btn small" data-act="led-move" data-id="${e.id}" data-trip="1" title="교외체험학습이면 체험학습 대장으로 옮겨요">체험학습으로</button>` : ''}</td></tr>`).join('')}</tbody></table></div>`
    : '<p class="empty">이 기간에 결석신고서가 필요한 결석이 없어요.</p>';
  const trip = ledgerRows('trip');
  $('#led-trip').innerHTML = trip.length ? `<div class="tablewrap"><table class="led"><thead><tr><th>번호</th><th>이름</th><th>시작일</th><th>종료일</th><th>일수</th><th title="체험 시작 하루 전까지 (주말·공휴일 빼고)">신청 기한</th><th>내용</th><th>보고서 제출</th><th></th></tr></thead><tbody>${trip.map(({e, no}) => `<tr>
    <td class="n">${no}</td><td>${esc(stuNm(no))}</td><td class="n">${mdShort(e.date)}</td><td class="n">${mdShort(e.end || e.date)}</td><td class="n">${entryDays(e)}</td><td class="n">${(() => { const dl = prevSchoolDay(e.date); return `<span class="${dl < ymd(today()) && e.date >= ymd(today()) ? 'neg' : ''}">${mdShort(dl)}(${WD[fromYmd(dl).getDay()]})</span>`; })()}</td>
    <td>${f(e, 'title', '예: 가족여행')}</td><td class="ck">${ck(e, 'report', '보고서 제출')}</td><td class="n"><button type="button" class="btn small" data-act="led-move" data-id="${e.id}" data-trip="0" title="감염병 등 체험학습이 아닌 출석인정결석이면 결석신고서 대장으로 옮겨요">결석신고서로</button></td></tr>`).join('')}</tbody></table></div>`
    : '<p class="empty">이 기간에 체험학습(출석인정결석)이 없어요. 학급일지에 "3번 11/18~20 체험학습 가족여행"처럼 적으면 여기 모여요.</p>';
}
$('#p-att').addEventListener('change', async e => {
  const el = e.target.closest('[data-led-e]'); if (!el){ if (e.target.id === 'led-all') renderLedgers(); return; }
  const v = el.type === 'checkbox' ? el.checked : el.value.trim();
  try { await S.db.doc(PROFILE()).collection('journal').doc(el.dataset.ledE).update({doc:{[el.dataset.ledF]:v}}); } catch (er){ wErr(er, false); }
});
$('#p-att').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('.ledger'))) renderLedgers(); }, 0));
const attShift = n => { const m = attMonthStart(); S.attMonth = new Date(m.getFullYear(), m.getMonth() + n, 1); renderAtt(); };
$('#att-prev').onclick = () => attShift(-1);
$('#att-next').onclick = () => attShift(1);
$('#att-now').onclick = () => { S.attMonth = null; renderAtt(); };
$('#att-csv').onclick = () => {
  const {sch} = monthDays(), ix = attIndex(), m = attMonthStart();
  const rows = [['번호', '이름', ...sch.map(k => `${fromYmd(k).getMonth() + 1}/${fromYmd(k).getDate()}`), ...ATT_COLS.map(c => c[2])]];
  (S.profile.roster || []).forEach(r => {
    const tot = ATT_COLS.map(() => 0);
    const cells = sch.map(k => { const a = ix[r.no + '|' + k]; if (!a) return ''; const ci = ATT_COLS.findIndex(c => c[0] === a.kind && (c[1] === null || c[1] === a.reason)); if (ci >= 0) tot[ci]++; return attLabel(a); });
    rows.push([r.no, r.name || '', ...cells, ...tot.map(n => n || '')]);
  });
  save(`출석부_${m.getFullYear()}-${pad(m.getMonth() + 1)}.csv`, csv(rows));
};
/* 출석부 칸에 마우스를 올리면 바로 뜨는 설명 (누구·날짜·종류·사유) */
(() => {
  let tip = null;
  const hide = () => { if (tip) tip.hidden = true; };
  document.addEventListener('mouseover', e => {
    const el = e.target.closest && e.target.closest('[data-tip]');
    if (!el){ hide(); return; }
    if (!tip){ tip = document.createElement('div'); tip.className = 'tip-pop'; tip.setAttribute('role', 'tooltip'); document.body.appendChild(tip); }
    tip.textContent = el.dataset.tip; tip.hidden = false;
    const r = el.getBoundingClientRect(), w = tip.offsetWidth, h = tip.offsetHeight;
    tip.style.left = Math.max(8, Math.min(r.left + r.width / 2 - w / 2, innerWidth - w - 8)) + 'px';
    tip.style.top = (r.top - h - 8 > 8 ? r.top - h - 8 : r.bottom + 8) + 'px';
  });
  document.addEventListener('scroll', hide, true);
  document.addEventListener('focusin', e => { const el = e.target.closest && e.target.closest('[data-tip]'); if (!el) hide(); });
})();
function attSelHtml(no, k, ix){
  const a = ix[no + '|' + k], v = a ? `${a.kind}|${a.reason}` : '';
  const opts = $('#at-kind').innerHTML.replace('출석 (기록 지우기)', '출석').replace(' (체험학습 등)', '').replace(/ selected(="[^"]*")?/g, '').replace(`value="${v}"`, `value="${v}" selected`);
  return `<select class="att-sel ${v ? 'on' : ''}" data-attsel="${no}" aria-label="${no}번 출결">${opts}</select>`;
}
document.addEventListener('change', async e => {
  const sel = e.target.closest && e.target.closest('[data-attsel]'); if (!sel || !S.uid) return;
  const no = isNaN(+sel.dataset.attsel) ? sel.dataset.attsel : +sel.dataset.attsel, k = S.jDate;
  const rec = attIndex()[no + '|' + k], v = sel.value;
  sel.disabled = true;
  const ok = await attWrite(no, k, rec, v, rec ? rec.e.text || '' : '', rec && rec.e.end ? rec.e.end : '');
  sel.disabled = false;
  if (ok) toast(v ? `${stuName(no)} ${sel.options[sel.selectedIndex].text}으로 적었어요. 사유는 출결 탭에서 더 적을 수 있어요.` : `${stuName(no)} 출석으로 바꿨어요.`);
});
function openAttCell(no, k){
  const rec = attIndex()[no + '|' + k];
  S.attCell = {no, k, rec};
  $('#at-title').textContent = `${stuName(no)} · ${fmtLong(k)}`;
  $('#at-kind').value = rec ? `${rec.kind}|${rec.reason}` : '';
  $('#at-end').value = rec && rec.e.end ? rec.e.end : '';
  $('#at-text').value = rec ? rec.e.text || '' : '';
  const multi = rec && (rec.e.end || (rec.e.students || []).length > 1);
  $('#at-note').textContent = multi ? `이 칸은 ${rec.e.end ? `${mdShort(rec.e.date)}~${mdShort(rec.e.end)} 기간 기록` : '여러 학생이 함께 적힌 기록'}의 일부예요. 바꾸면 ${rec.e.end ? '기간 전체가' : '이 학생 것만'} 바뀌어요.` : '';
  openDlg('#dlg-att');
}
$('#at-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  if (!S.uid || !S.attCell) return;
  const {no, k, rec} = S.attCell;
  if (await attWrite(no, k, rec, $('#at-kind').value, $('#at-text').value.trim(), $('#at-end').value)){ closeDlgs(); toast($('#at-kind').value ? '출결을 적었어요.' : '출석으로 바꿨어요.'); }
});
async function attWrite(no, k, rec, v, text, endV){
  const start = rec && rec.e.end ? rec.e.date : k;
  const end = endV && endV > start ? endV : null;
  const col = S.db.doc(PROFILE()).collection('journal');
  try {
    if (rec){
      const others = (rec.e.students || []).filter(n => n !== no);
      if (!v){
        if (others.length) await col.doc(rec.e.id).update({students:others}); else await col.doc(rec.e.id).delete();
      } else {
        const [kind, reason] = v.split('|');
        if (others.length){
          await col.doc(rec.e.id).update({students:others});
          await col.add({date:start, end, time:null, cat:'출결', text, students:[no], att:{kind, reason}, prio:'보통', imgs:[], done:false, createdAt:Date.now()});
        } else await col.doc(rec.e.id).update({date:start, end, text, att:{kind, reason}, cat:'출결'});
      }
    } else if (v){
      const [kind, reason] = v.split('|');
      await col.add({date:k, end, time:null, cat:'출결', text, students:[no], att:{kind, reason}, prio:'보통', imgs:[], done:false, createdAt:Date.now()});
    }
    return true;
  } catch (e){ wErr(e, false); return false; }
}
function ledgerCsv(type){
  const rows = type === 'abs' ? [['번호', '이름', '시작일', '종료일', '결석일수', '종류', '사유(질병명)', '증빙서류', '제출 완료']] : [['번호', '이름', '시작일', '종료일', '교육과정일수', '내용', '보고서 제출']];
  ledgerRows(type).forEach(({e, no}) => {
    const d = e.doc || {};
    rows.push(type === 'abs'
      ? [no, stuNm(no), e.date, e.end || e.date, entryDays(e), e.att.reason + '결석', d.reason ?? e.text ?? '', d.proof || '', d.neis ? 'O' : '']
      : [no, stuNm(no), e.date, e.end || e.date, entryDays(e), d.title ?? tripTitle(e.text), d.report ? 'O' : '']);
  });
  return rows;
}
function classLabel(){ return `${S.settings.gradeName || ''} ${S.profile.myClass || ''}`.trim(); }
async function teacherName(){ if (!S.user || !S.uid) return ''; try { const p = await S.user.profiles([S.uid]); return (p[S.uid] && p[S.uid].name) || ''; } catch (e){ return ''; } }
async function printLedger(type){
  const rows = ledgerCsv(type), sy = schoolYearOf(attMonthStart()), t = await teacherName();
  const title = type === 'abs' ? '결석신고서 관리대장' : '교외체험학습 대장';
  printDoc(`<div class="pdoc"><h1 style="font-size:18pt;letter-spacing:.1em">${title}</h1><div class="meta"><span>${sy.label} ${esc(classLabel())}</span><span>담임: ${esc(t)}</span></div>
    <table><thead><tr>${rows[0].map(h => `<th>${esc(h)}</th>`).join('')}</tr></thead><tbody>${rows.slice(1).map(r => `<tr>${r.map(c => `<td>${esc(c)}</td>`).join('')}</tr>`).join('') || `<tr><td colspan="${rows[0].length}">기록 없음</td></tr>`}</tbody></table>
    ${type === 'trip' ? '<p style="font-size:9.5pt;margin-top:4mm">비고: 기본 체험학습 일수 초과 시 교감 선생님 확인</p>' : ''}</div>`);
}
async function printAbsenceForm(id, no){
  const e = S.journal.find(x => x.id === id); if (!e) return;
  const d = e.doc || {}, t = await teacherName(), td = today();
  const range = `${fmtLong(e.date)}${e.end ? ' ~ ' + fmtLong(e.end) : ''} (${entryDays(e)}일간)`;
  printDoc(`<div class="pdoc"><h1>결석신고서</h1>
    <table><tr><th style="width:22%">학년 반 번호</th><td>${esc(classLabel())} ${no}번</td><th style="width:14%">이름</th><td>${esc(stuNm(no))}</td></tr>
    <tr><th>결석 기간</th><td colspan="3">${range}</td></tr>
    <tr><th>결석 종류</th><td colspan="3">${esc(e.att.reason)}결석</td></tr>
    <tr><th>결석 사유</th><td colspan="3">${esc(d.reason ?? e.text ?? '')}</td></tr>
    <tr><th>증빙 서류</th><td colspan="3">${esc(d.proof || '')}</td></tr></table>
    <p style="margin-top:8mm;font-size:12pt">위 학생은 위와 같은 사유로 결석하였음을 신고합니다.</p>
    <div class="sign">${td.getFullYear()}년 ${td.getMonth() + 1}월 ${td.getDate()}일<br>보호자: ________________ (서명)</div>
    <div class="box"><b>담임교사 확인</b><br>위 학생은 ( ${esc(d.reason ?? e.text ?? '')} )(으)로 인하여 결석하였음을 확인합니다.</div>
    <div class="sign">담임교사: ${esc(t) || '________________'} (서명)</div>
    <p style="font-size:9pt;margin-top:6mm">※ 학교 규정에 따라 일정 기간 이상 연속 질병결석 시 진단서 또는 소견서를 함께 제출합니다.</p></div>`);
}

/* ---------- 학년 탭 예산 요약 ---------- */
function renderBudget(t){
  const b = t.budget, el = $('#tab-budget');
  if (!b || !(Number(b.total) > 0)){ el.innerHTML = ''; return; }
  const amt = (t.cols || []).find(c => c.id === b.amountCol) || (t.cols || []).find(c => c.type === 'number');
  if (!amt){ el.innerHTML = ''; return; }
  const pur = (t.cols || []).find(c => c.id === b.purposeCol) || (t.cols || []).find(c => c.type === 'text');
  const num = r => Number((r.cells || {})[amt.id]) || 0;
  const total = Number(b.total), spent = S.rows.reduce((a, r) => a + num(r), 0), left = total - spent;
  const pct = Math.min(100, Math.round(spent / total * 100));
  const won = n => n.toLocaleString('ko-KR') + '원';
  const lim = (b.limits || []).map(l => {
    const used = S.rows.filter(r => pur && String((r.cells || {})[pur.id] || '').includes(l.name)).reduce((a, r) => a + num(r), 0);
    const cap = Math.round(total * l.pct / 100);
    return `<div class="limit ${used > cap ? 'over' : ''}"><div class="t"><span>${esc(l.name)} (${l.pct}%)</span><span>${won(used)} / ${won(cap)}</span></div><div class="bar ${used > cap ? 'over' : ''}"><i style="width:${Math.min(100, cap ? Math.round(used / cap * 100) : 0)}%"></i></div></div>`;
  }).join('');
  el.innerHTML = `<div class="budget-sum"><div class="nums"><span>총 예산<b>${won(total)}</b></span><span>쓴 돈<b>${won(spent)}</b></span><span style="color:${left < 0 ? 'var(--danger)' : 'inherit'}">남은 돈<b>${won(left)}</b></span></div>
    <div class="bar ${left < 0 ? 'over' : ''}"><i style="width:${pct}%"></i></div>${lim ? `<div class="limits">${lim}</div>` : ''}${left < 0 ? '<span class="hint" style="color:var(--danger)">총 예산을 넘었어요.</span>' : ''}</div>`;
}
function fillBudgetForm(t){
  const cols = t.cols || [], b = t.budget || {};
  const numCols = cols.filter(c => c.type === 'number' && !c.hidden), txtCols = cols.filter(c => c.type === 'text' && !c.hidden);
  $('#tb-budget').hidden = !numCols.length;
  $('#tb-total').value = b.total || '';
  $('#tb-amt').innerHTML = numCols.map(c => `<option value="${esc(c.id)}" ${c.id === b.amountCol ? 'selected' : ''}>${esc(c.name)}</option>`).join('');
  $('#tb-purpose').innerHTML = txtCols.map(c => `<option value="${esc(c.id)}" ${c.id === b.purposeCol ? 'selected' : ''}>${esc(c.name)}</option>`).join('');
  $('#tb-limits').value = (b.limits || []).map(l => `${l.name} ${l.pct}`).join('\n');
}
function readBudgetForm(){
  if ($('#tb-budget').hidden) return null;
  const total = Number($('#tb-total').value);
  if (!(total > 0)) return null;
  const limits = $('#tb-limits').value.split('\n').map(l => l.trim()).map(l => { const m = l.match(/^(.+?)\s*(\d{1,3})\s*%?$/); return m ? {name:m[1].trim(), pct:Math.min(100, +m[2])} : null; }).filter(Boolean);
  return {total, amountCol:$('#tb-amt').value || null, purposeCol:$('#tb-purpose').value || null, limits};
}

/* ---------- 붙여넣은 표 읽기 (스프레드시트·에듀파인) ---------- */
function pasteRows(text){
  const lines = String(text || '').replace(/\r/g, '').split('\n').filter(l => l.trim());
  const tab = lines.some(l => l.includes('\t'));
  return lines.map(l => (tab ? l.split('\t') : l.trim().split(/\s{2,}/)).map(c => c.replace(/^"|"$/g, '').trim()));
}
function headerMap(row, rules){
  const map = row.map(h => { const k = h.replace(/\s+/g, ' ').trim(); for (const [re, f, not] of rules){ if (re.test(k) && !(not && not.test(k))) return f; } return null; });
  return map.filter(Boolean).length >= 2 ? map : null;
}
const numIn = v => { const n = Number(String(v ?? '').replace(/[,\s원₩]/g, '')); return isFinite(n) ? n : 0; };
const wonS = n => (Math.round(n) || 0).toLocaleString('ko-KR');
const rid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
/* 고치기 ✎ · 지우기 × 아이콘 버튼 (어디서나 같은 모양) */
function IC_E(attrs, t){ t = t || '고치기'; return `<button type="button" class="ic" ${attrs} title="${t}" aria-label="${t.split(' (')[0]}">✎</button>`; }
function IC_X(attrs, armed, t){ t = t || '지우기'; return `<button type="button" class="ic x${armed ? ' armed' : ''}" ${attrs} title="${armed ? '한 번 더 누르면 지워요' : t}" aria-label="${t}">${armed ? '지울까요?' : '×'}</button>`; }
/* 표로 복사: 한글(HWP)은 글만 붙이면 한 칸에 몰아 넣어서, 표 모양(HTML)도 같이 넣어 줘요 */
function tsvHtml(t){
  const rows = String(t).replace(/\n$/, '').split('\n').map(l => l.split('\t'));
  return '<html><body><table border="1" style="border-collapse:collapse">' + rows.map(r => '<tr>' + r.map(c => `<td>${esc(c)}</td>`).join('') + '</tr>').join('') + '</table></body></html>';
}
document.addEventListener('copy', e => {
  if (e.defaultPrevented) return;
  const sel = getSelection(); if (!sel || sel.isCollapsed || !sel.rangeCount) return;
  const a = sel.getRangeAt(0).commonAncestorContainer, el = a.nodeType === 1 ? a : a.parentElement;
  const tb = el && el.closest('table'); if (!tb) return;
  const cellTxt = c => { const f = c.querySelectorAll('input:not([type=checkbox]),select,textarea'); if (f.length) return [...f].map(x => x.tagName === 'SELECT' ? (x.selectedOptions[0] || {}).text || '' : x.value).join(' ').trim(); const ck = c.querySelector('input[type=checkbox]'); if (ck) return ck.checked ? 'O' : ''; return (c.innerText || '').replace(/\s*\n\s*/g, ' ').trim(); };
  const rows = [...tb.rows].filter(tr => sel.containsNode(tr, true)).map(tr => [...tr.cells].filter(c => sel.containsNode(c, true)).map(cellTxt)).filter(r => r.length);
  if (rows.length < 2 && !(rows[0] && rows[0].length > 1)) return;
  const t = rows.map(r => r.join('\t')).join('\n');
  e.preventDefault(); e.clipboardData.setData('text/plain', t); e.clipboardData.setData('text/html', tsvHtml(t));
});
function twoStep(btn, label){
  if (btn.dataset.armed){ return true; }
  btn.dataset.armed = '1'; const old = btn.textContent; btn.textContent = label || '한 번 더'; btn.classList.add('armed');
  setTimeout(() => { if (btn.isConnected){ delete btn.dataset.armed; btn.textContent = old; btn.classList.remove('armed'); } }, 3000);
  return false;
}

/* ---------- 예산 ---------- */
function budCalc(l){
  const o = {base:numIn(l.amount), adj:0, req:0, spent:0};
  (l.logs || []).forEach(g => { const a = numIn(g.amt); if (g.kind === '증액') o.adj += a; else if (g.kind === '감액') o.adj -= a; else if (g.kind === '요구') o.req += a; else o.spent += a; });
  o.cur = o.base + o.adj; o.rest = o.cur - o.req - o.spent; return o;
}
const BUD_HDR = [[/구분|학년.?학급|사용처|사용\s*구분/, 'scope'], [/원가|비목/, 'stat'], [/세부\s*항목/, 'item'], [/세부\s*사업|단위\s*사업/, 'biz'], [/주요\s*활동|활동\s*명|사업\s*명/, 'act'], [/잔액/, 'rest'], [/현액|편성|배정|예산\s*액/, 'amount'], [/요구/, 'req'], [/집행|지출|사용\s*액/, 'spent'], [/^항목$/, 'item']];
const BUD_POS = ['act', 'biz', 'item', 'stat', 'amount', 'rest', 'req'];
const BUD_KIND_LABEL = {집행:'사용 (−)', 증액:'증액 (+)', 감액:'감액 (−)'};
/* 학교에서는 품의와 동시에 집행돼서 요구·집행을 나누지 않고 "사용" 하나로 보여요 (예전 요구 기록도 사용으로) */
const budKindName = k => k === '요구' || k === '집행' ? '사용' : k;
function makeBudget(key){
  const g = key === 'g';
  const st = {filter:'all', open:new Set()};
  const root = $('#bud-' + key);
  /* 나의 공간 예산에는 학년 예산에서 우리 반으로 정한 줄도 같이 보여요 (고치면 학년 예산에 그대로 저장) */
  const gradeMine = () => { const my = clsNo(S.profile.myClass); return my ? (S.budG || []).filter(l => l.scope === '학급' && l.cls && clsNo(l.cls) === my).map(l => Object.assign({}, l, {_g:true})) : []; };
  const list = () => (g ? (S.budG || []) : (S.budM || []).concat(gradeMine())).slice().sort((a, b) => (a.order || a.createdAt || 0) - (b.order || b.createdAt || 0));
  const col = () => g ? S.db.collection('budget') : S.db.doc(PROFILE()).collection('budget');
  const can = () => !!S.db && (g ? S.canWrite : !!S.uid);
  const err = e => wErr(e, g);
  const colOf = id => { const l = ((g ? S.budG : S.budM) || []).find(x => x.id === id) || (g ? null : gradeMine().find(x => x.id === id)); return l && l._g ? S.db.collection('budget') : col(); };
  const nCls = () => Math.max(1, Math.min(20, +S.settings.classCount || 4));
  const sVal = l => l.scope === '학급' ? (g ? (l.cls || '학급') : '학급') : '학년';
  const match = l => { const f = st.filter; if (f === 'all') return true; if (f === '학년') return l.scope !== '학급'; if (f === '학급') return l.scope === '학급'; return l.scope === '학급' && l.cls === f; };
  const scopeOf = v => v === '학년' ? {scope:'학년', cls:null} : v === '학급' ? {scope:'학급', cls:null} : {scope:'학급', cls:v};
  root.innerHTML = `${g ? '' : '<div class="relink bud-gnote" hidden></div>'}<div class="bud-sum"></div>
    <div class="bud-bar"><div class="seg bud-filter" role="group" aria-label="구분 고르기"></div><span class="grow"></span>
      <button type="button" class="btn small primary" data-b="add">+ 예산 줄 추가</button><button type="button" class="btn small" data-b="csv">CSV로 받기</button></div>
    <details class="bud-paste"><summary>에듀파인·스프레드시트에서 붙여넣기</summary>
      <p class="hint">제목 줄까지 함께 복사하면 구분·주요활동·세부사업·세부항목·원가통계비목·예산현액·예산잔액·요구금액 칸을 알아서 찾아요. 제목 없이 붙이면 "주요활동, 세부사업, 세부항목, 원가통계비목, 예산현액, 예산잔액, 요구금액" 순서로 읽어요. 구분 칸이 없으면 지금 고른 구분${g ? '(반)' : ''}으로 들어가요. 현액과 잔액의 차이는 "가져오기 전 집행액"으로 적어 둬요.</p>
      <textarea rows="5" id="bud-${key}-paste" aria-label="붙여넣을 예산 표" placeholder="여기에 Ctrl+V"></textarea>
      <div class="row"><span class="hint bud-info"></span><span class="grow"></span><button type="button" class="btn small primary" data-b="import">표로 넣기</button></div>
    </details>
    <details class="bud-ocr"><summary>에듀파인 품의 화면 캡처로 넣기</summary>
      <p class="hint">품의 화면(예산내역·품목내역)을 캡처해서 아래 칸을 누르고 Ctrl+V로 붙이거나 사진 파일을 골라요. 글자를 읽어서 넣을 내용을 먼저 보여 드려요. 틀린 글자는 고치고 "넣기"를 눌러 주세요. 처음 한 번은 글자 인식 자료를 받느라 10초쯤 걸려요.</p>
      <div class="row"><div class="ocr-drop" tabindex="0" role="button" aria-label="캡처 붙여넣는 곳">여기를 누르고 Ctrl+V</div><button type="button" class="btn small" data-b="ocr-file">사진 파일 고르기</button><input type="file" accept="image/*" class="ocr-file" hidden></div>
      <div class="ocr-out"></div>
    </details>
    <div class="bud-table"></div>
    <details class="bud-wish" open><summary>사야 할 것 <span class="hint wish-n"></span></summary>
      <div class="wish-list"></div>
      <div class="wish-add"><input type="text" id="wi-${key}-n" placeholder="사야 할 것 (예: 이름 자석)" aria-label="사야 할 것"><input type="text" inputmode="numeric" class="amt" id="wi-${key}-p" placeholder="예상 금액" aria-label="예상 금액"><select id="wi-${key}-l" aria-label="쓸 예산 줄"></select><button type="button" class="btn small" data-b="wish-add">더하기</button></div>
      <p class="hint" style="margin:0">"샀어요"를 누르면 고른 예산 줄에 사용으로 들어가 잔액에서 빠져요. 금액은 그때 고칠 수 있어요.</p>
    </details>
    <p class="hint">줄 끝의 "내역"을 열고 쓴 돈(사용)·증액·감액을 적으면 예산현액과 잔액이 저절로 더하고 빠져요.</p>`;
  function renderSum(){
    const all = list();
    const groups = [['all', '전체', all], ['학년', '학년 사용', all.filter(l => l.scope !== '학급')], ['학급', g ? '학급 사용 (모든 반)' : '학급 사용', all.filter(l => l.scope === '학급')]];
    if (g) for (let i = 1; i <= nCls(); i++){ const c = i + '반'; const ls = all.filter(l => l.scope === '학급' && l.cls === c); if (ls.length) groups.push([c, clsLabel(c), ls]); }
    $('.bud-filter', root).innerHTML = groups.map(([v, n, ls]) => `<button type="button" data-filter="${v}" aria-pressed="${st.filter === v}">${n.replace(' (모든 반)', '')} <small>${ls.length}</small></button>`).join('');
    $('.bud-sum', root).innerHTML = groups.slice(0, 3).map(([v, n, ls]) => {
      const t = ls.reduce((a, l) => { const c = budCalc(l); a.cur += c.cur; a.req += c.req; a.spent += c.spent; a.rest += c.rest; return a; }, {cur:0, req:0, spent:0, rest:0});
      const used = t.cur > 0 ? Math.min(100, Math.round((t.req + t.spent) / t.cur * 100)) : 0;
      return `<div class="bud-card ${st.filter === v ? 'on' : ''}"><h3><span>${n}</span><small>${ls.length}줄</small></h3>
        <dl><dt>예산현액</dt><dd>${wonS(t.cur)}</dd><dt>사용액</dt><dd>${wonS(t.req + t.spent)}</dd><dt>예산잔액</dt><dd class="rest ${t.rest < 0 ? 'neg' : ''}">${wonS(t.rest)}원</dd></dl>
        <div class="bar ${t.rest < 0 ? 'over' : ''}" title="쓴 비율 ${used}%"><i style="width:${used}%"></i></div></div>`;
    }).join('');
  }
  function scopeOpts(l){
    const v = sVal(l); let h = `<option value="학년" ${v === '학년' ? 'selected' : ''}>학년</option>`;
    if (g){ if (v === '학급') h += '<option value="학급" selected>학급</option>'; h += '<option value="__all">모든 반 (반마다 같은 금액)</option>'; for (let i = 1; i <= nCls(); i++) h += `<option value="${i}반" ${v === i + '반' ? 'selected' : ''}>${esc(clsLabel(i + '반'))}</option>`; }
    else h += `<option value="학급" ${v === '학급' ? 'selected' : ''}>학급</option>`;
    return h;
  }
  function logsHTML(l, c){
    const logs = (l.logs || []).slice().sort((a, b) => (a.date || '') < (b.date || '') ? -1 : (a.date || '') > (b.date || '') ? 1 : (a.at || 0) - (b.at || 0));
    let bal = c.base;
    const dis = can() ? '' : 'disabled';
    const rows = logs.map(x => {
      const a = numIn(x.amt); bal += x.kind === '증액' ? a : -a;
      return `<tr><td class="n">${esc(x.date ? mdShort(x.date) : '')}</td><td><span class="kind k-${esc(x.kind === '요구' ? '집행' : x.kind)}">${esc(budKindName(x.kind))}</span></td><td>${esc(x.text || '')}</td><td class="calc">${esc(x.calc || '')}</td>
        <td class="n">${x.kind === '증액' ? '+' : '−'}${wonS(a)}</td><td class="n ${bal < 0 ? 'neg' : ''}">${wonS(bal)}</td>
        <td class="act">${can() ? `<button type="button" class="x" data-b="log-del" data-id="${esc(l.id)}" data-log="${esc(x.id)}" aria-label="내역 지우기">×</button>` : ''}</td></tr>`;
    }).join('');
    return `<div class="logs"><table><thead><tr><th>날짜</th><th>종류</th><th>내용</th><th>산출내역</th><th>금액</th><th>남은 돈</th><th></th></tr></thead>
      <tbody><tr class="start"><td></td><td><span class="kind">편성</span></td><td>처음 예산</td><td class="calc"><input type="text" id="bf-${key}-${l.id}-calc" data-id="${esc(l.id)}" data-f="calc" value="${esc(l.calc || '')}" placeholder="예: 130,000원 × 3회 × 1학급" aria-label="처음 예산 산출내역" ${dis}></td><td class="n">${wonS(c.base)}</td><td class="n">${wonS(c.base)}</td><td></td></tr>${rows}</tbody></table>
      ${can() ? `<div class="log-add-box"><h4>돈을 쓰면(품의하면) 여기에 한 줄씩 적어요</h4><div class="log-add">
        <label for="bl-${key}-${l.id}-d">날짜<input type="date" id="bl-${key}-${l.id}-d" value="${ymd(today())}" ${dis}></label>
        <label for="bl-${key}-${l.id}-k">종류<select id="bl-${key}-${l.id}-k">${Object.entries(BUD_KIND_LABEL).map(([k, n]) => `<option value="${k}">${n}</option>`).join('')}</select></label>
        <label for="bl-${key}-${l.id}-t">어디에 썼나요<input type="text" id="bl-${key}-${l.id}-t" placeholder="예: 학년 티셔츠"></label>
        <label for="bl-${key}-${l.id}-c">산출내역<input type="text" id="bl-${key}-${l.id}-c" placeholder="예: 8,000원 × 120벌"></label>
        <label for="bl-${key}-${l.id}-a">금액 (원)<input type="text" inputmode="numeric" id="bl-${key}-${l.id}-a" class="amt" placeholder="예: 960,000"></label>
        <button type="button" class="btn primary" data-b="log-add" data-id="${esc(l.id)}">넣기</button></div>
        <p class="hint" style="margin:0"><b>사용</b> 품의해서 쓴 돈 · <b>증액·감액</b> 예산 자체가 늘거나 줄었을 때. 넣으면 예산잔액에서 저절로 빠져요.</p></div>` : ''}</div>`;
  }
  function renderTable(){
    const ae = document.activeElement;
    if (ae && $('.bud-table', root).contains(ae) && ae.matches('input, select, textarea')) return;
    const ls = list().filter(match);
    /* 비어 있는 에듀파인 칸(세부사업·원가통계비목)은 숨겨요 */
    const showBiz = st.showAll || list().some(l => l.biz), showStat = st.showAll || list().some(l => l.stat);
    const nCol = 8 + (showBiz ? 1 : 0) + (showStat ? 1 : 0);
    const dis = can() ? '' : 'disabled';
    if (!ls.length){ $('.bud-table', root).innerHTML = `<p class="empty">${list().length ? '이 구분에 들어간 예산이 없어요.' : '아직 예산 줄이 없어요. "+ 예산 줄 추가"를 누르거나 에듀파인 표를 붙여 넣어 주세요.'}</p>`; return; }
    const tot = {cur:0, rest:0, req:0, spent:0};
    const body = ls.map(l => {
      const c = budCalc(l); tot.cur += c.cur; tot.rest += c.rest; tot.req += c.req; tot.spent += c.spent;
      const t = f => `<td ${f === 'memo' ? 'class="memo"' : ''}><input type="text" id="bf-${key}-${l.id}-${f}" data-id="${esc(l.id)}" data-f="${f}" value="${esc(l[f] || '')}" aria-label="${{act:'주요활동', biz:'세부사업', item:'세부항목', stat:'원가통계비목', memo:'메모'}[f]}" ${f === 'memo' ? 'placeholder="메모"' : ''} ${dis}></td>`;
      const canSplit = g && can() && l.scope === '학급' && !l.cls;
      const open = st.open.has(l.id);
      return `<tr class="${open ? 'opened' : ''}"><td>${l._g ? `<span class="chip acc" title="학년 예산에서 우리 반으로 정한 줄이에요. 여기서 고치면 학년 예산에도 같이 바뀌어요.">학년 예산 · ${esc(clsLabel(l.cls))}</span>` : `<select id="bf-${key}-${l.id}-scope" data-id="${esc(l.id)}" data-f="scope" aria-label="구분" ${dis}>${scopeOpts(l)}</select>`}</td>${t('act')}${showBiz ? t('biz') : ''}${t('item')}${showStat ? t('stat') : ''}${t('memo')}
        <td class="n"><input type="text" inputmode="numeric" class="amt" id="bf-${key}-${l.id}-amount" data-id="${esc(l.id)}" data-f="amount" value="${wonS(c.base)}" aria-label="처음 예산" ${dis}>${c.adj ? `<small class="adj">${c.adj > 0 ? '+' : '−'}${wonS(Math.abs(c.adj))} → ${wonS(c.cur)}</small>` : ''}</td>
        <td class="n">${wonS(c.req + c.spent)}</td><td class="n rest ${c.rest < 0 ? 'neg' : ''}">${wonS(c.rest)}</td>
        <td class="act"><button type="button" class="btn small ${open ? 'on' : ''}" data-b="open" data-id="${esc(l.id)}" aria-expanded="${open}">내역 ${(l.logs || []).length}${l.calc ? ' · 산출' : ''}</button>${canSplit ? `<button type="button" class="btn small" data-b="split" data-id="${esc(l.id)}" title="반마다 같은 금액으로 한 줄씩 나눠요">반마다</button>` : ''}${can() ? `<button type="button" class="x" data-b="del" data-id="${esc(l.id)}" aria-label="이 줄 지우기">×</button>` : ''}</td></tr>
        ${open ? `<tr class="logrow"><td colspan="${nCol}">${logsHTML(l, c)}</td></tr>` : ''}`;
    }).join('');
    $('.bud-table', root).innerHTML = `<div class="tablewrap"><table class="bud"><thead><tr><th>구분</th><th>주요활동</th>${showBiz ? '<th>세부사업</th>' : ''}<th>세부항목</th>${showStat ? '<th>원가통계비목</th>' : ''}<th>메모</th><th>예산현액</th><th>사용액</th><th>예산잔액</th><th></th></tr></thead>
      <tbody>${body}</tbody><tfoot><tr><td colspan="${nCol - 4}">합계 (${ls.length}줄)${!st.showAll && (!showBiz || !showStat) ? ` <button type="button" class="btn small" data-b="showall" style="margin-left:6px">에듀파인 칸 보이기</button>` : ''}</td><td class="n">${wonS(tot.cur)}</td><td class="n">${wonS(tot.req + tot.spent)}</td><td class="n rest ${tot.rest < 0 ? 'neg' : ''}">${wonS(tot.rest)}</td><td></td></tr></tfoot></table></div>`;
  }
  const wpath = () => g ? 'budgetwish/list' : `data/users/${S.uid}/budgetwish`;
  function listenWish(){
    if (st.wl || !S.db || (!g && !S.uid)) return;
    st.wl = S.db.doc(wpath()).onSnapshot(snap => { if (busy(wpath())) return; st.wish = snap.exists ? (snap.data().items || []) : []; renderWish(); }, () => {});
  }
  const lineName = l => [l.item, l.act, l.biz].filter(Boolean)[0] || '(이름 없는 줄)';
  function renderWish(){
    const w = st.wish || [], ls = list();
    const ae = document.activeElement; if (ae && $('.bud-wish', root).contains(ae) && ae.matches('input, select') && ae.closest('.wish-list')) return;
    const todo = w.filter(x => !x.done), done = w.filter(x => x.done).slice(-8).reverse();
    $('.wish-n', root).textContent = todo.length ? `${todo.length}개 · 예상 ${wonS(todo.reduce((a, x) => a + numIn(x.price), 0))}원` : '';
    const opts = sel => `<option value="">예산 줄 고르기</option>` + ls.map(l => `<option value="${esc(l.id)}" ${sel === l.id ? 'selected' : ''}>${esc(sVal(l))} · ${esc(lineName(l))}</option>`).join('');
    const ls0 = $(`#wi-${key}-l`); if (ls0 && !(ae === ls0)) ls0.innerHTML = opts(ls0.value);
    $('.wish-list', root).innerHTML = (todo.length ? todo.map(x => `<div class="wish"><span class="nm">${esc(x.name)}</span>
      <input type="text" inputmode="numeric" class="amt" id="wp-${key}-${x.id}" data-wish="${x.id}" data-wf="price" value="${x.price ? wonS(numIn(x.price)) : ''}" placeholder="금액" aria-label="${esc(x.name)} 금액">
      <select id="wl-${key}-${x.id}" data-wish="${x.id}" data-wf="line" aria-label="${esc(x.name)} 예산 줄">${opts(x.line)}</select>
      <button type="button" class="btn small primary" data-b="wish-buy" data-id="${x.id}" ${can() ? '' : 'disabled'}>샀어요</button><button type="button" class="x" data-b="wish-del" data-id="${x.id}" aria-label="빼기">×</button></div>`).join('') : '<p class="hint" style="margin:0">살 것을 적어 두면 잊지 않아요.</p>')
      + (done.length ? `<div class="wish-done">${done.map(x => `<span>✓ ${esc(x.name)}${x.price ? ' ' + wonS(numIn(x.price)) + '원' : ''}</span>`).join('')}</div>` : '');
  }
  function putWish(items){ st.wish = items; renderWish(); queueSet(wpath(), () => ({items:(st.wish || []).slice(-200), updatedAt:Date.now()}), g); }
  root.addEventListener('change', e => {
    const el = e.target.closest('[data-wish]'); if (!el) return;
    const items = (st.wish || []).map(x => x.id === el.dataset.wish ? Object.assign({}, x, {[el.dataset.wf]:el.dataset.wf === 'price' ? numIn(el.value) : el.value}) : x);
    putWish(items);
  });
  /* 나의 공간: 학년 예산의 학급 줄이 우리 반에 안 보이는 까닭을 알려 주고 바로 고칠 수 있게 */
  function renderGNote(){
    const box = $('.bud-gnote', root); if (!box) return;
    const my = clsNo(S.profile.myClass), loose = (S.budG || []).filter(l => l.scope === '학급' && !l.cls);
    let h = '';
    if (!my && (S.budG || []).some(l => l.scope === '학급')) h = '<span>위쪽 "몇 반 선생님인가요?"에서 우리 반을 정하면 학년 예산의 우리 반 줄이 여기에도 보여요.</span>';
    else if (loose.length) h = `<span>학년 예산에 반을 정하지 않은 학급 줄이 ${loose.length}개 있어요 (${loose.slice(0, 2).map(l => esc(lineName(l)) + ' ' + wonS(numIn(l.amount)) + '원').join(', ')}). 반마다 나누면 우리 반 몫이 여기 보여요.</span>${S.canWrite ? '<button type="button" class="btn small primary" data-b="g-split">반마다 나누기</button>' : ''}`;
    box.hidden = !h; box.innerHTML = h;
  }
  function render(){ if (!root.isConnected) return; listenWish(); renderGNote(); renderSum(); renderTable(); renderWish(); $$('[data-b="add"], [data-b="import"], [data-b="wish-add"]', root).forEach(b => { b.disabled = !can(); }); }
  const lineOf = id => list().find(l => l.id === id);
  /* 한 줄을 모든 반에 같은 금액으로 한 줄씩 (그 줄은 1반 줄이 돼요) */
  async function splitAll(id){
    const l = (S.budG || []).find(x => x.id === id); if (!l || !S.canWrite) return;
    const col = () => S.db.collection('budget'), nCls = () => Math.max(1, Math.min(20, +S.settings.classCount || 4));
    try {
      for (let i = 2; i <= nCls(); i++){ const c = Object.assign({}, l); delete c.id; c.scope = '학급'; c.cls = i + '반'; c.logs = []; c.order = (l.order || l.createdAt || 0) + i / 100; c.createdAt = Date.now() + i; await col().add(c); }
      await col().doc(id).update({scope:'학급', cls:'1반'});
      toast(`${l.item || l.act || '이 줄'}을(를) ${nCls()}개 반에 같은 금액으로 넣었어요. 반마다 쓴 돈을 따로 적을 수 있어요.`);
    } catch (er){ err(er); }
  }
  async function upd(id, data){ try { await colOf(id).doc(id).update(data); } catch (e){ err(e); } }
  root.addEventListener('change', e => {
    const el = e.target.closest('[data-f]'); if (!el || !can()) return;
    const f = el.dataset.f, id = el.dataset.id;
    if (f === 'scope' && el.value === '__all'){ splitAll(id); return; }
    if (f === 'scope') upd(id, scopeOf(el.value));
    else if (f === 'amount'){ const n = numIn(el.value); el.value = wonS(n); upd(id, {amount:n}); }
    else upd(id, {[f]:el.value.trim()});
  });
  root.addEventListener('focusout', () => setTimeout(() => { const ae = document.activeElement; if (!(ae && $('.bud-table', root).contains(ae) && ae.matches('input, select'))) renderTable(); }, 0));
  root.addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.closest('.log-add')){ e.preventDefault(); const b = $('[data-b="log-add"]', e.target.closest('.log-add')); if (b) b.click(); } });
  root.addEventListener('click', async e => {
    const fb = e.target.closest('[data-filter]'); if (fb){ st.filter = fb.dataset.filter; render(); return; }
    const b = e.target.closest('[data-b]'); if (!b) return;
    const act = b.dataset.b, id = b.dataset.id;
    if (act === 'open'){ st.open.has(id) ? st.open.delete(id) : st.open.add(id); renderTable(); return; }
    if (act === 'showall'){ st.showAll = true; renderTable(); return; }
    if (act === 'csv'){
      const rows = [['구분', '주요활동', '세부사업', '세부항목', '원가통계비목', '메모', '예산현액', '사용액', '예산잔액', '산출내역']];
      const ls = list().filter(match);
      ls.forEach(l => { const c = budCalc(l); rows.push([sVal(l), l.act || '', l.biz || '', l.item || '', l.stat || '', l.memo || '', c.cur, c.req + c.spent, c.rest, l.calc || '']); });
      rows.push([]); rows.push(['내역', '세부항목', '날짜', '종류', '내용', '산출내역', '금액']);
      ls.forEach(l => (l.logs || []).forEach(x => rows.push(['', l.item || l.act || '', x.date || '', budKindName(x.kind), x.text || '', x.calc || '', (x.kind === '증액' ? 1 : -1) * numIn(x.amt)])));
      save(`${g ? '학년' : '우리반'}_예산_${ymd(today())}.csv`, csv(rows)); return;
    }
    if (!can()){ toast(g ? '학년 공간을 고칠 권한이 없어요.' : '로그인한 상태로 열어야 적을 수 있어요.'); return; }
    if (act === 'wish-add'){
      const n = $(`#wi-${key}-n`).value.trim(); if (!n){ toast('살 것을 적어 주세요.'); return; }
      putWish((st.wish || []).concat([{id:rid(), name:n.slice(0, 60), price:numIn($(`#wi-${key}-p`).value), line:$(`#wi-${key}-l`).value, at:Date.now(), by:S.uid}]));
      $(`#wi-${key}-n`).value = ''; $(`#wi-${key}-p`).value = ''; return;
    }
    if (act === 'split'){
      if (!twoStep(b, `${nCls()}개 반으로 나눌까요?`)) return;
      splitAll(id); return;
    }
    if (act === 'g-split'){
      if (!twoStep(b, '나눌까요?')) return;
      for (const l of (S.budG || []).filter(x => x.scope === '학급' && !x.cls)) await BUD.g.splitAll(l.id);
      return;
    }
    if (act === 'wish-del'){ if (!twoStep(b, '빼기?')) return; putWish((st.wish || []).filter(x => x.id !== id)); return; }
    if (act === 'wish-buy'){
      const x = (st.wish || []).find(w => w.id === id); if (!x) return;
      const price = numIn(($(`#wp-${key}-${id}`) || {}).value), lineId = ($(`#wl-${key}-${id}`) || {}).value || x.line;
      if (lineId && price > 0){
        const l = lineOf(lineId);
        if (l){ await upd(lineId, {logs:(l.logs || []).concat([{id:rid(), date:ymd(today()), kind:'집행', text:x.name, amt:price, at:Date.now(), by:S.uid}])}); }
      }
      putWish((st.wish || []).map(w => w.id === id ? Object.assign({}, w, {done:true, price, line:lineId, doneAt:Date.now()}) : w));
      toast(lineId && price > 0 ? `${x.name} ${wonS(price)}원을 사용으로 적었어요.` : `${x.name}을(를) 산 것으로 표시했어요. 금액과 예산 줄을 고르면 잔액에서도 빠져요.`);
      return;
    }
    if (act === 'add'){
      const sc = st.filter === 'all' || st.filter === '학년' ? {scope:'학년', cls:null} : scopeOf(st.filter);
      try { await col().add(Object.assign({act:'', biz:'', item:'', stat:'', amount:0, logs:[], createdAt:Date.now(), createdBy:S.uid}, sc)); } catch (er){ err(er); }
    } else if (act === 'del'){
      if (!twoStep(b, '지울까요?')) return;
      try { await colOf(id).doc(id).delete(); st.open.delete(id); toast('예산 줄을 지웠어요.'); } catch (er){ err(er); }
    } else if (act === 'log-add'){
      const l = lineOf(id); if (!l) return;
      const p = `#bl-${key}-${id}-`;
      const amt = numIn($(p + 'a').value), text = $(p + 't').value.trim(), kind = $(p + 'k').value, date = $(p + 'd').value || ymd(today());
      if (!(amt > 0)){ toast('금액을 적어 주세요.'); $(p + 'a').focus(); return; }
      const calc = (($(p + 'c') || {}).value || '').trim();
      const logs = (l.logs || []).concat([Object.assign({id:rid(), date, kind, text, amt, at:Date.now(), by:S.uid}, calc ? {calc} : {})]);
      b.blur(); await upd(id, {logs});
      const c = budCalc(Object.assign({}, l, {logs}));
      toast(`${kind === '증액' ? '+' : '−'}${wonS(amt)}원 → 남은 돈 ${wonS(c.rest)}원`);
    } else if (act === 'log-del' || act === 'settle'){
      const l = lineOf(id); if (!l) return;
      if (act === 'log-del' && !twoStep(b, '지울까요?')) return;
      const logs = act === 'log-del' ? (l.logs || []).filter(x => x.id !== b.dataset.log) : (l.logs || []).map(x => x.id === b.dataset.log ? Object.assign({}, x, {kind:'집행', settledAt:Date.now()}) : x);
      b.blur(); await upd(id, {logs});
    } else if (act === 'import'){
      const rows = pasteRows($(`#bud-${key}-paste`).value);
      if (!rows.length){ toast('붙여 넣은 표가 없어요.'); return; }
      let map = headerMap(rows[0], BUD_HDR), data = rows;
      if (map) data = rows.slice(1);
      const def = st.filter === 'all' ? {scope:'학년', cls:null} : scopeOf(st.filter);
      const items = [];
      data.forEach(r => {
        if (r.some(c => /^(합\s*계|소\s*계|총\s*계|계)$/.test(c))) return;
        let m = map;
        if (!m){ const lead = /^(학년|학급|\d{1,2}\s*반)$/.test(r[0] || ''); m = (lead ? ['scope'] : []).concat(BUD_POS); }
        const o = {}; m.forEach((f, i) => { if (f && r[i] !== undefined && r[i] !== '') o[f] = r[i]; });
        if (!o.act && !o.biz && !o.item && !o.stat && !numIn(o.amount)) return;
        let sc = def;
        if (o.scope){ const cm = o.scope.match(/(\d{1,2})\s*반/); sc = cm ? (g ? {scope:'학급', cls:`${+cm[1]}반`} : {scope:'학급', cls:null}) : /학급|반/.test(o.scope) ? {scope:'학급', cls:null} : {scope:'학년', cls:null}; }
        const amount = numIn(o.amount), req = numIn(o.req), logs = [], d = ymd(today());
        if (req > 0) logs.push({id:rid(), date:d, kind:'집행', text:'가져온 요구금액', amt:req, at:Date.now()});
        if (o.spent !== undefined && numIn(o.spent) > 0) logs.push({id:rid(), date:d, kind:'집행', text:'가져온 집행액', amt:numIn(o.spent), at:Date.now()});
        else if (o.rest !== undefined){ const used = amount - numIn(o.rest) - req; if (used > 0) logs.push({id:rid(), date:d, kind:'집행', text:'이전 사용액', amt:used, at:Date.now()}); else if (used < 0) logs.push({id:rid(), date:d, kind:'증액', text:'가져온 잔액에 맞춤', amt:-used, at:Date.now()}); }
        items.push(Object.assign({act:o.act || '', biz:o.biz || '', item:o.item || '', stat:o.stat || '', amount, logs, createdBy:S.uid}, sc));
      });
      if (!items.length){ $('.bud-info', root).textContent = '읽을 수 있는 줄이 없어요. 스프레드시트에서 칸째로 복사해 주세요.'; return; }
      b.disabled = true; let ok = 0; const t0 = Date.now();
      for (const it of items){ try { await col().add(Object.assign(it, {createdAt:t0 + ok, order:t0 + ok})); ok++; } catch (er){ err(er); break; } }
      b.disabled = false;
      if (ok){ $(`#bud-${key}-paste`).value = ''; $('.bud-info', root).textContent = ''; toast(`예산 ${ok}줄을 넣었어요.`); $('.bud-paste', root).open = false; }
    }
  });
  /* ---- 품의 화면 캡처 → 글자 읽기 → 확인 후 넣기 ---- */
  const ocrOut = () => $('.ocr-out', root);
  async function ocrRun(blob){
    if (!can()){ toast(g ? '학년 공간을 고칠 권한이 없어요.' : '로그인한 상태로 열어야 적을 수 있어요.'); return; }
    const out = ocrOut(); st.ocrImg = URL.createObjectURL(blob);
    out.innerHTML = `<div class="ocr-wait"><img src="${st.ocrImg}" alt="붙인 캡처"><p class="hint" aria-live="polite">글자를 읽는 중이에요… <span class="ocr-pct"></span></p></div>`;
    try {
      const data = await ocrImage(blob, m => { const sp = $('.ocr-pct', out); if (sp && m && m.progress != null) sp.textContent = `${m.status === 'recognizing text' ? '읽는 중' : '준비 중'} ${Math.round(m.progress * 100)}%`; });
      st.ocr = parseEdufine(data.text || '');
      st.ocr.raw = data.text || '';
      renderOcr();
    } catch (er){
      console.error(er);
      out.innerHTML = '<p class="hint" style="color:var(--danger)">글자 인식을 불러오지 못했어요. 인터넷 연결을 확인하고 다시 붙여 주세요. 학교 앱(구글)에서 열어야 돼요.</p>';
    }
  }
  function ocrMatch(o){
    const nz = t => String(t || '').replace(/[\s·\[\]()]/g, '');
    const keys = [o.item, o.biz, o.calc].map(nz).filter(x => x.length >= 2);
    let best = null, bs = 0;
    list().forEach(l => { const ns = [l.item, l.act, l.biz, l.memo].map(nz).filter(Boolean); let sc = 0; keys.forEach(k => ns.forEach(n => { if (n === k) sc = Math.max(sc, 3); else if (n.includes(k) || k.includes(n)) sc = Math.max(sc, 2); else if (n.length === k.length && n.length >= 4 && [...n].filter((ch, i) => ch !== k[i]).length <= 1) sc = Math.max(sc, 2); })); if (o.cur && budCalc(l).cur === o.cur) sc += 1; if (sc > bs){ bs = sc; best = l; } });
    return bs >= 2 ? best : null;
  }
  function renderOcr(){
    const o = st.ocr, out = ocrOut(); if (!o) return;
    const m = ocrMatch(o.line || {}), lineOpts = `<option value="__new" ${m ? '' : 'selected'}>새 예산 줄 만들기</option>` + list().map(l => `<option value="${esc(l.id)}" ${m && m.id === l.id ? 'selected' : ''}>${esc(sVal(l))} · ${esc(lineName(l))} (잔액 ${wonS(budCalc(l).rest)}원)</option>`).join('');
    const L = o.line || {}, inp = (k, v, ph, cls) => `<input type="text" class="${cls || ''}" data-ocr="${k}" value="${esc(v ?? '')}" placeholder="${ph}" aria-label="${ph}">`;
    const items = o.items.length ? o.items : [{text:L.calc || L.item || '', calc:'', amt:L.req || 0}];
    out.innerHTML = `<div class="ocr-res"><img src="${st.ocrImg}" alt="붙인 캡처">
      <div class="ocr-form">
        <h4>어느 예산 줄에 넣을까요?</h4>
        <select data-ocr="line">${lineOpts}</select>
        <div class="ocr-new" ${m ? 'hidden' : ''}><div class="ocr-grid">
          <label>세부사업${inp('biz', L.biz, '세부사업')}</label><label>세부항목${inp('item', L.item, '세부항목')}</label><label>원가통계비목${inp('stat', L.stat, '원가통계비목')}</label>
          <label>예산현액${inp('cur', L.cur ? wonS(L.cur) : '', '예산현액', 'amt')}</label><label>예산잔액 (이번 품의 뒤)${inp('rest', L.rest != null ? wonS(L.rest) : '', '예산잔액', 'amt')}</label></div>
          <p class="hint" style="margin:0">현액에서 잔액과 이번 품의 금액을 뺀 돈은 "이전 사용액"으로 적어 둬요.</p></div>
        ${L.rest != null ? `<label class="row hint ocr-sync" ${m ? '' : 'hidden'}><input type="checkbox" data-ocr="sync" checked> 넣은 뒤 잔액을 에듀파인 잔액 ${wonS(L.rest)}원에 맞추기 (모자라는 만큼 "이전 사용액"으로 적어요)</label>` : ''}
        <h4>품의 내용 <span class="hint">사용으로 들어가 잔액에서 빠져요.</span></h4>
        <div class="ocr-items">${items.map((it, i) => `<div class="ocr-it" data-i="${i}"><input type="checkbox" data-ocr-on checked aria-label="이 품목 넣기">${inp('text', it.text, '내용')}${inp('calc', it.calc, '산출내역 (예: 25,000원 × 4)')}${inp('amt', it.amt ? wonS(it.amt) : '', '금액', 'amt')}</div>`).join('')}</div>
        <div class="row"><label class="hint" for="ocr-date-${key}">날짜</label><input type="date" id="ocr-date-${key}" data-ocr="date" value="${ymd(today())}" style="width:auto"><span class="grow"></span><button type="button" class="btn" data-b="ocr-cancel">그만두기</button><button type="button" class="btn primary" data-b="ocr-save">넣기</button></div>
        <details><summary class="hint">읽은 글자 그대로 보기</summary><pre class="ocr-raw">${esc(o.raw)}</pre></details>
      </div></div>`;
  }
  root.addEventListener('change', e => { if (e.target.matches('[data-ocr="line"]')){ const nw = $('.ocr-new', root), sy = $('.ocr-sync', root); if (nw) nw.hidden = e.target.value !== '__new'; if (sy) sy.hidden = e.target.value === '__new'; } });
  root.addEventListener('paste', e => {
    if (!e.target.closest('.ocr-drop')) return;
    const f = [...(e.clipboardData || {}).items || []].find(x => x.type && x.type.startsWith('image/'));
    if (!f){ toast('캡처한 사진이 없어요. 화면을 캡처한 뒤 붙여 주세요.'); return; }
    e.preventDefault(); ocrRun(f.getAsFile());
  });
  root.addEventListener('change', e => { if (e.target.matches('.ocr-file') && e.target.files[0]) ocrRun(e.target.files[0]); });
  root.addEventListener('click', async e => {
    const b = e.target.closest('[data-b]'); if (!b) return;
    if (b.dataset.b === 'ocr-file'){ const fi = $('.ocr-file', root); fi.value = ''; fi.click(); return; }
    if (b.dataset.b === 'ocr-cancel'){ st.ocr = null; ocrOut().innerHTML = ''; return; }
    if (b.dataset.b !== 'ocr-save' || !st.ocr) return;
    const f = $('.ocr-form', root), v = k => (($(`[data-ocr="${k}"]`, f) || {}).value || '').trim();
    const date = v('date') || ymd(today()), kind = '집행';
    const its = $$('.ocr-it', f).filter(r => $('[data-ocr-on]', r).checked).map(r => ({text:($('[data-ocr="text"]', r).value || '').trim(), calc:($('[data-ocr="calc"]', r).value || '').trim(), amt:numIn($('[data-ocr="amt"]', r).value)})).filter(x => x.amt > 0);
    if (!its.length){ toast('넣을 품목 금액이 없어요. 금액을 적어 주세요.'); return; }
    const logs = its.map((x, i) => Object.assign({id:rid(), date, kind, text:x.text, amt:x.amt, at:Date.now() + i, by:S.uid}, x.calc ? {calc:x.calc} : {}));
    const sum = its.reduce((a, x) => a + x.amt, 0);
    b.disabled = true;
    try {
      if (v('line') === '__new'){
        const cur = numIn(v('cur')), rest = v('rest') === '' ? null : numIn(v('rest'));
        const pre = [];
        if (cur > 0 && rest != null){ const used = cur - rest - sum; if (used > 0) pre.push({id:rid(), date, kind:'집행', text:'이전 사용액', amt:used, at:Date.now() - 1}); }
        const sc = st.filter === 'all' || st.filter === '학년' ? {scope:'학년', cls:null} : scopeOf(st.filter);
        await col().add(Object.assign({act:'', biz:v('biz'), item:v('item'), stat:v('stat'), amount:cur, logs:pre.concat(logs), createdBy:S.uid, createdAt:Date.now(), order:Date.now()}, sc));
        toast(`새 예산 줄을 만들고 품의 ${wonS(sum)}원을 넣었어요.`);
      } else {
        const l = lineOf(v('line')); if (!l) return;
        let all = (l.logs || []).concat(logs);
        const sy = $('[data-ocr="sync"]', f), er = st.ocr.line && st.ocr.line.rest;
        if (sy && sy.checked && er != null){ const gap = budCalc(Object.assign({}, l, {logs:all})).rest - er; if (gap > 0) all = all.concat([{id:rid(), date, kind:'집행', text:'에듀파인 잔액에 맞춘 이전 사용액', amt:gap, at:Date.now() - 1, by:S.uid}]); }
        await upd(l.id, {logs:all});
        const c = budCalc(Object.assign({}, l, {logs:all}));
        toast(`${lineName(l)}에 ${wonS(sum)}원을 넣었어요 → 남은 돈 ${wonS(c.rest)}원`);
      }
      st.ocr = null; ocrOut().innerHTML = '';
    } catch (er){ err(er); }
    b.disabled = false;
  });
  return {render, splitAll};
}
/* 글자 인식 (tesseract.js, 처음 쓸 때만 불러와요) */
let tessP = null;
function loadTess(){
  if (window.Tesseract) return Promise.resolve(window.Tesseract);
  return tessP = tessP || new Promise((res, rej) => { const sc = document.createElement('script'); sc.src = 'https://cdn.jsdelivr.net/npm/tesseract.js@5.1.1/dist/tesseract.min.js'; sc.onload = () => window.Tesseract ? res(window.Tesseract) : rej(new Error('tess')); sc.onerror = () => { tessP = null; rej(new Error('load')); }; document.head.appendChild(sc); });
}
async function ocrImage(blob, onProg){
  const T = await loadTess();
  const bmp = await createImageBitmap(blob), k = bmp.width < 1600 ? 2 : 1;
  const cv = document.createElement('canvas'); cv.width = bmp.width * k; cv.height = bmp.height * k;
  const cx = cv.getContext('2d'); cx.imageSmoothingQuality = 'high'; cx.drawImage(bmp, 0, 0, cv.width, cv.height);
  const id = cx.getImageData(0, 0, cv.width, cv.height), d = id.data;
  for (let i = 0; i < d.length; i += 4){ const y = .299 * d[i] + .587 * d[i + 1] + .114 * d[i + 2]; d[i] = d[i + 1] = d[i + 2] = y; }
  cx.putImageData(id, 0, 0);
  const w = await T.createWorker(['kor', 'eng'], 1, {logger:onProg || (() => {})});
  try { await w.setParameters({preserve_interword_spaces:'1', tessedit_pageseg_mode:'6'}); const r = await w.recognize(cv); return r.data; } finally { w.terminate(); }
}
/* 에듀파인 품의 화면 글자 → 예산 줄 1개 + 품목들 */
function parseEdufine(text){
  const norm = t => t.replace(/(\d)\s*[,.]\s*(\d{3})(?!\d)/g, '$1$2').replace(/(\d)\s*[,.]\s*(\d{3})(?!\d)/g, '$1$2');
  const lines = String(text || '').split(/\n/).map(x => x.replace(/[|｜]/g, '  ').trim()).filter(Boolean);
  const out = {line:null, items:[]};
  const korSegs = l => l.replace(/[\d,.]+/g, '  ').split(/\s{2,}|\t/).map(x => x.replace(/^[^가-힣\[(A-Za-z]+|[^가-힣\])A-Za-z]+$/g, '').trim()).filter(x => /[가-힣]{2,}/.test(x) && !/^(선택|합계|상태|순번)$/.test(x));
  for (const raw of lines){
    if (/합\s*계|소\s*계/.test(raw)) continue;
    if (/세부사업|원가통계|예산현액|예상단가|예상금액|품목내역|예산내역/.test(raw) && !/\d{3}/.test(norm(raw))) continue;
    const l = norm(raw), nums = (l.match(/\d+/g) || []).map(Number);
    if (!/[가-힣]{2,}/.test(l)) continue;
    /* 품목: 수량 × 단가 = 금액 이 맞는 세 수 */
    let hit = null;
    for (let i = nums.length - 3; i >= 0 && !hit; i--){ const [q, pz, a] = nums.slice(i, i + 3); if (q > 0 && q < 100000 && pz >= 10 && a >= 10 && Math.abs(q * pz - a) <= 1) hit = {q, p:pz, a}; }
    if (hit){
      const segs = korSegs(raw).filter(x => !/^\d/.test(x)); const txt = (segs[0] || '').trim();
      out.items.push({text:txt, calc:`${wonS(hit.p)}원 × ${hit.q}`, amt:hit.a}); continue;
    }
    const big = nums.filter(n => n >= 1000);
    if (!out.line && big.length >= 3){
      /* 세부사업잔액 · 예산현액 · 예산잔액 · 요구금액 (끝자리를 잘못 읽어 요구금액이 빠지는 일이 있어요) */
      let cur, rest, req;
      if (big.length >= 4) [cur, rest, req] = big.slice(-3);
      else if (big[0] > big[1] * 5) [cur, rest] = big.slice(1);
      else [cur, rest, req] = big;
      const segs = korSegs(raw);
      const L = {cur, rest, req};
      const calc = segs.find(x => /^\[|\]/.test(x)); if (calc) L.calc = calc;
      const stat = segs.find(x => x !== calc && /(비|수당|여비|재료비|운영비|추진비)$/.test(x) && /업무|운영|추진|재료|수당|여비|일반|교육/.test(x)); if (stat) L.stat = stat;
      const rest2 = segs.filter(x => x !== calc && x !== stat);
      if (rest2.length >= 2){ L.biz = rest2[0]; L.item = rest2[1]; } else if (rest2.length === 1) L.item = rest2[0];
      out.line = L; continue;
    }
    /* 수량·단가를 못 읽었어도 금액이 있으면 품목으로 */
    if (out.line && big.length >= 1 && big.length <= 2){ const segs = korSegs(raw).filter(x => !/^\d/.test(x)); if (segs[0]) out.items.push({text:segs[0], calc:'', amt:big[big.length - 1]}); }
  }
  if (out.line && !out.line.req && out.items.length) out.line.req = out.items.reduce((a, x) => a + x.amt, 0);
  return out;
}

/* ---------- 명부 ---------- */
const ROS_F = [['no', '번호'], ['name', '이름'], ['sex', '성별'], ['birth', '생년월일'], ['prev', '이전 학년반'], ['guardian', '보호자'], ['phone', '보호자 연락처'], ['addr', '주소'], ['note', '비고']];
const ROS_HDR = [[/^(출석\s*)?번호$|^번$|^No\.?$/i, 'no'], [/연락처|전화|휴대폰|핸드폰|폰/, 'phone', /학생|본인/], [/보호자|학부모|부모|관계/, 'guardian', /연락|전화|폰/], [/성명|이름|학생명|^학생$/, 'name'], [/성별/, 'sex'], [/생년월일|생일|출생/, 'birth'], [/이전|작년|전\s*학년|원\s*소속|구\s*반/, 'prev'], [/^(현재\s*)?반$|현재\s*반|새\s*반|배정\s*반|^학반$|^학년\s*반$/, 'cls'], [/주소/, 'addr'], [/비고|메모|특이/, 'note']];
const ROS_MAX = 6;
function normBirth(s){
  s = String(s || '').trim(); if (!s) return '';
  const d = s.replace(/\D/g, ''); let y, m, dd;
  const p = s.match(/(\d{2,4})\s*[.\-\/년]\s*(\d{1,2})\s*[.\-\/월]\s*(\d{1,2})/);
  if (p){ y = p[1]; m = p[2]; dd = p[3]; }
  else if (d.length === 8){ y = d.slice(0, 4); m = d.slice(4, 6); dd = d.slice(6); }
  else if (d.length === 6){ y = d.slice(0, 2); m = d.slice(2, 4); dd = d.slice(4); }
  else return s;
  if (y.length === 2) y = (+y > 50 ? '19' : '20') + y;
  return `${y}.${pad(+m)}.${pad(+dd)}`;
}
function normPhone(s){ s = String(s || '').trim(); const d = s.replace(/\D/g, ''); if (/^0\d{9,10}$/.test(d)) return d.length === 11 ? `${d.slice(0, 3)}-${d.slice(3, 7)}-${d.slice(7)}` : d.startsWith('02') ? `02-${d.slice(2, 6)}-${d.slice(6)}` : `${d.slice(0, 3)}-${d.slice(3, 6)}-${d.slice(6)}`; return s; }
const normSex = s => /^(남|남자|M|male)$/i.test(String(s).trim()) ? '남' : /^(여|여자|F|female)$/i.test(String(s).trim()) ? '여' : String(s || '').trim();
const clsNo = s => { s = clsCanon(s) || String(s || ''); const m = s.match(/(\d{1,2})\s*반/) || s.match(/\d+\s*[-–.]\s*(\d{1,2})\s*$/) || s.match(/^\s*(\d{1,2})\s*$/); return m ? +m[1] : null; };
function guessCell(o, c){
  const v = c.trim(); if (!v) return;
  if (o.no == null && /^\d{1,2}$/.test(v)) o.no = +v;
  else if (!o.sex && /^(남|여|남자|여자)$/.test(v)) o.sex = normSex(v);
  else if (!o.phone && /^0\d{1,2}[-.\s]?\d{3,4}[-.\s]?\d{4}$/.test(v)) o.phone = normPhone(v);
  else if (!o.birth && (/^(\d{2}|\d{4})[.\-\/]\s*\d{1,2}[.\-\/]\s*\d{1,2}\.?$/.test(v) || /^\d{6}$|^(19|20)\d{6}$/.test(v) || /\d{4}년\s*\d{1,2}월/.test(v))) o.birth = normBirth(v);
  else if (!o.prev && (/^\d\s*[-–]\s*\d{1,2}$/.test(v) || /\d\s*학년\s*\d{1,2}\s*반/.test(v) || /^\d{1,2}\s*반$/.test(v) || (o.name && /^[가-힣A-Za-z0-9\s]{1,12}반$/.test(v)))) o.prev = v;
  else if (!o.name && /^[가-힣]{2,5}$|^[A-Za-z][A-Za-z .'-]{1,30}$/.test(v)) o.name = v;
  else if (!o.guardian && /^[가-힣]{2,5}\s*\((부|모|조부|조모|보호자|어머니|아버지)\)$|^(어머니|아버지|엄마|아빠|부|모)\s*[가-힣]{2,5}$/.test(v)) o.guardian = v;
  else if (!o.prev && o.name && /^[가-힣]{1,8}$/.test(v) && !o.guardian) o.prev = v;
  else o.note = o.note ? o.note + ' ' + v : v;
}
function parseRosterPaste(text){
  const rows = pasteRows(text); if (!rows.length) return {list:[], extra:[], hasCls:false};
  const map = headerMap(rows[0], ROS_HDR);
  const extra = [];
  if (map) rows[0].forEach((h, i) => { if (!map[i] && h.trim()) extra.push(h.trim()); });
  const list = (map ? rows.slice(1) : rows).map(r => {
    const o = {};
    if (map) r.forEach((c, i) => {
      const f = map[i], v = (c || '').trim(); if (!v) return;
      if (!f){ const h = rows[0][i].trim(); if (h){ o.x = o.x || {}; o.x[h] = v; } return; }
      if (f === 'no'){ const n = parseInt(v, 10); if (isFinite(n)) o.no = n; }
      else if (f === 'birth') o.birth = normBirth(v);
      else if (f === 'phone') o.phone = normPhone(v);
      else if (f === 'sex') o.sex = normSex(v);
      else if (f === 'cls') o.cls = clsNo(v);
      else o[f] = v;
    });
    else r.forEach(c => guessCell(o, c));
    return o;
  }).filter(o => o.name || o.no != null);
  return {list, extra, hasCls:!!(map && map.includes('cls'))};
}
function mergeStudents(cur, inc, replace){
  const out = replace ? [] : cur.map(s => Object.assign({}, s, s.x ? {x:Object.assign({}, s.x)} : {}));
  inc.forEach(s0 => {
    const s = Object.assign({}, s0); delete s.cls;
    const hit = (s.no != null && out.find(o => o.no === s.no && (!s.name || !o.name || o.name === s.name))) || (s.name && out.find(o => o.name === s.name));
    if (hit){ Object.keys(s).forEach(k => { if (k === 'x') hit.x = Object.assign({}, hit.x || {}, s.x); else if (s[k] !== '' && s[k] != null) hit[k] = s[k]; }); }
    else out.push(Object.assign({id:rid()}, s));
  });
  return sortStu(out);
}
const sortStu = a => a.slice().sort((p, q) => (p.no ?? 999) - (q.no ?? 999) || String(p.name || '').localeCompare(String(q.name || ''), 'ko'));
const ROS_SIG_F = ['no', 'name', 'sex', 'birth', 'prev', 'guardian', 'phone', 'addr', 'note'];
function rosterSig(list){ return JSON.stringify(sortStu(list || []).map(s => ROS_SIG_F.map(f => s[f] ?? '').concat([JSON.stringify(s.x || {})]))); }
function gradeClass(n){ const d = (S.rosG || {})['c' + n] || {}; return {students:d.students || [], extra:d.extra || []}; }
const stripId = l => (l || []).map(s => { const o = JSON.parse(JSON.stringify(s)); delete o.id; return o; });
function rosterGradeToMine(n){
  if (!n || !S.uid) return;
  const src = gradeClass(n), old = S.profile.roster || [];
  S.profile.roster = sortStu(stripId(src.students).map(s => { const o = old.find(x => x.no === s.no && (!s.name || !x.name || x.name === s.name)); return Object.assign({id:o && o.id || rid()}, s); }));
  S.profile.rosterExtra = [...new Set((S.profile.rosterExtra || []).concat(src.extra))];
  saveProfile(); renderHeader();
}
function rosterMineToGrade(n){
  if (!n || !S.canWrite || !S.db) return;
  const ex = [...new Set(gradeClass(n).extra.concat(S.profile.rosterExtra || []))];
  const list = sortStu(stripId(S.profile.roster || []).map(s => Object.assign({id:rid()}, s)));
  S.rosG = S.rosG || {}; S.rosG['c' + n] = {id:'c' + n, students:list, extra:ex, updatedAt:Date.now()};
  queueSet('roster/c' + n, () => ({students:S.rosG['c' + n].students, extra:S.rosG['c' + n].extra, cls:n, updatedAt:Date.now(), updatedBy:S.uid}), true);
}
let rosSyncT;
function rosterAutoSync(from){
  if (S.arc || !S.profile.rosterSync) return;
  const n = clsNo(S.profile.myClass); if (!n) return;
  clearTimeout(rosSyncT);
  rosSyncT = setTimeout(() => {
    if (rosterSig(S.profile.roster || []) === rosterSig(gradeClass(n).students)) return;
    if (from === 'mine') rosterMineToGrade(n); else rosterGradeToMine(n);
    if (ROS.g) ROS.g.render(); if (ROS.m) ROS.m.render();
  }, 800);
}
function makeRoster(key){
  const g = key === 'g';
  const st = {cls:null};
  const root = $('#ros-' + key);
  const nCls = () => Math.max(1, Math.min(ROS_MAX, +S.settings.classCount || 4));
  const curCls = () => { if (!st.cls){ const m = clsNo(S.profile.myClass); st.cls = m && m <= nCls() ? m : 1; } return Math.min(st.cls, nCls()); };
  const path = n => 'roster/c' + n;
  const get = n => {
    if (g){ const d = (S.rosG || {})['c' + (n || curCls())] || {}; const st0 = (d.students || []).map(s => Object.assign({}, s)); st0.forEach(s => { if (!s.id) s.id = 'k' + (s.no ?? '') + (s.name || ''); }); return {students:st0, extra:(d.extra || []).slice()}; }
    const r = S.profile.roster || []; r.forEach(s => { if (!s.id) s.id = rid(); });
    return {students:r, extra:S.profile.rosterExtra || []};
  };
  const can = () => !!S.db && (g ? S.canWrite : !!S.uid);
  function put(data, n){
    data.students = sortStu(data.students);
    if (g){
      n = n || curCls();
      S.rosG = S.rosG || {}; S.rosG['c' + n] = Object.assign({id:'c' + n}, data, {updatedAt:Date.now()});
      queueSet(path(n), () => ({students:S.rosG['c' + n].students, extra:S.rosG['c' + n].extra || [], cls:n, updatedAt:Date.now(), updatedBy:S.uid}), true);
      if (n === clsNo(S.profile.myClass)) rosterAutoSync('grade');
    } else {
      S.profile.roster = data.students; S.profile.rosterExtra = data.extra;
      saveProfile(); renderHeader();
      rosterAutoSync('mine');
    }
  }
  root.innerHTML = `${g ? `<div class="ros-cls seg" role="group" aria-label="반 고르기"></div>` : ''}
    <div class="ros-bar"><span class="ros-count hint"></span><span class="grow"></span>
      ${g ? '' : '<button type="button" class="btn small" data-b="from-grade">학년 명부에서 우리 반 가져오기</button>'}
      ${g ? '<button type="button" class="btn small" data-b="moves">전입·전출</button>' : ''}<button type="button" class="btn small primary" data-b="add">+ 학생 추가</button>
      <details class="ros-cols"><summary class="btn small">칸 정리</summary><div class="ros-colpick"></div></details>
      <button type="button" class="btn small" data-b="csv">${g ? '이 반 CSV' : 'CSV로 받기'}</button>${g ? '<button type="button" class="btn small" data-b="csv-all">학년 전체 CSV</button>' : ''}</div>
    <details class="ros-paste"><summary>스프레드시트에서 붙여넣기</summary>
      <p class="hint">나이스·스프레드시트에서 제목 줄까지 칸째로 복사해 붙이면 번호·이름·성별·생년월일·이전 학년반·보호자·보호자 연락처·주소·비고 칸을 알아서 찾고, 처음 보는 제목은 새 열로 만들어요.${g ? ' <b>"반" 또는 "현재 반" 칸이 있으면 반별로 알아서 나눠 넣어요</b> (최대 6반). 없으면 지금 고른 반에 들어가요.' : ''} 제목 없이 붙여도 번호·이름·성별·날짜·전화번호 모양을 보고 칸을 맞춰요.</p>
      <textarea rows="6" id="ros-${key}-paste" aria-label="붙여넣을 명부" placeholder="여기에 Ctrl+V"></textarea>
      <div class="row"><label class="hint row" style="gap:4px"><input type="radio" name="ros-${key}-mode" value="merge" checked> 번호·이름이 같으면 고치고, 없으면 더하기</label>
        <label class="hint row" style="gap:4px"><input type="radio" name="ros-${key}-mode" value="replace"> ${g ? '들어가는 반의 명부를 새로 바꾸기' : '명부를 새로 바꾸기'}</label>
        <span class="grow"></span><button type="button" class="btn small primary" data-b="import">명부에 넣기</button></div>
      <p class="hint ros-info"></p>
    </details>
    ${g ? '<div class="ros-moves" hidden></div>' : ''}<p class="hint ros-selinfo" style="margin:0;min-height:1em"></p>
    <div class="ros-table"></div>
    <p class="hint" style="margin:0">스프레드시트처럼 끌어서 여러 칸을 고르고 Ctrl+C로 복사, 칸에서 Ctrl+V로 여러 줄을 한 번에 붙여요. 제목 칸을 누르면 열 전체, 칸 안에서 Ctrl+A를 두 번 누르면 표 전체를 골라요.</p>
    <div class="row ros-extra-add"><input type="text" id="ros-${key}-newcol" placeholder="열 더하기 (예: 방과후, 알레르기)" style="max-width:240px" aria-label="새 열 이름"><button type="button" class="btn small" data-b="addcol">열 추가</button></div>
    <p class="privacy">${g ? '학년 명부는 학년 공간을 열 수 있는 선생님 모두가 보고 고칠 수 있어요. ' : '나만 보는 기록이에요. '}보호자 연락처·주소 같은 개인정보는 학교의 개인정보 보호 기준에 맞는지 먼저 확인하고 넣어 주세요. 필요 없는 칸은 비워 두면 돼요.</p>`;
  /* 칸 숨기기(내 화면에만)와 글자 수에 맞춘 칸 폭 */
  const hidKey = 'ros-' + key;
  const hidSet = () => new Set((((S.profile || {}).tabPrefs || {})[hidKey]) || []);
  /* 칸 이름 바꾸기·순서 (내 화면에만, 기록 열쇠는 그대로) */
  const colPref = () => (((S.profile || {}).tabPrefs || {})['rosc-' + key]) || {};
  const allCols = extra => { const cp = colPref(), nm = cp.names || {}, ord = cp.order || [], pos = f => { const i = ord.indexOf(f); return i < 0 ? 1e4 : i; };
    return [...ROS_F.map(([f, n]) => ({f, n, ex:-1})), ...extra.map((n, i) => ({f:'x:' + n, n, ex:i}))].map((c, i) => Object.assign(c, {i, n0:c.n, n:nm[c.f] || c.n})).sort((a, b) => (pos(a.f) - pos(b.f)) || (a.i - b.i)); };
  const saveColPref = o => { const tp = Object.assign({}, S.profile.tabPrefs || {}); tp['rosc-' + key] = Object.assign({}, colPref(), o); S.profile.tabPrefs = tp; saveProfile(); render(); };
  const vcols = extra => { const h = hidSet(); return allCols(extra || get().extra).filter(c => !h.has(c.f)); };
  const textW = v => { let w = 0; for (const ch of String(v ?? '')) w += /[\u1100-\u11ff\u3130-\u318f\uac00-\ud7a3\u4e00-\u9fff]/.test(ch) ? 1.85 : 1; return w; };
  const colW = (students, c) => { let m = textW(c.n) * 0.9; students.forEach(s => { m = Math.max(m, textW(c.f.startsWith('x:') ? (s.x || {})[c.f.slice(2)] : s[c.f])); }); return Math.max(3, Math.min(42, Math.ceil(m + 1.6))); };
  function render(){
    if (!root.isConnected) return;
    { const ex0 = get().extra, h0 = hidSet();
      const ae1 = document.activeElement;
      if (!(ae1 && $('.ros-colpick', root).contains(ae1) && ae1.matches('input[type="text"]'))){
        const ac = allCols(ex0);
        $('.ros-colpick', root).innerHTML = `<p class="hint" style="margin:0 0 6px">체크를 풀면 숨겨지고, 이름 칸을 고치면 제목이 바뀌고, ↑↓(한 칸)·⤒⤓(맨 위·맨 아래)로 순서를 바꿔요. 내 화면에만 적용되고 기록은 그대로예요.</p>` + ac.map((c, i) => `<div class="rc-row"><input type="checkbox" data-hidecol="${esc(c.f)}" ${h0.has(c.f) ? '' : 'checked'} ${c.f === 'no' || c.f === 'name' ? 'disabled' : ''} aria-label="${esc(c.n)} 보이기"><input type="text" data-rcname="${esc(c.f)}" value="${esc(c.n)}" placeholder="${esc(c.n0)}" aria-label="${esc(c.n0)} 칸 이름">${mvBtns('data-rcmv', c.f, i, ac.length, c.n)}</div>`).join('') + `<button type="button" class="btn small" data-rcreset style="justify-self:start">처음대로</button>`;
      }
      const sm = $('.ros-cols summary', root); sm.textContent = h0.size ? `칸 정리 (숨긴 칸 ${[...h0].filter(f => allCols(ex0).some(c => c.f === f)).length}개)` : '칸 정리'; }
    if (g){
      $('.ros-cls', root).innerHTML = Array.from({length:nCls()}, (_, i) => { const n = i + 1, c = (((S.rosG || {})['c' + n] || {}).students || []).filter(s => !s.outDate).length; return `<button type="button" data-cls="${n}" aria-pressed="${curCls() === n}">${esc(clsLabel(n + '반'))} <small>${c}명</small></button>`; }).join('');
    }
    const {students, extra} = get();
    const actS = students.filter(s => !s.outDate), outN = students.length - actS.length;
    const m = actS.filter(s => s.sex === '남').length, f = actS.filter(s => s.sex === '여').length;
    $('.ros-count', root).textContent = `${g ? clsLabel(curCls() + '반') + ' · ' : ''}${actS.length}명${m || f ? ` (남 ${m} · 여 ${f})` : ''}${outN ? ` · 전출 ${outN}` : ''}`;
    if (g) renderMoves();
    $$('[data-b="add"], [data-b="import"], [data-b="addcol"], [data-b="from-grade"]', root).forEach(b => { b.disabled = !can(); });
    const wrong = students.filter(s => s.guardian && !s.prev && /반$|^\d\s*[-–]\s*\d{1,2}$/.test(String(s.guardian).trim()));
    let fixBar = $('.ros-fix', root);
    if (!fixBar){ fixBar = document.createElement('div'); fixBar.className = 'relink ros-fix'; $('.ros-table', root).before(fixBar); }
    fixBar.hidden = !(wrong.length && can());
    if (wrong.length) fixBar.innerHTML = `<span>보호자 칸에 반 이름처럼 보이는 값이 ${wrong.length}명 있어요 (예: ${esc(wrong[0].guardian)}).</span><button type="button" class="btn small primary" data-b="fix-prev">이전 학년반 칸으로 옮기기</button>`;
    const ae = document.activeElement;
    if (ae && $('.ros-table', root).contains(ae) && ae.matches('input')) return;
    const dis = can() ? '' : 'disabled';
    const vc = vcols(extra), ws = vc.map(c => colW(students, c));
    const head = vc.map((c, i) => c.ex < 0 ? `<th data-col="${i}" title="눌러서 열 전체 고르기">${c.n}</th>` : `<th class="ex" data-col="${i}">${esc(c.n)}${can() ? `<button type="button" class="x" data-b="delcol" data-ex="${c.ex}" aria-label="${esc(c.n)} 열 지우기">×</button>` : ''}</th>`).join('');
    const cell = (s, f, v, cls, r, c) => (!g && f === 'name') ? `<td class="${cls || ''} nmb" data-r="${r}" data-c="${c}"><button type="button" class="ros-nm" data-b="card" data-no="${esc(s.no ?? '')}" title="눌러서 오른쪽에 학생 카드 보기" style="min-width:${ws[c]}ch">${esc(v || '') || '<span class="hint">이름 없음</span>'}</button></td>` : `<td class="${cls || ''}" data-r="${r}" data-c="${c}"><input type="text" id="rf-${key}-${s.id}-${f}" data-id="${esc(s.id)}" data-f="${esc(f)}" data-r="${r}" data-c="${c}" value="${esc(v ?? '')}" aria-label="${esc(s.name || s.no || '')} ${esc(f)}" autocomplete="off" style="width:${ws[c]}ch;min-width:0;text-align:${ws[c] <= 16 ? 'center' : 'left'}" ${dis}></td>`;
    const body = students.map((s, r) => `<tr class="${!g && RC.open && S.selStu === s.no ? 'sel' : ''}${s.outDate ? ' ros-out' : ''}">${vc.map((c, i) => cell(s, c.f, c.ex < 0 ? s[c.f] : (s.x || {})[c.n], c.ex < 0 ? 'f-' + c.f : '', r, i)).join('')}<td class="act">${s.outDate ? `<span class="chip warn" title="${esc(s.toSch || '')}">전출 ${esc(mdShort(s.outDate))}</span>` : s.inDate ? `<span class="chip acc">전입 ${esc(mdShort(s.inDate))}</span>` : ''}${can() ? `<button type="button" class="x" data-b="del" data-id="${esc(s.id)}" aria-label="학생 지우기">×</button>` : ''}</td></tr>`).join('');
    st.rows = students.length; st.cols = vc.length;
    $('.ros-table', root).innerHTML = students.length ? `<div class="tablewrap"><table class="ros"><thead><tr>${head}<th></th></tr></thead><tbody>${body}</tbody></table></div>`
      : `<p class="empty">${g ? clsLabel(curCls() + '반') + ' 명부가 비어 있어요. ' : '아직 명부가 없어요. '}스프레드시트에서 복사해 "붙여넣기"에 넣거나 "+ 학생 추가"를 눌러 주세요.</p>`;
    paint(); renderSyncBar();
  }

  /* 전입·전출 칸 (학년 명부) */
  function renderMoves(){
    const box = $('.ros-moves', root); if (!box || box.hidden) return;
    const ae = document.activeElement; if (ae && box.contains(ae) && ae.matches('input[type=text]')) return;
    const n = curCls(), d = get(), act = d.students.filter(s => !s.outDate && (s.name || s.no != null));
    const sum = moveSummaryHtml(), log = moveLog();
    const t = ymd(today()), dis = can() ? '' : 'disabled';
    box.innerHTML = `<div class="mv-grid">
      <div class="mv-sec"><b>전입 학생 넣기</b> <span class="hint">${esc(clsLabel(n + '반'))}</span>
        <div class="row" style="gap:6px;flex-wrap:wrap;margin-top:6px"><input type="text" class="mv-name" placeholder="이름" style="width:110px" ${dis} aria-label="전입 학생 이름"><select class="mv-sex" ${dis} aria-label="성별"><option value="">성별</option><option>남</option><option>여</option></select><input type="date" class="mv-indate" value="${t}" ${dis} aria-label="전입일"><input type="text" class="mv-from" placeholder="전 학교 (선택)" style="width:130px" ${dis} aria-label="전 학교"><button type="button" class="btn small primary" data-b="mv-in" ${dis}>전입 넣기</button></div></div>
      <div class="mv-sec"><b>전출 처리</b> <span class="hint">${esc(clsLabel(n + '반'))}</span>
        <div class="row" style="gap:6px;flex-wrap:wrap;margin-top:6px"><select class="mv-who" ${dis} aria-label="전출 학생"><option value="">학생 고르기</option>${act.map(s => `<option value="${esc(s.id)}">${esc((s.no ?? '') + ' ' + (s.name || ''))}</option>`).join('')}</select><input type="date" class="mv-outdate" value="${t}" ${dis} aria-label="전출일"><input type="text" class="mv-to" placeholder="갈 학교 (선택)" style="width:130px" ${dis} aria-label="갈 학교"><button type="button" class="btn small" data-b="mv-out" ${dis}>전출 처리</button></div>
        <p class="hint" style="margin:4px 0 0">전출한 학생은 명부에 흐리게 남고, 인원·수요조사·반편성에서 빠져요.</p></div>
      <div class="mv-sec"><b>반별 인원</b> <button type="button" class="btn small" data-b="mv-copy">표 복사</button>
        <div class="tablewrap"><table class="sv-sum"><thead><tr><th>반</th><th>남</th><th>여</th><th>계</th><th>전입</th><th>전출</th></tr></thead><tbody>${sum.map((r, i) => `<tr class="${i === sum.length - 1 ? 'tot' : ''}">${r.map(c => `<td>${esc(c)}</td>`).join('')}</tr>`).join('')}</tbody></table></div></div>
      <div class="mv-sec"><b>전입·전출 기록</b>
        <ul class="mv-log">${log.length ? log.map(x => `<li><span class="mono">${esc(mdShort(x.d))}</span> <span class="chip ${x.t === 'in' ? 'acc' : 'warn'}">${x.t === 'in' ? '전입' : '전출'}</span> ${esc(clsLabel(x.n + '반'))} ${esc(x.s.name || '')}${x.t === 'in' && x.s.fromSch ? ` <span class="hint">← ${esc(x.s.fromSch)}</span>` : ''}${x.t === 'out' && x.s.toSch ? ` <span class="hint">→ ${esc(x.s.toSch)}</span>` : ''}${can() ? ` <button type="button" class="btn small" data-b="mv-undo" data-n="${x.n}" data-t="${x.t}" data-id="${esc(x.s.id || '')}">되돌리기</button>` : ''}</li>`).join('') : '<li class="hint">아직 기록이 없어요.</li>'}</ul></div>
    </div>`;
  }
  /* ---- 우리 반 명부 ↔ 학년 명부 ---- */
  function renderSyncBar(){
    let bar = $('.ros-sync', root);
    if (!bar){ bar = document.createElement('div'); bar.className = 'ros-sync'; $('.ros-bar', root).after(bar); }
    const my = clsNo(S.profile.myClass);
    if (g && curCls() !== my){ bar.hidden = true; return; }
    bar.hidden = false;
    if (!my){ bar.innerHTML = `<span class="hint">${g ? '' : '"내가 맡은 반"을 고르면 학년 명부의 우리 반과 이어져요.'}</span>`; bar.hidden = g; return; }
    const same = rosterSig(S.profile.roster || []) === rosterSig(gradeClass(my).students);
    const auto = !!S.profile.rosterSync;
    bar.innerHTML = `<span class="st ${same ? 'ok' : 'diff'}">${same ? `✓ 학년 명부 ${my}반과 같아요` : `학년 명부 ${my}반과 달라요`}</span>
      ${same ? '' : `<button type="button" class="btn small" data-b="sync-pull">${g ? '내 우리 반 명부 → 여기로' : '학년 명부 → 내 명부로'}</button><button type="button" class="btn small" data-b="sync-push">${g ? '여기 → 내 우리 반 명부로' : '내 명부 → 학년 명부로'}</button>`}
      <label class="hint row" style="gap:4px"><input type="checkbox" data-b="sync-auto" ${auto ? 'checked' : ''} ${S.uid ? '' : 'disabled'}> 한쪽을 고치면 다른 쪽도 저절로 맞추기</label>`;
  }
  root.addEventListener('change', e => {
    if (e.target.matches('[data-rcname]')){ const nm = Object.assign({}, colPref().names || {}), v = e.target.value.trim(), c0 = allCols(get().extra).find(c => c.f === e.target.dataset.rcname); if (!v || (c0 && v === c0.n0)) delete nm[e.target.dataset.rcname]; else nm[e.target.dataset.rcname] = v.slice(0, 20); e.target.blur(); saveColPref({names:nm}); return; }
    if (e.target.matches('[data-hidecol]')){ const h = hidSet(); e.target.checked ? h.delete(e.target.dataset.hidecol) : h.add(e.target.dataset.hidecol); const tp = Object.assign({}, S.profile.tabPrefs || {}); tp[hidKey] = [...h]; S.profile.tabPrefs = tp; saveProfile(); render(); return; }
    if (e.target.matches('[data-b="sync-auto"]')){ S.profile.rosterSync = e.target.checked; saveProfile(); if (e.target.checked) rosterAutoSync(g ? 'grade' : 'mine'); toast(e.target.checked ? '이제 한쪽을 고치면 다른 쪽도 맞춰져요.' : '자동 맞추기를 껐어요.'); ROS.g.render(); ROS.m.render(); return; }
    const el = e.target.closest('[data-f]'); if (!el || !can()) return;
    const data = get(); const s = data.students.find(x => x.id === el.dataset.id); if (!s) return;
    let f = el.dataset.f, v = el.value.trim();
    if (f.startsWith('x:')){ s.x = Object.assign({}, s.x || {}); if (v) s.x[f.slice(2)] = v; else delete s.x[f.slice(2)]; }
    else {
      if (f === 'no'){ const n = parseInt(v, 10); v = isFinite(n) ? n : null; if (!g && v != null && data.students.some(x => x !== s && x.no === v)){ toast(`${v}번이 이미 있어요.`); el.value = s.no ?? ''; return; } }
      if (f === 'birth') v = normBirth(v); if (f === 'phone') v = normPhone(v); if (f === 'sex') v = normSex(v);
      if (v === '' || v == null) delete s[f]; else s[f] = v;
      if (typeof v === 'string') el.value = v;
    }
    put(data);
  });
  root.addEventListener('focusout', () => setTimeout(() => { const ae = document.activeElement; if (!(ae && $('.ros-table', root).contains(ae) && ae.matches('input'))) render(); }, 0));
  root.addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.matches('[data-rcname]')){ e.preventDefault(); e.target.blur(); } });
  root.addEventListener('click', async e => {
    const mv = e.target.closest('[data-rcmv]');
    if (mv){ const o0 = allCols(get().extra).map(c => c.f), i = o0.indexOf(mv.dataset.rcmv); if (i < 0) return; saveColPref({order:moveIn(o0, i, mv.dataset.d)}); const nb = $(`.ros-colpick [data-rcmv="${CSS.escape(mv.dataset.rcmv)}"][data-d="${mv.dataset.d}"]`, root); if (nb && !nb.disabled) nb.focus(); return; }
    if (e.target.closest('[data-rcreset]')){ const tp = Object.assign({}, S.profile.tabPrefs || {}); delete tp['rosc-' + key]; S.profile.tabPrefs = tp; saveProfile(); render(); toast('칸 이름과 순서를 처음대로 돌렸어요.'); return; }
    const cb = e.target.closest('[data-cls]'); if (cb){ st.cls = +cb.dataset.cls; render(); return; }
    const b = e.target.closest('[data-b]'); if (!b) return;
    const act = b.dataset.b;
    const fields = extra => [...ROS_F.map(([f, n]) => [f, n]), ...extra.map(n => ['x:' + n, n])];
    const rowOf = (s, extra) => fields(extra).map(([f]) => f.startsWith('x:') ? (s.x || {})[f.slice(2)] || '' : s[f] ?? '');
    if (act === 'moves'){ const bx = $('.ros-moves', root); bx.hidden = !bx.hidden; b.setAttribute('aria-pressed', !bx.hidden); renderMoves(); return; }
    if (act === 'mv-copy'){ copyTable([['반', '남', '여', '계', '전입', '전출'], ...moveSummaryHtml()], '반별 인원표를 복사했어요.'); return; }
    if (act === 'mv-in' || act === 'mv-out' || act === 'mv-undo'){
      if (!can()){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
      const bx = $('.ros-moves', root);
      if (act === 'mv-in'){
        const name = $('.mv-name', bx).value.trim(); if (!name){ toast('전입 학생 이름을 적어 주세요.'); $('.mv-name', bx).focus(); return; }
        const d = get(); const no = d.students.reduce((a, s) => Math.max(a, +s.no || 0), 0) + 1;
        const s = {id:rid(), no, name, inDate:$('.mv-indate', bx).value || ymd(today())}; const sx = $('.mv-sex', bx).value; if (sx) s.sex = sx; const fr = $('.mv-from', bx).value.trim(); if (fr) s.fromSch = fr;
        d.students.push(s); put(d); render(); toast(`${clsLabel(curCls() + '반')} ${no}번 ${name} 학생을 전입으로 넣었어요.`); return;
      }
      if (act === 'mv-out'){
        const id = $('.mv-who', bx).value; if (!id){ toast('전출할 학생을 골라 주세요.'); return; }
        const d = get(), s = d.students.find(x => x.id === id); if (!s) return;
        s.outDate = $('.mv-outdate', bx).value || ymd(today()); const to = $('.mv-to', bx).value.trim(); if (to) s.toSch = to;
        put(d); render(); toast(`${s.name || ''} 학생을 전출로 표시했어요.`); return;
      }
      if (act === 'mv-undo'){
        const n = +b.dataset.n, d = get(n), s = d.students.find(x => x.id === b.dataset.id); if (!s) return;
        if (b.dataset.t === 'out'){ delete s.outDate; delete s.toSch; } else { delete s.inDate; delete s.fromSch; }
        put(d, n); render(); toast('되돌렸어요.'); return;
      }
    }
    if (act === 'csv'){ const d = get(); save(`${g ? (S.settings.gradeName || '') + ' ' + clsLabel(curCls() + '반') : '우리반'}_명부.csv`, csv([fields(d.extra).map(x => x[1]), ...d.students.map(s => rowOf(s, d.extra))])); return; }
    if (act === 'csv-all'){
      const ex = [...new Set(Array.from({length:nCls()}, (_, i) => get(i + 1).extra).flat())];
      const rows = [['반', ...fields(ex).map(x => x[1])]];
      for (let n = 1; n <= nCls(); n++) get(n).students.forEach(s => rows.push([clsLabel(n + '반'), ...rowOf(s, ex)]));
      save(`${S.settings.gradeName || ''}_학년명부.csv`, csv(rows)); return;
    }
    if (act === 'card'){ const no = Number(b.dataset.no); if (!isFinite(no) || b.dataset.no === ''){ toast('번호를 먼저 적어 주세요.'); return; } if (RC.open && S.selStu === no){ RC.open = false; renderMe(); return; } rosOpenCard(no); return; }
    if (!can()){ toast(g ? '학년 공간을 고칠 권한이 없어요.' : '로그인한 상태로 열어야 적을 수 있어요.'); return; }
    if (act === 'add'){
      const d = get(); const no = d.students.reduce((a, s) => Math.max(a, +s.no || 0), 0) + 1;
      const s = {id:rid(), no}; d.students.push(s); put(d); render();
      setTimeout(() => { const el = $(`#rf-${key}-${s.id}-name`); if (el) el.focus(); }, 30);
    } else if (act === 'del'){
      if (!twoStep(b, '지울까요?')) return;
      const d = get(); d.students = d.students.filter(s => s.id !== b.dataset.id); put(d); render();
    } else if (act === 'addcol'){
      const inp = $(`#ros-${key}-newcol`), n = inp.value.trim();
      if (!n){ toast('열 이름을 적어 주세요.'); inp.focus(); return; }
      const d = get(); if (d.extra.includes(n) || ROS_F.some(x => x[1] === n)){ toast('이미 있는 열이에요.'); return; }
      d.extra = d.extra.concat([n]); inp.value = ''; put(d); render();
    } else if (act === 'delcol'){
      if (!twoStep(b, '지울까요?')) return;
      const d = get(), ci = +b.dataset.ex; const n = d.extra[ci]; d.extra = d.extra.filter((_, i) => i !== ci);
      d.students.forEach(s => { if (s.x) { s.x = Object.assign({}, s.x); delete s.x[n]; } }); put(d); render();
    } else if (act === 'sync-pull' || act === 'sync-push'){
      const toMine = g ? act === 'sync-push' : act === 'sync-pull';
      const my = clsNo(S.profile.myClass);
      if (toMine) rosterGradeToMine(my); else if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; } else rosterMineToGrade(my);
      toast(toMine ? '학년 명부 내용으로 내 우리 반 명부를 맞췄어요.' : `내 명부 내용으로 학년 명부 ${my}반을 맞췄어요.`);
      ROS.g.render(); ROS.m.render(); renderRosterQuick();
    } else if (act === 'fix-prev'){
      const d = get(); let n = 0;
      d.students.forEach(s => { if (s.guardian && !s.prev && /반$|^\d\s*[-–]\s*\d{1,2}$/.test(String(s.guardian).trim())){ s.prev = s.guardian; delete s.guardian; n++; } });
      put(d); render(); toast(`${n}명의 이전 학년반을 옮겼어요.`);
    } else if (act === 'from-grade'){
      const n = clsNo(S.profile.myClass);
      if (!n){ toast('먼저 "내가 맡은 반"을 골라 주세요.'); return; }
      const src = (((S.rosG || {})['c' + n] || {}).students) || [];
      if (!src.length){ toast(`학년 명부에 ${n}반 명단이 아직 없어요.`); return; }
      const d = get(); const gx = ((S.rosG || {})['c' + n] || {}).extra || [];
      d.students = mergeStudents(d.students, src.map(s => { const o = Object.assign({}, s); delete o.id; return o; }), false);
      d.extra = [...new Set(d.extra.concat(gx))]; put(d); render(); renderRosterQuick();
      toast(`학년 명부의 ${n}반 ${src.length}명을 가져왔어요.`);
    } else if (act === 'import'){
      const {list, extra, hasCls} = parseRosterPaste($(`#ros-${key}-paste`).value);
      if (!list.length){ $('.ros-info', root).textContent = '학생을 찾지 못했어요. 이름이나 번호가 있는 칸을 복사해 주세요.'; return; }
      const replace = $(`input[name="ros-${key}-mode"]:checked`, root).value === 'replace';
      const groups = {}; let skipped = 0;
      list.forEach(s => {
        let n = g ? (hasCls && s.cls ? s.cls : curCls()) : 0;
        if (g && (n < 1 || n > nCls())){ skipped++; return; }
        (groups[n] = groups[n] || []).push(s);
      });
      const done = [];
      Object.keys(groups).forEach(k => {
        const n = +k || undefined, d = get(n);
        d.students = mergeStudents(d.students, groups[k], replace); d.extra = [...new Set(d.extra.concat(extra))];
        put(d, n); done.push(g ? `${k}반 ${groups[k].length}명` : `${groups[k].length}명`);
      });
      $(`#ros-${key}-paste`).value = '';
      $('.ros-info', root).textContent = `${done.join(', ')}을 넣었어요.${skipped ? ` 반을 알 수 없거나 ${nCls()}반을 넘는 ${skipped}명은 뺐어요.` : ''}`;
      toast('명부에 넣었어요.'); render(); if (!g) renderRosterQuick();
    }
  });
  /* ---- 표처럼 여러 칸 고르기 · 복사 · 붙여넣기 ---- */
  st.sel = null; st.anchor = null; st.drag = false;
  const fieldAt = c => { const v = vcols(); return (v[c] || v[v.length - 1]).f; };
  const rect = () => { const s0 = st.sel; return s0 ? {r0:Math.min(s0.r0, s0.r1), r1:Math.max(s0.r0, s0.r1), c0:Math.min(s0.c0, s0.c1), c1:Math.max(s0.c0, s0.c1)} : null; };
  const multi = () => { const q = rect(); return q && (q.r0 !== q.r1 || q.c0 !== q.c1); };
  function paint(){
    const q = rect(), m = multi();
    $$('.ros-table td[data-r]', root).forEach(td => { const r = +td.dataset.r, c = +td.dataset.c; td.classList.toggle('sel', !!(m && q && r >= q.r0 && r <= q.r1 && c >= q.c0 && c <= q.c1)); });
    const t = $('.ros-table table', root); if (t) t.classList.toggle('multi', !!m);
    const info = $('.ros-selinfo', root);
    if (info) info.textContent = m ? `${q.r1 - q.r0 + 1}줄 × ${q.c1 - q.c0 + 1}칸 골랐어요 · Ctrl+C 복사 · Delete 지우기 · Esc 풀기` : '';
  }
  const cellOf = el => { const td = el && el.closest && el.closest('td[data-r]'); return td && $('.ros-table', root).contains(td) ? {r:+td.dataset.r, c:+td.dataset.c} : null; };
  const focusCell = (r, c) => { const i = $(`.ros-table input[data-r="${r}"][data-c="${c}"]`, root); if (i){ i.focus(); i.select(); } };
  function setSel(r0, c0, r1, c1){ st.sel = {r0, c0, r1, c1}; paint(); }
  function selText(){
    const q = rect(), d = get(), out = [];
    for (let r = q.r0; r <= q.r1; r++){ const s0 = d.students[r]; if (!s0) continue; const row = []; for (let c = q.c0; c <= q.c1; c++){ const f = fieldAt(c); row.push(String((f.startsWith('x:') ? (s0.x || {})[f.slice(2)] : s0[f]) ?? '')); } out.push(row.join('\t')); }
    return out.join('\n');
  }
  function setVal(s0, f, v){
    v = String(v ?? '').trim();
    if (f.startsWith('x:')){ s0.x = Object.assign({}, s0.x || {}); if (v) s0.x[f.slice(2)] = v; else delete s0.x[f.slice(2)]; return; }
    if (f === 'no'){ const n = parseInt(v, 10); v = isFinite(n) ? n : ''; }
    else if (f === 'birth') v = normBirth(v); else if (f === 'phone') v = normPhone(v); else if (f === 'sex') v = normSex(v);
    if (v === '' || v == null) delete s0[f]; else s0[f] = v;
  }
  const tbl = () => $('.ros-table', root);
  root.addEventListener('mousedown', e => {
    const th = e.target.closest('.ros-table th[data-col]');
    if (th && !e.target.closest('button')){ const c = +th.dataset.col; if (e.shiftKey && st.sel) setSel(0, st.sel.c0, st.rows - 1, c); else setSel(0, c, st.rows - 1, c); st.anchor = {r:0, c}; e.preventDefault(); return; }
    const p = cellOf(e.target); if (!p || e.button !== 0) return;
    if (e.shiftKey && st.anchor){ setSel(st.anchor.r, st.anchor.c, p.r, p.c); e.preventDefault(); return; }
    st.anchor = p; st.drag = true; setSel(p.r, p.c, p.r, p.c);
  });
  root.addEventListener('mouseover', e => {
    if (!st.drag) return; const p = cellOf(e.target); if (!p) return;
    if (p.r !== st.anchor.r || p.c !== st.anchor.c){ setSel(st.anchor.r, st.anchor.c, p.r, p.c); if (document.activeElement && document.activeElement.blur && tbl().contains(document.activeElement)) { st.hold = document.activeElement; } window.getSelection && window.getSelection().removeAllRanges(); }
  });
  /* 끌어서 고를 때 화면 위·아래 끝에 가까이 가면 저절로 스크롤해요 */
  let asPos = null, asRaf = 0;
  const asStep = () => {
    asRaf = 0; if (!st.drag || !asPos) return;
    const box = tbl(), inner = box && box.scrollHeight > box.clientHeight + 4 ? box : null;
    const top = inner ? inner.getBoundingClientRect().top : 0, bot = inner ? inner.getBoundingClientRect().bottom : window.innerHeight;
    const zone = 60; let dy = 0;
    if (asPos.y < top + zone) dy = -Math.ceil((top + zone - asPos.y) / 3);
    else if (asPos.y > bot - zone) dy = Math.ceil((asPos.y - (bot - zone)) / 3);
    if (!dy) return;
    dy = Math.max(-40, Math.min(40, dy));
    if (inner) inner.scrollTop += dy; else window.scrollBy(0, dy);
    const p = cellOf(document.elementFromPoint(asPos.x, Math.max(top + 2, Math.min(bot - 2, asPos.y))));
    if (p && (p.r !== (st.sel || {}).r1 || p.c !== (st.sel || {}).c1)) setSel(st.anchor.r, st.anchor.c, p.r, p.c);
    asRaf = requestAnimationFrame(asStep);
  };
  document.addEventListener('mousemove', e => { if (!st.drag) return; asPos = {x:e.clientX, y:e.clientY}; if (!asRaf) asRaf = requestAnimationFrame(asStep); });
  document.addEventListener('mouseup', () => { asPos = null; if (asRaf){ cancelAnimationFrame(asRaf); asRaf = 0; } if (st.drag){ st.drag = false; if (multi() && st.hold){ st.hold.focus({preventScroll:true}); try { st.hold.setSelectionRange(0, 0); } catch (x){} } st.hold = null; } });
  root.addEventListener('keydown', e => {
    const p = cellOf(e.target); if (!p) return;
    const inp = e.target, len = (inp.value || '').length;
    const atStart = inp.selectionStart === 0 && inp.selectionEnd === 0, atEnd = inp.selectionStart === len;
    const mv = {ArrowUp:[-1, 0], ArrowDown:[1, 0], Enter:[1, 0]}[e.key] || (e.key === 'ArrowLeft' && (atStart || multi() || e.shiftKey) ? [0, -1] : e.key === 'ArrowRight' && (atEnd || multi() || e.shiftKey) ? [0, 1] : null);
    if (e.key === 'Escape' && multi()){ setSel(p.r, p.c, p.r, p.c); return; }
    if ((e.ctrlKey || e.metaKey) && (e.key === 'a' || e.key === 'A') && (!len || inp.selectionEnd - inp.selectionStart >= len)){ e.preventDefault(); st.anchor = {r:0, c:0}; setSel(0, 0, st.rows - 1, st.cols - 1); return; }
    if ((e.key === 'Delete' || e.key === 'Backspace') && multi()){
      e.preventDefault(); if (!can()) return;
      const q = rect(), d = get();
      for (let r = q.r0; r <= q.r1; r++){ const s0 = d.students[r]; if (!s0) continue; for (let c = q.c0; c <= q.c1; c++) if (fieldAt(c) !== 'no') setVal(s0, fieldAt(c), ''); }
      put(d); document.activeElement.blur(); render(); toast('고른 칸을 비웠어요. 번호 칸은 그대로 둬요.'); return;
    }
    if (!mv) return;
    e.preventDefault();
    const cur = e.shiftKey && st.sel ? {r:st.sel.r1, c:st.sel.c1} : p;
    const nr = Math.max(0, Math.min(st.rows - 1, cur.r + mv[0])), nc = Math.max(0, Math.min(st.cols - 1, cur.c + mv[1]));
    if (e.shiftKey && e.key !== 'Enter'){ if (!st.sel) st.anchor = p; setSel(st.anchor ? st.anchor.r : p.r, st.anchor ? st.anchor.c : p.c, nr, nc); return; }
    st.anchor = {r:nr, c:nc}; setSel(nr, nc, nr, nc); focusCell(nr, nc);
  });
  document.addEventListener('copy', e => {
    if (!multi() || !tbl().contains(document.activeElement || document.body) && !$('.ros-table table.multi', root)) return;
    if (!root.isConnected || root.closest('[hidden]')) return;
    e.preventDefault(); const t = selText(); e.clipboardData.setData('text/plain', t); e.clipboardData.setData('text/html', tsvHtml(t)); toast('고른 칸을 복사했어요. 한글·엑셀·구글 시트 표에 붙이면 한 칸에 하나씩 들어가요.');
  });
  root.addEventListener('paste', e => {
    const p = cellOf(e.target); if (!p || !can()) return;
    const text = (e.clipboardData || window.clipboardData).getData('text');
    if (!/[\t\n]/.test(text.replace(/\n$/, ''))) return;
    e.preventDefault();
    const rows = pasteRows(text);
    const q = multi() ? rect() : {r0:p.r, c0:p.c};
    const d = get(); let added = 0;
    rows.forEach((cells, i) => {
      const r = q.r0 + i;
      let s0 = d.students[r];
      if (!s0){ s0 = {id:rid(), no:d.students.reduce((m, x) => Math.max(m, +x.no || 0), 0) + 1}; d.students.push(s0); added++; }
      cells.forEach((v, j) => { const c = q.c0 + j; if (c < st.cols) setVal(s0, fieldAt(c), v); });
      if (s0.no == null && !s0.name) { /* 빈 줄 */ }
    });
    d.students = d.students.filter(s0 => s0.no != null || s0.name || Object.keys(s0).length > 1);
    put(d); document.activeElement.blur(); render();
    setSel(q.r0, q.c0, q.r0 + rows.length - 1, q.c0 + Math.max(...rows.map(r => r.length)) - 1);
    toast(`${rows.length}줄을 붙여 넣었어요.${added ? ` 새 학생 ${added}명이 생겼어요.` : ''}`);
  });
  return {render, cols:() => vcols(get().extra)};
}

/* ================= 평가 계획 · 묶음 평균 ================= */
const PLAN_HDR = [[/과목|교과/, 'subj'], [/영역|단원/, 'area'], [/성취\s*기준/, 'std'], [/평가\s*(내용|요소|과제|문항)|^내용$/, 'content'], [/방법|유형/, 'method'], [/시기|일자|날짜|평가일|^월$|일정/, 'when']];
const PLAN = {rows:[]};
function syStart(){ const d = today(); return d.getMonth() >= 2 ? d.getFullYear() : d.getFullYear() - 1; }
function whenToDate(t){
  t = String(t || '');
  let m = t.match(/(\d{4})\s*[.\-\/년]\s*(\d{1,2})\s*[.\-\/월]\s*(\d{1,2})/);
  if (m) return `${m[1]}-${pad(+m[2])}-${pad(+m[3])}`;
  m = t.match(/(\d{1,2})\s*[.\/월]\s*(\d{1,2})\s*일?/);
  if (m && +m[1] >= 1 && +m[1] <= 12 && +m[2] <= 31){ const mo = +m[1], y = mo >= 3 ? syStart() : syStart() + 1; return `${y}-${pad(mo)}-${pad(+m[2])}`; }
  return '';
}
function parsePlan(text){
  const rows = pasteRows(text); if (!rows.length) return [];
  const map = headerMap(rows[0], PLAN_HDR);
  const data = map ? rows.slice(1) : rows;
  const m = map || ['subj', 'area', 'content', 'when'];
  let last = {};
  return data.map(r => {
    const o = {}; m.forEach((f, i) => { if (f && r[i]) o[f] = (o[f] ? o[f] + ' ' : '') + r[i].trim(); });
    ['subj', 'area'].forEach(f => { if (!o[f] && last[f]) o[f] = last[f]; });
    if (o.subj) last.subj = o.subj; if (o.area) last.area = o.area;
    const content = o.content || o.std || '';
    if (!content && !o.area) return null;
    return {on:true, subj:o.subj || '', area:o.area || '', content, method:o.method || '', when:o.when || '', date:whenToDate(o.when)};
  }).filter(Boolean);
}
function renderPlanPreview(){
  const r = PLAN.rows;
  $('#pl-count').textContent = r.length ? `${r.length}개 찾음 · ${r.filter(x => x.on).length}개 고름` : '';
  $('#pl-add').disabled = !r.some(x => x.on);
  $('#pl-list').innerHTML = r.length ? `<div class="tablewrap"><table class="ex"><thead><tr><th></th><th>과목</th><th>영역</th><th>평가 내용</th><th>평가일</th></tr></thead><tbody>${r.map((x, i) => `<tr class="${x.on ? '' : 'off'}">
    <td><input type="checkbox" id="pp-on-${i}" data-pp="${i}" data-f="on" ${x.on ? 'checked' : ''} aria-label="${i + 1}번째 넣기"></td>
    <td><input type="text" id="pp-s-${i}" data-pp="${i}" data-f="subj" value="${esc(x.subj)}" style="min-width:60px"></td>
    <td><input type="text" id="pp-a-${i}" data-pp="${i}" data-f="area" value="${esc(x.area)}"></td>
    <td><input type="text" id="pp-c-${i}" data-pp="${i}" data-f="content" value="${esc(x.content)}"></td>
    <td><input type="date" id="pp-d-${i}" data-pp="${i}" data-f="date" value="${x.date}">${x.when && !x.date ? `<span class="src">${esc(x.when)}</span>` : ''}</td></tr>`).join('')}</tbody></table></div>` : '';
}
$('#pl-run').onclick = () => { PLAN.rows = parsePlan($('#pl-text').value); $('#pl-info').textContent = PLAN.rows.length ? '과목·내용·평가일을 고치고, 넣지 않을 줄은 체크를 풀어 주세요. 평가일은 시기에 날짜가 있을 때만 채워져요.' : '평가 내용을 찾지 못했어요. 평가 계획표의 제목 줄(과목·영역·평가 내용·시기)까지 함께 복사해 주세요.'; renderPlanPreview(); };
$('#pl-list').addEventListener('change', e => { const el = e.target.closest('[data-pp]'); if (!el) return; const x = PLAN.rows[+el.dataset.pp]; x[el.dataset.f] = el.dataset.f === 'on' ? el.checked : el.value.trim(); if (el.dataset.f === 'on') renderPlanPreview(); });
$('#pl-add').onclick = () => {
  if (!S.uid){ toast('로그인한 상태로 열어야 쓸 수 있어요.'); return; }
  const type = $('#pl-type').value;
  const levels = $('#pl-levels').value.split(/[,·\/]/).map(x => x.trim()).filter(Boolean).slice(0, 8);
  if (type === 'level' && levels.length < 2){ toast('단계를 두 개 이상 적어 주세요.'); return; }
  const t0 = Date.now(); let n = 0;
  PLAN.rows.filter(x => x.on).forEach(x => {
    const nm = (`${x.subj} ${x.content || x.area}`).trim().slice(0, 40);
    const it = {id:'i' + (t0 + n).toString(36) + n, name:nm, type, createdAt:t0 + n, group:x.subj || '', plan:true, subj:x.subj, area:x.area, content:x.content, date:x.date || ''};
    if (type === 'level') it.levels = levels;
    S.sheet.items.push(it); n++;
  });
  saveSheet(); renderSheet(); closeDlgs(); PLAN.rows = []; $('#pl-text').value = ''; renderPlanPreview();
  toast(`평가 항목 ${n}개를 체크리스트에 넣었어요.`);
};
function renderPlanBox(){
  const items = (S.sheet.items || []).filter(it => it.plan || it.date || it.subj);
  const roster = S.profile.roster || [], vals = S.sheet.values || {};
  const box = $('#plan-box');
  if (!items.length){ box.hidden = true; return; }
  box.hidden = false;
  if (document.activeElement && box.contains(document.activeElement)) return;
  const tk = ymd(today());
  const filled = (it, no) => { const v = (vals[it.id] || {})[no]; return it.type === 'check' ? v === true : v !== undefined && v !== null && v !== '' && v !== false; };
  const sorted = items.slice().sort((a, b) => (a.date || '9999') < (b.date || '9999') ? -1 : (a.date || '9999') > (b.date || '9999') ? 1 : (a.createdAt || 0) - (b.createdAt || 0));
  const doneN = sorted.filter(it => roster.length && roster.every(r => filled(it, r.no))).length;
  $('#plan-sum').textContent = `${items.length}개 중 ${doneN}개 완료`;
  $('#plan-table').innerHTML = `<div class="tablewrap"><table class="led plan-t"><thead><tr><th>과목</th><th>영역</th><th>평가 내용</th><th>평가일</th><th>완료</th><th>미실시 학생</th></tr></thead><tbody>${sorted.map(it => {
    const miss = roster.filter(r => !filled(it, r.no));
    const done = roster.length && !miss.length;
    const late = it.date && it.date < tk && !done;
    return `<tr class="${done ? 'done' : late ? 'late' : ''}"><td>${esc(it.subj || it.group || '')}</td><td>${esc(it.area || '')}</td><td>${esc(it.content || it.name)}</td>
      <td class="n"><input type="date" id="pd-${it.id}" data-plan-date="${it.id}" value="${esc(it.date || '')}" aria-label="${esc(it.name)} 평가일"></td>
      <td class="n">${done ? '<b class="ok">완료</b>' : `${roster.length - miss.length}/${roster.length}`}</td>
      <td class="miss">${done ? '' : miss.length > 10 ? `${miss.length}명` : miss.map(r => esc(r.name || r.no + '번')).join(', ')}</td></tr>`;
  }).join('')}</tbody></table></div>`;
}
$('#plan-box').addEventListener('change', e => { const el = e.target.closest('[data-plan-date]'); if (!el) return; const it = (S.sheet.items || []).find(x => x.id === el.dataset.planDate); if (!it) return; it.date = el.value; saveSheet(); });
$('#plan-box').addEventListener('focusout', () => setTimeout(() => { if (!($('#plan-box').contains(document.activeElement))) renderPlanBox(); }, 0));
$('#open-plan').onclick = () => { PLAN.rows = []; renderPlanPreview(); $('#pl-info').textContent = ''; openDlg('#dlg-plan'); };
$('#pl-type').addEventListener('change', e => { $('#pl-levels').hidden = e.target.value !== 'level'; });
function planOn(k){ return (S.sheet.items || []).filter(it => it.date === k).concat(evItems().filter(x => x.date === k && !x.done).map(x => ({name:evName(x)}))); }
function groupAverages(no){
  const sd = sumData(), vals = sd.values, out = [];
  const groups = {};
  sd.items.filter(it => it.type === 'score' && it.group).forEach(it => { (groups[it.group] = groups[it.group] || []).push(it); });
  Object.entries(groups).forEach(([g, its]) => {
    const ns = its.map(it => Number((vals[it.id] || {})[no])).filter((n, i) => { const v = (vals[its[i].id] || {})[no]; return v !== undefined && v !== '' && !isNaN(n); });
    out.push({g, its, avg:ns.length ? Math.round(ns.reduce((a, b) => a + b, 0) / ns.length * 10) / 10 : null, n:ns.length});
  });
  return out;
}

/* ================= 통합 검색 ================= */
const SR = {daily:null};
function openSearch(){ openDlg('#dlg-search'); const i = $('#sr-input'); i.focus(); i.select(); runSearch(); }
async function loadDailyAll(){
  if (!S.db || SR.loading) return; SR.loading = true;
  try { const snap = await S.db.collection('daily').get(); SR.daily = docs(snap); runSearch(); } catch (e){ SR.daily = SR.daily || []; } finally { SR.loading = false; }
}
function runSearch(){
  const q = $('#sr-input').value.trim();
  const box = $('#sr-results');
  if (q.length < 1){ box.innerHTML = '<p class="hint">학급일지·상담·출결 사유·할 일·메모·공지·일정·명부·행발·체크리스트·예산을 한 번에 찾아요.</p>'; return; }
  const terms = q.toLowerCase().split(/\s+/).filter(Boolean);
  const hit = s => { s = String(s || '').toLowerCase(); return terms.every(t => s.includes(t)); };
  const mark = s => { let h = esc(String(s || '')); terms.forEach(t => { const re = new RegExp(t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'), 'gi'); h = h.replace(re, m => `<mark>${m}</mark>`); }); return h; };
  const cut = (s, n = 90) => { s = String(s || '').replace(/\s+/g, ' '); const t = terms[0], i = s.toLowerCase().indexOf(t); if (s.length <= n) return s; const st = Math.max(0, i - 30); return (st ? '…' : '') + s.slice(st, st + n) + (st + n < s.length ? '…' : ''); };
  const R = [];
  const add = (group, date, title, body, go) => R.push({group, date, title, body, go});
  S.journal.forEach(e => { const nm = (e.students || []).map(stuName).join(', '); const d = e.doc ? Object.values(e.doc).join(' ') : ''; if (hit(`${e.text} ${nm} ${e.cat} ${e.att ? attLabel(e.att) : ''} ${d}`)) add(e.cat === '할일' ? '내 할 일' : e.cat === '상담' || e.cat === '학부모' ? '상담' : e.cat === '출결' ? '출결' : '학급일지', e.date, `${e.cat}${nm ? ' · ' + nm : ''}`, e.text + (d ? ' · ' + d : ''), {t:'j', e}); });
  ((S.notes && S.notes.items) || []).forEach(n => { if (hit(n.text)) add('메모장', n.createdAt ? ymd(new Date(n.createdAt)) : '', '메모', n.text, {t:'me'}); });
  Object.entries((S.stuNotes && S.stuNotes.hb) || {}).forEach(([no, t]) => { if (t && hit(t + ' ' + stuName(+no))) add('행발', '', stuName(+no), t, {t:'stu', no:+no}); });
  (S.profile.roster || []).forEach(r => { const s = [r.no + '번', r.name, r.birth, r.prev, r.guardian, r.phone, r.addr, r.note, ...Object.values(r.x || {})].join(' '); if (hit(s)) add('우리 반 명부', '', stuName(r.no), [r.birth, r.prev, r.phone, r.note].filter(Boolean).join(' · '), {t:'stu', no:r.no}); });
  Object.entries(S.rosG || {}).forEach(([c, d]) => (d.students || []).forEach(r => { const s = [r.name, r.birth, r.prev, r.guardian, r.phone, r.note, ...Object.values(r.x || {})].join(' '); if (hit(s)) add('학년 명부', '', `${c.slice(1)}반 ${r.no ?? ''}번 ${r.name || ''}`, [r.prev, r.phone, r.note].filter(Boolean).join(' · '), {t:'ros', c:+c.slice(1)}); }));
  const items = S.sheet.items || [], vals = S.sheet.values || {};
  items.forEach(it => { if (hit(it.name + ' ' + (it.content || ''))) add('체크리스트', it.date || '', it.name, [it.subj, it.area, it.content].filter(Boolean).join(' · '), {t:'sheet'}); Object.entries(vals[it.id] || {}).forEach(([no, v]) => { if (typeof v === 'string' && v && hit(`${v} ${it.name} ${stuName(+no)}`)) add('체크리스트', '', `${it.name} · ${stuName(+no)}`, v, {t:'sheet'}); }); });
  S.events.forEach(e => { if (hit(e.title + ' ' + (e.who || ''))) add('학년 일정', e.date, e.title, e.who && e.who !== '전체' ? e.who : '', {t:'gday', k:e.date}); });
  S.tasks.forEach(t => { if (hit(t.title + ' ' + (t.note || ''))) add('학년 할 일', t.due || '', t.title, t.note || '', {t:'tasks'}); });
  S.notices.forEach(n => { if (hit(n.title + ' ' + (n.body || ''))) add('협의·공지', n.date || (n.createdAt ? ymd(new Date(n.createdAt)) : ''), n.title, n.body, {t:'notices'}); });
  S.links.forEach(l => { if (hit(l.title + ' ' + l.url)) add('수업자료', '', l.title, l.url, {t:'links'}); });
  (S.ops || []).forEach(o => { const fn = (o.files || []).map(f => f.name).join(' '); if (hit(`${o.title} ${o.cat} ${o.body || ''} ${o.url || ''} ${fn}`)) add('운영자료', '', `${o.cat ? o.cat + ' · ' : ''}${o.title}`, o.body || fn, {t:'ops'}); });
  [['학년 문구', S.phG], ['내 문구', S.phM]].forEach(([g, l]) => (l || []).forEach(p => { if (hit(p.title + ' ' + p.text)) add(g, '', p.title, p.text, {t:'ops'}); }));
  [['학년 예산', S.budG, 'budget'], ['내 예산', S.budM, 'me-budget']].forEach(([g, ls, r]) => (ls || []).forEach(l => { const s = [l.act, l.biz, l.item, l.stat, ...(l.logs || []).map(x => x.text)].join(' '); if (hit(s)) add(g, '', [l.item, l.act].filter(Boolean).join(' · '), (l.logs || []).filter(x => hit(x.text)).map(x => `${x.text} ${wonS(numIn(x.amt))}원`).join(', '), {t:'route', r}); }));
  SR.list = R;
  if (!R.length){ box.innerHTML = `<p class="empty">"${esc(q)}"(이)가 들어간 기록이 없어요.${SR.loading ? '' : ''}</p>`; return; }
  R.sort((a, b) => (b.date || '') < (a.date || '') ? -1 : (b.date || '') > (a.date || '') ? 1 : 0);
  const order = ['학급일지', '상담', '출결', '내 할 일', '행발', '우리 반 명부', '체크리스트', '메모장', '학년 일정', '학년 할 일', '일일계획·알림장', '협의·공지', '학년 명부', '학년 예산', '내 예산', '수업자료', '운영자료', '학년 문구', '내 문구'];
  const by = {}; R.forEach((r, i) => { r.i = i; (by[r.group] = by[r.group] || []).push(r); });
  box.innerHTML = `<p class="hint" style="margin:0 0 6px">${R.length}건</p>` + order.filter(g => by[g]).map(g => `<div class="sr-g"><h4>${g} <span>${by[g].length}</span></h4>${by[g].slice(0, 30).map(r => `<button type="button" class="sr-item" data-sr="${r.i}"><span class="d mono">${r.date ? mdShort(r.date) : ''}</span><span class="t"><b>${mark(r.title)}</b>${r.body ? `<span>${mark(cut(r.body))}</span>` : ''}</span></button>`).join('')}${by[g].length > 30 ? `<p class="hint">외 ${by[g].length - 30}건 · 검색어를 더 적어 주세요</p>` : ''}</div>`).join('');
}
$('#sr-input').addEventListener('input', () => { clearTimeout(SR.t); SR.t = setTimeout(runSearch, 120); });
$('#sr-input').addEventListener('keydown', e => { if (e.key === 'Enter'){ const b = $('#sr-results .sr-item'); if (b) b.click(); } });
$('#sr-results').addEventListener('click', e => {
  const b = e.target.closest('[data-sr]'); if (!b) return;
  const r = SR.list[+b.dataset.sr]; if (!r) return; const g = r.go;
  closeDlgs();
  if (g.t === 'j'){ if (g.e.cat === '할일') go('me-todo'); else { go('me'); if (g.e.date) setJDate(g.e.date); } }
  else if (g.t === 'stu'){ rosOpenCard(g.no); }
  else if (g.t === 'me') go('me');
  else if (g.t === 'sheet') go('me-sheet');
  else if (g.t === 'ros'){ go('roster'); setTimeout(() => { const c = $(`#ros-g [data-cls="${g.c}"]`); if (c) c.click(); }, 0); }
  else if (g.t === 'gday'){ go('grade'); S.dayOpen = true; S.selDate = g.k; S.month = new Date(fromYmd(g.k).getFullYear(), fromYmd(g.k).getMonth(), 1); if (S.db) listenDaily(); renderCal(); renderDay(); }
  else if (g.t === 'route') go(g.r);
  else go(g.t);
  window.scrollTo(0, 0);
});
$('#open-search').onclick = openSearch;
document.addEventListener('keydown', e => {
  if ((e.ctrlKey || e.metaKey) && (e.key === 'k' || e.key === 'K')){ e.preventDefault(); openSearch(); }
  else if (e.key === '/' && !e.target.closest('input, textarea, select, [contenteditable]') && $('#dlg-search').hidden){ e.preventDefault(); openSearch(); }
});

/* ================= 주간 수업일지 ================= */
const WK = {mode:'day', cache:{}};
function setJView(m){ WK.mode = m; setTimeout(placeStuCol, 0); $$('#j-view button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === m)); $('#j-dayview').hidden = m !== 'day'; $('#j-week').hidden = m !== 'week'; if (m === 'week') renderWeek(); }
$('#j-view').addEventListener('click', e => { const b = e.target.closest('[data-v]'); if (b) setJView(b.dataset.v); });
async function renderWeek(){
  const mon = mondayOf(S.jDate), days = [0, 1, 2, 3, 4].map(i => ymd(addDays(fromYmd(mon), i))), tk = ymd(today());
  const fri = fromYmd(days[4]);
  const w = weekAt(mon);
  $('#wk-label').textContent = `${w && w.no ? w.no + '주 · ' : ''}${fromYmd(mon).getMonth() + 1}.${fromYmd(mon).getDate()} ~ ${fri.getMonth() + 1}.${fri.getDate()}`;
  const draw = () => {
    const L = lunchAt();
    let h = `<div class="tablewrap"><table class="wk"><thead><tr><th></th>${days.map(k => { const d = fromYmd(k); return `<th class="${k === tk ? 'today' : ''}"><button type="button" class="linkbtn" data-wk-day="${k}">${d.getMonth() + 1}/${d.getDate()} (${WD[d.getDay()]})</button>${HOLIDAYS[k] ? `<small class="hol">${esc(HOLIDAYS[k])}</small>` : ''}</th>`; }).join('')}</tr></thead><tbody>`;
    const info = days.map(k => ({k, sf:subjFor(k), d:(WK.cache['d|' + k] || {}), g:(WK.cache['g|' + k] || null)}));
    for (let i = 0; i < 6; i++){
      if (i === L) h += `<tr class="lunch"><td colspan="6">점심</td></tr>`;
      h += `<tr><th class="p">${i + 1}교시</th>${info.map(x => {
        if (x.sf.off) return i === 0 ? `<td rowspan="6" class="off">${esc(x.sf.off)}</td>` : '';
        const p = (x.d.plan || [])[i] || {};
        const subj = p.s !== undefined && p.s !== null && p.s !== '' ? p.s : expand((x.sf.s || [])[i]);
        return `<td><b>${esc(subj || '')}</b>${p.t ? `<span class="topic">${esc(p.t)}</span>` : ''}${p.p ? `<span class="memo">${esc(p.p)}</span>` : ''}</td>`;
      }).join('')}</tr>`;
    }
    h += `<tr class="rowj"><th class="p">학급 기록</th>${info.map(x => { const js = S.journal.filter(e => covers(e, x.k) && e.cat !== '할일'); const att = js.filter(e => e.att); return `<td>${att.map(e => `<span class="chip red">${esc((e.students || []).map(n => n + '번').join(','))} ${attLabel(e.att)}</span>`).join('')}${js.length - att.length ? `<span class="hint">기록 ${js.length - att.length}개</span>` : ''}${planOn(x.k).map(it => `<span class="chip">평가 · ${esc(it.name)}</span>`).join('')}</td>`; }).join('')}</tr>`;
    h += `<tr class="rowm"><th class="p">메모</th>${info.map(x => `<td>${x.d.memo ? `<div class="pre">${esc(x.d.memo)}</div>` : ''}</td>`).join('')}</tr>`;
    $('#wk-table').innerHTML = h + '</tbody></table></div>';
  };
  draw();
  if (!S.db) return;
  const need = [];
  days.forEach(k => { if (S.uid) need.push(['d|' + k, DAYPATH(k)]); need.push(['g|' + k, 'daily/' + k]); });
  await Promise.all(need.map(async ([key, path]) => { try { const s = await S.db.doc(path).get(); WK.cache[key] = s.exists ? s.data() : null; } catch (e){} }));
  if (WK.mode === 'week' && mondayOf(S.jDate) === mon) draw();
}
$('#wk-prev').onclick = () => { setJDate(ymd(addDays(fromYmd(mondayOf(S.jDate)), -7))); renderWeek(); };
$('#wk-next').onclick = () => { setJDate(ymd(addDays(fromYmd(mondayOf(S.jDate)), 7))); renderWeek(); };
$('#wk-now').onclick = () => { setJDate(ymd(today())); renderWeek(); };
$('#j-week').addEventListener('click', e => { const b = e.target.closest('[data-wk-day]'); if (b){ setJDate(b.dataset.wkDay); setJView('day'); } });

/* ================= 아침 안내 (교실 도구) ================= */
const ROUTINE = () => `data/users/${S.uid}/routine`;
const MO = {size:1, day:null, dayKey:null, view:null};
/* 가+ / 가- 로 고른 글씨 크기를 이 컴퓨터에 기억해요 (새로고침·새 버전 뒤에도 그대로) */
try { const v = parseFloat(localStorage.getItem('gyomu.moSize')); if (v >= .7 && v <= 1.8) MO.size = v; } catch (e){}
const moSizeSet = v => { MO.size = Math.round(v * 100) / 100; $('#tool-morn').style.setProperty('--mo', MO.size); try { localStorage.setItem('gyomu.moSize', MO.size); } catch (e){} moFitSoon(); };
setTimeout(() => { const t = $('#tool-morn'); if (t) t.style.setProperty('--mo', MO.size); }, 0);
/* 아침 안내 날짜: 기본은 오늘, 화살표로 다음 등교일을 미리 써 둘 수 있어요 */
const moK = () => MO.view || ymd(today());
function rt(){ S.routine = S.routine || {items:[], done:{}, extra:{}}; if (!S.routine.extra) S.routine.extra = {}; if (!S.routine.done) S.routine.done = {}; return S.routine; }
function saveRoutine(){
  const r = rt(); const keep = ymd(addDays(today(), -120));
  ['done', 'extra'].forEach(f => Object.keys(r[f]).forEach(d => { if (d < keep) delete r[f][d]; }));
  queueSet(ROUTINE(), () => ({items:S.routine.items, done:S.routine.done, extra:S.routine.extra, updatedAt:Date.now()}), false);
}
/* 아침 안내 맞추기: 급식은 늘 세 줄 안, 시간표는 칸 안에 스크롤 없이 가장 크게 */
function moFit(){
  const tool = $('#tool-morn'); if (!tool || tool.hidden || $('#tools').hidden) return;
  const mo = parseFloat(getComputedStyle(tool).getPropertyValue('--mo')) || 1;
  const chips = $$('#mo-meal span');
  if (chips.length){
    let f = Math.round(23 * mo); const set = v => chips.forEach(c => { c.style.fontSize = v + 'px'; });
    set(f);
    const lines = () => new Set(chips.map(c => c.offsetTop)).size;
    while (f > 11 && lines() > 3){ f--; set(f); }
  }
  const card = $('#tool-morn .mo-tt'), ol = $('#mo-tt');
  if (card && ol){
    let f = Math.round(36 * mo); ol.style.setProperty('--ttf', f + 'px');
    while (f > 14 && card.scrollHeight > card.clientHeight + 1){ f--; ol.style.setProperty('--ttf', f + 'px'); }
  }
}
let moFitRaf = 0; const moFitSoon = () => { if (moFitRaf) return; moFitRaf = requestAnimationFrame(() => { moFitRaf = 0; moFit(); }); };
window.addEventListener('resize', moFitSoon);
function renderRoutine(){ if (!$('#tool-morn').hidden && !$('#tools').hidden) renderMorning(false); }
function moClock(){ const el = $('#mo-clock'); if (!el) return; const d = new Date(), h = d.getHours();
  el.textContent = `${h < 12 ? '오전' : '오후'} ${h % 12 || 12}:${String(d.getMinutes()).padStart(2, '0')}`; }
moClock(); setInterval(() => { if (!$('#tool-morn').hidden) moClock(); }, 1000);
setInterval(() => { if ($('#tool-morn').hidden || $('#tools').hidden || document.querySelector('.mo-pe-in')) return; const k = moK(); if (!(S.jDate === k && S.day)) renderMorning(true); }, 15000); /* 다른 창에서 고친 수업 계획 따라오기 */
async function renderMorning(fetchDay){
  if (MO.view && MO.view < ymd(addDays(today(), -60))) MO.view = null;
  const k = moK(), d = fromYmd(k), isT = k === ymd(today());
  $('#mo-date').innerHTML = `${d.getMonth() + 1}월 ${d.getDate()}일 ${WD[d.getDay()]}요일`;
  /* 미리 쓰는 중 · 지난 날 표시는 시계 뒤에 */
  $('#mo-hello').innerHTML = (isT ? '' : `<span class="ahead-tag">${k > ymd(today()) ? '미리 쓰는 중' : '지난 날'}</span> `) + esc(HOLIDAYS[k] ? HOLIDAYS[k] : isT ? '' : k > ymd(today()) ? '그날 아침에 이대로 떠요. 오늘 할 일·과목 메모를 미리 넣어 두세요.' : '지난 날 아침 안내예요.');
  $('#mo-today').setAttribute('aria-pressed', isT);
  /* 그날 결석한 학생 이름만 (사유·종류는 안 보여요) */
  { let ab = []; try { const ix = attIndex(); ab = rosterForTools().filter(r => { const a = ix[r.no + '|' + k]; return a && a.kind === '결석'; }).map(r => r.name); } catch (e){}
    $('#mo-abs').hidden = !ab.length; $('#mo-abs').innerHTML = ab.length ? `<b>결석</b> ${ab.map(esc).join(', ')}` : ''; }
  if (!S.uid){ $('#mo-list').innerHTML = '<li class="hint">로그인한 상태로 열어야 쓸 수 있어요.</li>'; return; }
  const r = rt(), dn = r.done[k] || {}, ex = r.extra[k] || [];
  const all = r.items.map(x => Object.assign({daily:true}, x)).concat(ex);
  const n = all.filter(x => dn[x.id]).length;
  $('#mo-count').textContent = all.length ? `${n}/${all.length}` : '';
  const ae = document.activeElement;
  if (!(MO.editing && $('#mo-list .mo-edf'))) $('#mo-list').innerHTML = all.length ? all.map(x => (x.imgs && x.imgs.length) ? `<li class="mo-img ${dn[x.id] ? 'on' : ''}"><div class="mo-imgs">${thumbsHtml(x.imgs, '')}</div><div class="mo-imgbar"><button type="button" class="mo-chk" data-mo="${esc(x.id)}" aria-pressed="${!!dn[x.id]}"><span class="box">${dn[x.id] ? '✓' : ''}</span><span class="t">${esc(x.name || '사진')}</span></button><button type="button" class="mo-ed" data-mo-edit="${esc(x.id)}" aria-label="설명 고치기" title="설명 고치기">✎</button>${IC_X(`data-mo-del="${esc(x.id)}"`, false, '사진 빼기')}</div></li>` : `<li class="${dn[x.id] ? 'on' : ''}"><button type="button" class="mo-chk" data-mo="${esc(x.id)}" aria-pressed="${!!dn[x.id]}"><span class="box">${dn[x.id] ? '✓' : ''}</span><span class="t">${esc(x.name)}</span></button><button type="button" class="mo-pin${x.daily ? ' on' : ''}" data-mo-pin="${esc(x.id)}" aria-pressed="${!!x.daily}" title="${x.daily ? '고정됨: 날마다 나와요 (누르면 풀어요)' : '고정하면 날마다 나와요'}" aria-label="${esc(x.name)} 고정">📌</button><button type="button" class="mo-ed" data-mo-edit="${esc(x.id)}" data-daily="${x.daily ? 1 : ''}" aria-label="${esc(x.name)} 고치기" title="고치기">✎</button>${IC_X(x.daily ? `data-mo-ddel="${esc(x.id)}"` : `data-mo-del="${esc(x.id)}"`, false, x.daily ? '매일 할 일에서 빼기' : '빼기')}</li>`).join('')
    : '<li class="hint">아래 칸에 할 일을 적어 넣으세요. 아침 독서처럼 날마다 하는 일은 📌를 누르면 매일 나와요.</li>';
  hydrateImgs();
  const live = kk => r.items.filter(x => !x.at || ymd(new Date(x.at)) <= kk);
  const days = []; for (let i = 0; i < 14; i++){ const kk = ymd(addDays(today(), -i)); if ((isSchoolDay(kk) && live(kk).length) || (r.done[kk] && Object.keys(r.done[kk]).length) || (r.extra[kk] || []).length) days.push(kk); }
  $('#mo-log').innerHTML = `<div class="tablewrap"><table class="led"><thead><tr><th>날짜</th><th>한 일</th><th>못 한 일</th></tr></thead><tbody>${days.map(kk => {
    const dd = r.done[kk] || {}, list = live(kk).concat(r.extra[kk] || []);
    const did = list.filter(x => dd[x.id]), not = list.filter(x => !dd[x.id]);
    return `<tr><td class="n">${mdShort(kk)} (${WD[fromYmd(kk).getDay()]})</td><td>${did.map(x => esc(x.name)).join(', ') || '<span class="hint">—</span>'}</td><td style="color:var(--danger)">${kk === k ? '' : not.map(x => esc(x.name)).join(', ')}</td></tr>`;
  }).join('') || '<tr><td colspan="3" class="hint">아직 기록이 없어요.</td></tr>'}</tbody></table></div><p class="hint" style="margin:4px 0 0">📌 고정한 일은 고정한 날부터 기록에 잡혀요.</p>`;
  // 시간표
  if (fetchDay || MO.dayKey !== k){
    MO.dayKey = k; MO.day = null;
    if (S.db) try { const sn = await S.db.doc(DAYPATH(k)).get(); MO.day = sn.exists ? sn.data() : null; } catch (e){}
  }
  const dsrc = (S.jDate === k && S.day) ? S.day : MO.day; /* 수업 계획을 고치면 바로 따라와요 */
  const sf = subjFor(k), plan = (dsrc && dsrc.plan) || [];
  if (sf.off) $('#mo-tt').innerHTML = `<li class="off">${esc(sf.off)}</li>`;
  else { const L = lunchAt(); let h = ''; for (let i = 0; i < 6; i++){ if (i === L) h += '<li class="lunch"><span class="p"></span><b>점심</b></li>'; const p = plan[i] || {}; const sj = p.s !== undefined && p.s !== null && p.s !== '' ? p.s : expand((sf.s || [])[i]); if (sj) h += `<li><span class="p">${i + 1}</span><b class="mo-sj" data-mo-subj="${i}" title="눌러서 과목 바꾸기">${esc(sj)}</b><span class="mo-pw">${(() => { const mm = [p.p, p.m].filter(Boolean).join(', '); return `<button type="button" class="mo-pe ${mm ? 'has' : ''}" data-mo-prep="${i}" title="준비물 · 메모 (수업 계획과 같은 칸)">${mm ? esc(mm) : '+ 메모'}</button>`; })()}</span></li>`; } $('#mo-tt').innerHTML = h || '<li class="off">시간표가 비어 있어요</li>'; }
  const ml = await mealFor(k);
  $('#mo-meal-card').hidden = !ml && !GAS;
  $('#mo-meal').innerHTML = ml ? ml.split(/\s*[,/]\s*/).filter(Boolean).map(x => `<span>${esc(x)}</span>`).join('') : `<p class="hint">${!GAS ? '' : !(S.settings.neis && S.settings.neis.code) ? '설정 → 나이스에서 학교를 고르면 급식이 떠요.' : NE.meal[k] === '' ? '오늘은 나이스에 급식 정보가 없어요.' : '급식을 불러오지 못했어요. 잠시 뒤 다시 떠요.'}</p>`;
  moFitSoon();
  if (ml === '' && NE.meal[k] === undefined && S.settings.neis && S.settings.neis.code && !MO.mealRetry){ MO.mealRetry = setTimeout(() => { MO.mealRetry = 0; renderRoutine(); }, 20000); }
}
$('#tool-morn').addEventListener('click', e => {
  if (!S.uid) return;
  const sjb = e.target.closest('[data-mo-subj]');
  if (sjb){
    const i = +sjb.dataset.moSubj, k = moK();
    const base = (S.jDate === k && S.day) ? S.day : (MO.day || {});
    const cur = sjb.textContent.trim();
    const inp = document.createElement('input'); inp.type = 'text'; inp.className = 'mo-pe-in mo-sj-in'; inp.value = cur; inp.maxLength = 12; inp.setAttribute('aria-label', (i + 1) + '교시 과목');
    sjb.replaceWith(inp); inp.focus(); inp.select();
    let done = false;
    const fin = ok => {
      if (done) return; done = true;
      const v = inp.value.trim();
      if (ok && v !== cur){
        const plan = Array.from({length:6}, (_, j) => Object.assign({}, (base.plan || [])[j] || {}));
        const bs = expand((subjFor(k).s || [])[i] || '');
        if (ttSetSubj(k, i, v)) plan[i].s = null; else plan[i].s = v === bs ? null : v;
        const data = Object.assign({}, base, {plan, date:k});
        if (S.jDate === k && S.day){ S.day = data; try { renderDayBoard(); } catch (e){} } MO.day = data;
        queueSet(DAYPATH(k), () => data, false);
        toast(`${i + 1}교시를 ${v ? expand(v) : '빈칸'}(으)로 바꿨어요. 시간표와 수업 계획에도 같이 바뀌어요.`);
      }
      renderMorning(false);
    };
    inp.addEventListener('keydown', ev => { if (ev.key === 'Enter'){ ev.preventDefault(); fin(true); } else if (ev.key === 'Escape'){ ev.preventDefault(); fin(false); } });
    inp.addEventListener('blur', () => fin(true));
    return;
  }
  const pe = e.target.closest('[data-mo-prep]');
  if (pe){
    const i = +pe.dataset.moPrep, k = moK();
    const base = (S.jDate === k && S.day) ? S.day : (MO.day || {});
    const pi = (base.plan || [])[i] || {}, cur = [pi.p, pi.m].filter(Boolean).join(', ');
    const inp = document.createElement('input'); inp.type = 'text'; inp.className = 'mo-pe-in'; inp.value = cur; inp.maxLength = 60; inp.setAttribute('aria-label', (i + 1) + '교시 메모');
    pe.replaceWith(inp); inp.focus(); inp.select();
    let done = false;
    const fin = ok => {
      if (done) return; done = true;
      const v = inp.value.trim();
      if (ok && v !== cur){
        const plan = Array.from({length:6}, (_, j) => Object.assign({}, (base.plan || [])[j] || {}));
        plan[i].p = v; delete plan[i].m; /* 수업 계획의 "준비물 · 메모" 칸과 같은 곳에 적어요 */
        const data = Object.assign({}, base, {plan, date:k});
        if (S.jDate === k && S.day){ S.day = data; try { renderDayBoard(); } catch (e){} } MO.day = data;
        queueSet(DAYPATH(k), () => data, false);
      }
      renderMorning(false);
    };
    inp.addEventListener('keydown', ev => { if (ev.key === 'Enter'){ ev.preventDefault(); fin(true); } else if (ev.key === 'Escape'){ ev.preventDefault(); fin(false); } });
    inp.addEventListener('blur', () => fin(true));
    return;
  }
  const r = rt(), k = moK();
  const c = e.target.closest('[data-mo]');
  if (c){ const dn = Object.assign({}, r.done[k] || {}); if (dn[c.dataset.mo]) delete dn[c.dataset.mo]; else dn[c.dataset.mo] = Date.now(); r.done = Object.assign({}, r.done, {[k]:dn}); saveRoutine(); renderMorning(false); return; }
  const ed = e.target.closest('[data-mo-edit]');
  if (ed){
    const id = ed.dataset.moEdit, daily = !!ed.dataset.daily, li = ed.closest('li');
    const cur = (daily ? r.items : (r.extra[k] || [])).find(x => x.id === id); if (!cur) return;
    MO.editing = true;
    li.innerHTML = `<form class="mo-edf"><input type="text" value="${esc(cur.name)}" maxlength="200" aria-label="할 일 고치기"><button type="submit" class="btn small primary">저장</button><button type="button" class="btn small" data-mo-cancel>취소</button></form>`;
    const inp = li.querySelector('input'); inp.focus(); inp.select();
    li.querySelector('form').addEventListener('submit', ev => {
      ev.preventDefault(); const v = inp.value.trim(); if (!v) return; MO.editing = false;
      const r = rt(); /* 쓰는 동안 기록이 새로 들어왔을 수 있어서 지금 것을 다시 잡아요 */
      if (daily) r.items = r.items.map(x => x.id === id ? Object.assign({}, x, {name:v.slice(0, 200)}) : x);
      else r.extra = Object.assign({}, r.extra, {[k]:(r.extra[k] || []).map(x => x.id === id ? Object.assign({}, x, {name:v.slice(0, 200)}) : x)});
      saveRoutine(); renderMorning(false); toast(daily ? '매일 할 일을 고쳤어요. 내일부터도 바뀐 이름으로 나와요.' : '고쳤어요.');
    });
    li.querySelector('[data-mo-cancel]').onclick = ev => { ev.stopPropagation(); MO.editing = false; renderMorning(false); };
    return;
  }
  if (e.target.closest('.mo-edf')) return;
  const pn = e.target.closest('[data-mo-pin]');
  if (pn){ const id = pn.dataset.moPin, inDaily = r.items.find(x => x.id === id);
    if (inDaily){ r.items = r.items.filter(x => x.id !== id); r.extra = Object.assign({}, r.extra, {[k]:(r.extra[k] || []).concat([{id, name:inDaily.name}])}); toast('고정을 풀었어요. 오늘만 남고 내일부터는 안 나와요.'); }
    else { const x = (r.extra[k] || []).find(y => y.id === id); if (!x) return; r.extra = Object.assign({}, r.extra, {[k]:(r.extra[k] || []).filter(y => y.id !== id)}); r.items = r.items.concat([{id, name:x.name, at:fromYmd(k).getTime()}]); toast('고정했어요. 날마다 나와요.'); }
    saveRoutine(); renderMorning(false); return; }
  const cr = e.target.closest('[data-mo-carry]');
  if (cr){ const x = (r.extra[k] || []).find(y => y.id === cr.dataset.moCarry); if (x){ const nx = moCarry([x], k); toast(nx ? `${fmtMD(nx)} 할 일에도 넣었어요.` : '다음 날에 이미 있어요.'); } return; }
  const d = e.target.closest('[data-mo-del]');
  if (d){ const gone = (r.extra[k] || []).find(x => x.id === d.dataset.moDel); r.extra = Object.assign({}, r.extra, {[k]:(r.extra[k] || []).filter(x => x.id !== d.dataset.moDel)}); saveRoutine(); renderMorning(false); ((gone && gone.imgs) || []).forEach(dropImage); return; }
  const dd = e.target.closest('[data-mo-ddel]');
  if (dd){ if (!twoStep(dd, '지울까요?')) return; r.items = r.items.filter(x => x.id !== dd.dataset.moDdel); saveRoutine(); renderMorning(false); }
});
/* 안 끝난 '오늘만' 할 일을 다음 등교일로 이어 가기 (이미 있으면 다시 넣지 않아요) */
function moCarry(list, k){
  const r = rt(), nx = nextSchoolDay(k), have = new Set((r.extra[nx] || []).map(y => y.name));
  const add = list.filter(x => !have.has(x.name)).map(x => Object.assign({id:rid(), name:x.name, carried:(x.carried || 0) + 1}, x.imgs ? {imgs:x.imgs.slice()} : {}));
  if (!add.length) return null;
  r.extra = Object.assign({}, r.extra, {[nx]:(r.extra[nx] || []).concat(add)}); saveRoutine(); renderMorning(false); return nx;
}
$('#mo-add').addEventListener('submit', e => {
  e.preventDefault(); if (!S.uid) return;
  const v = $('#mo-new').value.trim(); if (!v) return;
  const r = rt(), k = moK();
  r.extra = Object.assign({}, r.extra, {[k]:(r.extra[k] || []).concat([{id:rid(), name:v.slice(0, 200)}])});
  $('#mo-new').value = ''; saveRoutine(); renderMorning(false);
});
$('#mo-log-btn').onclick = () => { const pp = $('#mo-logpop'); pp.hidden = !pp.hidden; $('#mo-log-btn').setAttribute('aria-expanded', !pp.hidden); };
$('#mo-log-x').onclick = () => { $('#mo-logpop').hidden = true; $('#mo-log-btn').setAttribute('aria-expanded', 'false'); };
$('#mo-prev').onclick = () => { MO.view = prevSchoolDay(moK()); if (MO.view === ymd(today())) MO.view = null; renderMorning(true); };
$('#mo-next').onclick = () => { MO.view = nextSchoolDay(moK()); if (MO.view === ymd(today())) MO.view = null; renderMorning(true); };
$('#mo-today').onclick = () => { MO.view = null; renderMorning(true); };
$('#mo-big').onclick = () => moSizeSet(Math.min(1.8, MO.size + .15));
$('#mo-small').onclick = () => moSizeSet(Math.max(.7, MO.size - .15));
async function bulkLate(kind){
  const k = ymd(today());
  const late = S.journal.filter(e => e.cat === '할일' && !e.done && e.date && e.date < k);
  if (!late.length) return;
  const col = S.db.doc(PROFILE()).collection('journal');
  let n = 0;
  for (const e of late){ try { await col.doc(e.id).update(kind === 'today' ? {date:k} : {done:true}); n++; } catch (er){ wErr(er, false); break; } }
  toast(kind === 'today' ? `밀린 할 일 ${n}개를 오늘로 옮겼어요.` : `밀린 할 일 ${n}개를 끝냈어요.`);
}

/* ================= 칠판 모드 ================= */
const BD = {size:1};
function nextSchoolDay(k){ let d = fromYmd(k); for (let i = 0; i < 20; i++){ d = addDays(d, 1); const x = ymd(d); if (isSchoolDay(x)) return x; } return ymd(addDays(fromYmd(k), 1)); }
async function openBoard(k){
  const nx = nextSchoolDay(k);
  BD.k = k; BD.nx = nx;
  $('#board').hidden = false; document.body.classList.add('boarding');
  const d = fromYmd(k), n = fromYmd(nx);
  $('#bd-date').textContent = `${d.getMonth() + 1}월 ${d.getDate()}일 ${WD[d.getDay()]}요일`;
  $('#bd-next-h').textContent = `${n.getMonth() + 1}월 ${n.getDate()}일 (${WD[n.getDay()]}) 시간표`;
  $('#bd-notice').textContent = '불러오는 중…'; $('#bd-tt').innerHTML = ''; $('#bd-prep').innerHTML = '';
  let g = null, dn = null;
  if (S.db){
    try { const s = await S.db.doc('daily/' + k).get(); g = s.exists ? s.data() : null; } catch (e){}
    if (S.uid) try { const s = await S.db.doc(DAYPATH(nx)).get(); dn = s.exists ? s.data() : null; } catch (e){}
  }
  $('#bd-notice').textContent = g && g.notice ? g.notice : '아직 이 날 알림장이 없어요. 학년 공간 "일일계획·알림장"에 적으면 여기 떠요.';
  const sf = subjFor(nx), plan = (dn && dn.plan) || [];
  if (sf.off) $('#bd-tt').innerHTML = `<li class="off">${esc(sf.off)}</li>`;
  else { const L = lunchAt(); let h = ''; for (let i = 0; i < 6; i++){ if (i === L) h += '<li class="lunch">점심</li>'; const p = plan[i] || {}; const s = p.s !== undefined && p.s !== null && p.s !== '' ? p.s : expand((sf.s || [])[i]); if (s) h += `<li><span>${i + 1}</span><b>${esc(s)}</b></li>`; } $('#bd-tt').innerHTML = h || '<li class="off">시간표가 비어 있어요</li>'; }
  const prep = plan.map(p => p && p.p).filter(Boolean);
  if (dn && dn.memo) prep.push(dn.memo);
  $('#bd-prep').innerHTML = ''; /* 알림장에는 준비물을 안 넣어요 */
  const ml = await mealFor(k);
  $('#bd-meal').innerHTML = ml ? `<h3>오늘 급식</h3><p>${esc(ml)}</p>` : '';
}
function closeBoard(){ $('#board').hidden = true; document.body.classList.remove('boarding'); if (document.fullscreenElement) document.exitFullscreen().catch(() => {}); }
$('#bd-close').onclick = closeBoard;
$('#bd-big').onclick = () => { BD.size = Math.min(1.8, BD.size + .15); $('#board').style.setProperty('--bd', BD.size); };
$('#bd-small').onclick = () => { BD.size = Math.max(.7, BD.size - .15); $('#board').style.setProperty('--bd', BD.size); };
$('#bd-full').onclick = () => { const el = $('#board'); if (document.fullscreenElement) document.exitFullscreen().catch(() => {}); else if (el.requestFullscreen) el.requestFullscreen().catch(() => toast('이 화면에서는 전체 화면을 쓸 수 없어요.')); };
document.addEventListener('keydown', e => { if (e.key === 'Escape' && !$('#board').hidden) closeBoard(); });

/* ================= 구글 버전 전용: 나이스 · 구글 캘린더 ================= */
const GAS = window.__gasCall || null;
const NE = {meal:{}};
async function mealFor(k){
  const ne = S.settings.neis; if (!GAS || !ne || !ne.code) return '';
  if (NE.meal[k] !== undefined) return NE.meal[k];
  try { const r = await GAS('neisMeal', ne.office, ne.code, k.replace(/-/g, ''), k.replace(/-/g, '')); NE.meal[k] = r.filter(x => /중식/.test(x.kind) || r.length === 1).map(x => x.menu.replace(/\n/g, ', ')).join(' / '); }
  catch (e){ console.warn('급식', e); return ''; } /* 실패는 기억하지 않고 다음에 다시 물어요 */
  return NE.meal[k];
}
async function renderMeal(){
  const els = $$('.meal-today'); if (!els.length) return;
  const m = await mealFor(ymd(today()));
  els.forEach(el => { el.hidden = !m; el.innerHTML = m ? `<span class="d">급식</span><span class="t">${esc(m)}</span>` : ''; });
}
$('#ne-find').onclick = async () => {
  if (!GAS) return;
  const q = $('#ne-q').value.trim(); if (!q){ toast('학교 이름을 적어 주세요.'); return; }
  $('#ne-res').innerHTML = '<option>찾는 중…</option>';
  try {
    const r = await GAS('neisSchools', q);
    NE.schools = r;
    $('#ne-res').innerHTML = r.length ? r.map((s, i) => `<option value="${i}">${esc(s.name)} · ${esc(s.addr || '')}</option>`).join('') : '<option value="">찾지 못했어요</option>';
  } catch (e){ $('#ne-res').innerHTML = `<option value="">${esc(String(e.message || e).replace(/^.*neis:\s*/, ''))}</option>`; }
};
$('#ne-key-save').onclick = async () => {
  if (!GAS) return;
  try { await GAS('setNeisKey', $('#ne-key').value.trim()); $('#ne-key').value = ''; toast('나이스 인증키를 저장했어요.'); NE.meal = {}; renderMeal(); } catch (e){ toast(String(e.message || e).replace(/^.*?:\s*/, '')); }
};
$('#ne-import').onclick = async () => {
  const ne = S.settings.neis; if (!GAS || !ne){ toast('먼저 학교를 찾아 저장해 주세요.'); return; }
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  const sy = syStart(), from = `${sy}0301`, to = `${sy + 1}0228`;
  const b = $('#ne-import'); b.disabled = true; b.textContent = '가져오는 중…';
  try {
    const rows = await GAS('neisSchedule', ne.office, ne.code, from, to, (String(S.settings.gradeName).match(/\d/) || ['0'])[0]);
    const have = new Set(S.events.map(e => e.id));
    let n = 0;
    for (const r of rows){
      if (/토요휴업/.test(r.name)) continue;
      const id = 'neis-' + r.date + '-' + Array.from(r.name).reduce((h, c) => (h * 31 + c.charCodeAt(0)) >>> 0, 7).toString(36);
      if (have.has(id)) continue;
      const k = `${r.date.slice(0, 4)}-${r.date.slice(4, 6)}-${r.date.slice(6, 8)}`;
      await S.db.doc('events/' + id).set({date:k, time:null, title:`[학사] ${r.name}${r.off ? ' (' + r.off + ')' : ''}`, who:'전체', kind:r.off ? 'off' : guessKind(r.name) === 'etc' ? 'event' : guessKind(r.name), createdBy:S.uid, createdAt:Date.now(), src:'neis'}); n++;
    }
    toast(n ? `나이스 학사일정 ${n}개를 학년 일정에 넣었어요.` : '새로 넣을 학사일정이 없어요.');
  } catch (e){ toast('학사일정을 가져오지 못했어요. ' + String(e.message || e).replace(/^.*neis:\s*/, '')); }
  b.disabled = false; b.textContent = '학사일정 학년 일정으로 가져오기';
};
/* 구글 캘린더: 고른 것만 보내요 */
const GCALP = () => `data/users/${S.uid}/gcal`;
const GC = {busy:false, ev:{}};
const gcalOn = () => !!GAS && !!S.uid;
function gcalItem(key){
  const [t, id] = [key.slice(0, key.indexOf(':')), key.slice(key.indexOf(':') + 1)];
  if (t === 'ev'){ const e = S.events.find(x => x.id === id); return e && {title:`[${S.settings.gradeName || '학년'}] ${e.title}`, date:e.date, time:e.time || '', end:''}; }
  if (t === 'tk'){ const e = S.tasks.find(x => x.id === id); return e && e.due && !e.done && {title:`[학년 할 일] ${e.title}`, date:e.due, time:'', end:''}; }
  if (t === 'j'){ const e = S.journal.find(x => x.id === id); if (!e || !e.date || (e.cat === '할일' && e.done)) return null; const nm = (e.students || []).map(stuName).join(', '); return {title:e.cat === '할일' ? `[할 일] ${e.text}` : `[${e.cat}] ${nm ? nm + ' ' : ''}${e.text}`, date:e.date, time:e.time || '', end:e.end || ''}; }
  return null;
}
const gsig = it => [it.title, it.date, it.time, it.end].join('|');
const gcalHas = key => !!(((S.gcal || {}).sent || {})[key]);
function gCalSlot(){ const el = $('#g-calslot'); if (!el) return; const id = S.editEvent; const b = id && gcalOn() ? calBtn('ev:' + id) : ''; el.innerHTML = b ? `<span class="hint">내 구글 캘린더 (나에게만)</span>${b}` : ''; el.hidden = !b; }
function calBtn(key){ if (!gcalOn()) return ''; const on = gcalHas(key); return `<button type="button" class="btn small calbtn ${on ? 'on' : ''}" data-cal="${esc(key)}" title="${on ? '내 구글 캘린더에서 빼기' : '내 구글 캘린더에 넣기'}" aria-pressed="${on}">${on ? '캘린더 ✓' : '캘린더에'}</button>`; }
function saveGcal(){ queueSet(GCALP(), () => ({target:S.gcal.target || 'app', show:!!S.gcal.show, sent:S.gcal.sent || {}, updatedAt:Date.now()}), false); }
async function gcalToggle(key, force){
  if (!gcalOn()) return;
  S.gcal = S.gcal || {target:'app', show:false, sent:{}}; S.gcal.sent = Object.assign({}, S.gcal.sent);
  const cur = S.gcal.sent[key];
  try {
    if (cur && force !== true){ await GAS('calDel', cur.gid, S.gcal.target || 'app'); delete S.gcal.sent[key]; toast('구글 캘린더에서 뺐어요.'); }
    else { const it = gcalItem(key); if (!it){ toast('날짜가 있는 기록만 캘린더에 넣을 수 있어요.'); return; } const gid = await GAS('calPut', it, cur ? cur.gid : '', S.gcal.target || 'app'); S.gcal.sent[key] = {gid, sig:gsig(it)}; if (force !== true) toast('구글 캘린더에 넣었어요.'); }
    saveGcal(); rerenderCal();
  } catch (e){ toast('구글 캘린더에 연결하지 못했어요. ' + String(e.message || e).replace(/^.*?:\s*/, '')); }
}
function rerenderCal(){ if (S.space === 'me') renderMe(); else { renderDay(); renderTasks(); } }
async function gcalSync(){
  if (S.arc || !gcalOn() || GC.busy || !S.gcal || !S.gcal.sent) return;
  if (S.pending.size) return;
  GC.busy = true;
  try {
    const sent = Object.assign({}, S.gcal.sent); let ch = false;
    for (const [key, v] of Object.entries(sent)){
      const it = gcalItem(key);
      if (!it){ try { await GAS('calDel', v.gid, S.gcal.target || 'app'); } catch (e){} delete sent[key]; ch = true; continue; }
      if (gsig(it) !== v.sig){ try { const gid = await GAS('calPut', it, v.gid, S.gcal.target || 'app'); sent[key] = {gid, sig:gsig(it)}; ch = true; } catch (e){} }
    }
    if (ch){ S.gcal.sent = sent; saveGcal(); }
  } finally { GC.busy = false; }
}
let gcalTimer; function gcalSoon(){ if (S.arc || !gcalOn()) return; clearTimeout(gcalTimer); gcalTimer = setTimeout(gcalSync, 4000); }
async function loadGEvents(){
  if (!gcalOn() || !S.gcal || !S.gcal.show) { GC.ev = {}; return; }
  const a = ymd(addDays(today(), -7)), b = ymd(addDays(today(), 35));
  try { const r = await GAS('calEvents', a, b); const m = {}; r.forEach(e => { (m[e.date] = m[e.date] || []).push(e); }); GC.ev = m; if (S.space === 'me') { renderToday(); if (S.meTab === 'day') renderDayBoard(); } } catch (e){ GC.ev = {}; }
}
const gEventsOn = k => (GC.ev[k] || []);
function addAfter(key, sel){ if (gcalOn() && $(sel) && $(sel).checked) gcalToggle(key, true); }
['#cal-also-g', '#cal-also-j'].forEach(id => { const el = $(id); if (!el) return; try { el.checked = localStorage.getItem('cal' + id) === '1'; } catch (e){} el.addEventListener('change', () => { try { localStorage.setItem('cal' + id, el.checked ? '1' : '0'); } catch (e){} }); });


/* ---------- 구글 계정 바꾸기 (구글 버전) ---------- */
const APP_URL_FALLBACK = '';
function acctUrls(){
  const w = window.__gasWho || {};
  const base = (w.appUrl && /\/exec$/.test(w.appUrl)) ? w.appUrl : APP_URL_FALLBACK;
  const m = base.match(/^(https:\/\/script\.google\.com)(\/a\/macros\/[^/]+|\/macros)\/s\/([^/]+)\/(exec|dev)/);
  const nth = m ? [0, 1, 2, 3].map(n => `${m[1]}${m[2].startsWith('/a/') ? '/u/' + n + m[2] : '/macros/u/' + n}/s/${m[3]}/exec`) : [];
  return {base, nth};
}
function openAcct(){
  const w = window.__gasWho || {}, u = acctUrls();
  const err = window.__gasWhoErr;
  $('#ac-email').textContent = w.email || (window.__gasWho || err ? '알 수 없음' : '(확인 중)');
  let st;
  if (err) st = '교무수첩 서버에 연결하지 못했어요: ' + err + ' · 만든 선생님께 Code.gs를 새로 붙여 넣고 "새 버전"으로 배포했는지 확인해 달라고 해 주세요.';
  else if (w.deployOk === false) st = '만든 선생님의 배포 설정 문제예요. 배포 관리 → 편집에서 "다음 사용자 인증 정보로 실행"을 "웹 앱에 액세스하는 사용자"로 바꾸고 "새 버전"으로 배포해야 열려요. 계정을 바꿔도 해결되지 않아요.';
  else if (w.sharedOk === false) st = '이 계정으로 열 수 있는 학년 공간이 없어요. 학교 계정으로 바꾸거나, 설정·위 안내의 "학년 공간 정하기"에서 초대 링크로 들어가거나 새로 만들어요.';
  else if (w.email) st = '학년 공유 기록을 열 수 있는 계정이에요.';
  else st = '아직 서버 답을 기다리는 중이에요. 잠시 뒤 다시 눌러 보세요. 계속 이렇게 나오면 만든 선생님께 Code.gs를 새로 붙여 넣었는지 확인해 달라고 해 주세요.';
  $('#ac-state').textContent = st;
  const cont = u.base || '';
  $('#ac-choose').href = 'https://accounts.google.com/AccountChooser?continue=' + encodeURIComponent(cont);
  $('#ac-choose').hidden = false;
  $('#ac-nth').innerHTML = u.nth.map((x, i) => `<a class="btn small" href="${esc(x)}" target="_top" rel="noopener">${i + 1}번째 로그인 계정</a>`).join('');
  openDlg('#dlg-acct');
}
function renderAcctChip(){
  const w = window.__gasWho, el = $('#acct-chip'); if (!el) return;
  if (!w || !w.email){ el.hidden = true; return; }
  el.hidden = false; el.textContent = w.email.split('@')[0] + (w.sharedOk === false ? ' ⚠' : '');
  el.classList.toggle('warn', w.sharedOk === false);
}
window.addEventListener('gas-who', () => { renderAcctChip(); banner($('#banner-text').textContent || ''); if (!$('#dlg-acct').hidden) openAcct(); });
renderAcctChip(); if (window.__gasWho && window.__gasWho.sharedOk === false) banner('');

/* ---------- 학년 공간 정하기 · 초대 (구글 버전) ---------- */
let gradePickShown = false;
function gradePickSoon(){
  if (!window.__GAS_MODE) return;
  $('#bn-grade').hidden = false;
  banner('아직 들어간 학년 공간이 없어요. 나의 공간은 그대로 쓸 수 있어요.');
  if (!gradePickShown){ gradePickShown = true; setTimeout(openGradePick, 300); }
}
function openGradePick(){
  const w = window.__gasWho || {};
  $('#gj-email').textContent = w.email || '(확인 중)';
  $('#gj-why').textContent = window.__gasJoinErr ? window.__gasJoinErr
    : w.sharedOk === false && !w.noGrade ? '이 계정으로는 지금 학년 공유 기록 시트를 열 수 없어요. 다른 계정으로 바꾸거나, 초대를 받거나, 새로 만들어요.'
    : w.sharedOk === false ? '이 계정으로 들어간 학년 공간이 아직 없어요.'
    : '지금 학년 공간에서 다른 학년 공간으로 옮겨요. 지금 공간의 기록은 그대로 남아요.';
  $('#gj-msg').textContent = ''; $('#gj-name').value = $('#gj-name').value || (S.settings.gradeName || '');
  closeDlgs(); openDlg('#dlg-grade');
}
async function gradeEntered(msg){
  $('#gj-msg').textContent = '학년 공간을 불러오는 중…';
  try {
    const w = await window.__gasReset();
    window.__gasJoinErr = '';
    S.isOwner = !!(w && w.isOwner);
    if (!S.uid && w && w.uid){ S.uid = w.uid; S.privateOk = true; S.privateOffMsg = ''; startPrivate(); }
    if (w && w.sharedOk){ S.canWrite = true; document.body.classList.remove('ro'); $('#bn-grade').hidden = true; banner(''); }
    renderAcctChip(); renderStrip(); renderAll(); closeDlgs(); toast(msg);
  } catch (e){ $('#gj-msg').textContent = '불러오지 못했어요. 페이지를 다시 열어 주세요.'; }
}
$('#gj-join').onclick = async () => {
  const code = $('#gj-code').value.trim(); if (!code){ $('#gj-code').focus(); return; }
  const b = $('#gj-join'); b.disabled = true; $('#gj-msg').textContent = '들어가는 중…';
  try { await window.__gasCall('joinGrade', code); await gradeEntered('학년 공간에 들어왔어요.'); }
  catch (e){ $('#gj-msg').textContent = String((e && e.message) || e).replace(/^.*missing:\s*/, ''); }
  finally { b.disabled = false; }
};
$('#gj-new').onclick = async () => {
  const b = $('#gj-new');
  if (!twoStep(b, '새로 만들까요? 한 번 더')) return;
  b.disabled = true; $('#gj-msg').textContent = '내 드라이브에 학년 공유 기록 시트를 만드는 중…';
  try { await window.__gasCall('createGrade', $('#gj-name').value.trim() || '3학년', +$('#gj-count').value || 4); await gradeEntered('새 학년 공간을 만들었어요. 설정에서 동학년 선생님을 초대해 보세요.'); }
  catch (e){ $('#gj-msg').textContent = '만들지 못했어요. ' + String((e && e.message) || e).slice(0, 120); }
  finally { b.disabled = false; }
};
function inviteLink(){
  const w = window.__gasWho || {}; const base = (w.appUrl && /\/exec$/.test(w.appUrl)) ? w.appUrl : '';
  return base && w.gradeId ? `${base}?g=${w.gradeId}` : '';
}
function renderGradeInvite(){
  const w = window.__gasWho || {};
  $('#gi-cur').textContent = w.sharedOk ? `지금 학년 공간: ${S.settings.gradeName || ''} · ${S.isOwner ? '내가 만든 공간이에요.' : '동학년 선생님이 만든 공간이에요.'}` : '아직 들어간 학년 공간이 없어요.';
  $('#gi-owner').hidden = !(w.sharedOk && S.isOwner);
  $('#gi-link').value = inviteLink();
  $('#gi-link').closest('.row').hidden = !$('#gi-link').value;
}
$('#open-settings').addEventListener('click', () => { if (window.__GAS_MODE) renderGradeInvite(); $$('#gi-box textarea, #gi-box input').forEach(el => { el.disabled = false; }); });
$('#gi-send').onclick = async () => {
  const v = $('#gi-emails').value.trim(); if (!v){ $('#gi-emails').focus(); return; }
  const b = $('#gi-send'); b.disabled = true;
  try {
    const r = await window.__gasCall('inviteGrade', v);
    $('#gi-emails').value = (r.bad || []).join('\n');
    toast(r.ok && r.ok.length ? `${r.ok.length}명을 초대했어요. 초대 링크를 보내 주세요.` : '초대할 구글 계정을 찾지 못했어요.');
    if (r.bad && r.bad.length) toast(`${r.bad.join(', ')} 은(는) 초대하지 못했어요. 주소를 확인해 주세요.`);
  } catch (e){ toast(String((e && e.message) || e).replace(/^.*missing:\s*/, '').slice(0, 120)); }
  finally { b.disabled = false; }
};
/* 동학년 빼기: 학년 공간에서 빼고, 지난 학년도 보관함은 계속 볼 수 있게 해요 */
$('#gi-rt-open').onclick = async () => {
  const box = $('#gi-rt'); if (!box.hidden){ box.hidden = true; return; }
  box.hidden = false; box.innerHTML = '<p class="hint" style="margin:0">동학년 선생님을 찾는 중…</p>';
  try {
    const list = await window.__gasCall('gradeMembers');
    box.innerHTML = list.length ? `<p class="hint" style="margin:0">뺄 선생님을 고르세요. 빠진 선생님은 우리 학년 공간에 더 못 들어오지만, <b>지난 학년도 보관함</b>은 설정에서 계속 열어 볼 수 있어요.</p>`
      + list.map((m, i) => `<label class="row" for="gi-rt-${i}"><input type="checkbox" id="gi-rt-${i}" data-rtem="${esc(m.email)}"> <span>${esc(m.name || '')} <span class="hint">${esc(m.email)}</span></span></label>`).join('')
      + '<div class="row"><button type="button" class="btn small danger" id="gi-rt-go">고른 선생님 빼기</button></div>'
      : '<p class="hint" style="margin:0">함께 쓰는 동학년 선생님이 없어요.</p>';
  } catch (e){ box.innerHTML = `<p class="hint" style="margin:0">${esc(String((e && e.message) || e).replace(/^.*missing:\s*/, '').slice(0, 120))}</p>`; }
};
$('#gi-rt').addEventListener('click', async e => {
  const b = e.target.closest('#gi-rt-go'); if (!b) return;
  const ems = $$('#gi-rt [data-rtem]').filter(x => x.checked).map(x => x.dataset.rtem);
  if (!ems.length){ toast('뺄 선생님을 골라 주세요.'); return; }
  if (!twoStep(b, `${ems.length}명을 학년 공간에서 뺄까요?`)) return;
  b.disabled = true; b.textContent = '빼는 중…';
  const run = async force => window.__gasCall('retireMembers', ems, !!force);
  try {
    let r;
    try { r = await run(false); }
    catch (er){ if (!/noarc/.test(String((er && er.message) || er))) throw er; b.disabled = false; b.textContent = '보관함 없이 그냥 빼기'; setTimeout(() => { b.id = 'gi-rt-force'; }, 0); toast('아직 보관한 학년도가 없어요. 먼저 아래 "새 학년도 시작하기"로 보관하면 그 선생님들도 지난 기록을 볼 수 있어요.'); return; }
    $('#gi-rt').hidden = true;
    toast(`${r.ok.length}명을 뺐어요.${r.archived ? ' 지난 학년도 보관함은 계속 볼 수 있어요.' : ''}${r.bad.length ? ' 못 뺀 선생님: ' + r.bad.join(', ') : ''}`);
  } catch (er){ b.disabled = false; b.textContent = '고른 선생님 빼기'; toast(String((er && er.message) || er).replace(/^.*missing:\s*/, '').slice(0, 120)); }
});
$('#gi-rt').addEventListener('click', async e => {
  const b = e.target.closest('#gi-rt-force'); if (!b) return;
  const ems = $$('#gi-rt [data-rtem]').filter(x => x.checked).map(x => x.dataset.rtem); if (!ems.length) return;
  if (!twoStep(b, '지난 기록 없이 뺄까요?')) return;
  b.disabled = true;
  try { const r = await window.__gasCall('retireMembers', ems, true); $('#gi-rt').hidden = true; toast(`${r.ok.length}명을 뺐어요.`); }
  catch (er){ b.disabled = false; toast(String((er && er.message) || er).replace(/^.*missing:\s*/, '').slice(0, 120)); }
});
$('#gi-copy').onclick = async () => {
  const v = $('#gi-link').value; if (!v) return;
  try { await navigator.clipboard.writeText(v); toast('초대 링크를 복사했어요.'); }
  catch (e){ $('#gi-link').select(); toast('링크를 골라 두었어요. Ctrl+C로 복사해 주세요.'); }
};
window.addEventListener('gas-who', () => { const w = window.__gasWho; if (w && w.deployOk !== false && w.sharedOk === false) gradePickSoon(); });
if (window.__gasNoGrade) gradePickSoon();


/* ---------- 버전 · 바뀐 것 알림 ---------- */
const APP_VERSION = '2.40';
const CHANGELOG = [
  ['2.40', '12월 31일', [
    '아침 안내 시간표에서 과목 이름을 누르면 바로 바꿀 수 있어요. 학기 시간표·학급일지 수업 계획에도 같이 바뀌어요.',
    '학급일지 수업 계획에서 과목을 바꿔도 학기 시간표에 같이 적혀요. (학기 시간표가 없는 주는 그날만 바뀌어요)',
  ]],
  ['2.39', '12월 30일', [
    '학년 공간에 "수요조사" 탭이 생겼어요. 부장님이 조사를 만들면 담임마다 자기 반 학생 칸만 누르고, 반별·학년 합계가 저절로 모여요. 집계표·학생별 응답을 한글 표로 복사할 수 있어요.',
    '수요조사: "여러 개 고르기 (중복)" 질문이 생겼어요. 한 학생(선생님)이 여러 개를 골라도 각각 세어져요.',
    '내가 아직 답하지 않은 수요조사가 있으면 학년 공간 "수요조사" 탭에 숫자가 뜨고, 오늘 화면 위쪽에 "답할 수요조사 ○개 →"가 보여요.',
    '수요조사: "선생님별" 조사도 만들 수 있어요. 선생님마다 자기 줄에 답하고(전담 선생님 포함), 합계와 누가 뭐라고 답했는지 한눈에 보여요.',
    '수요조사: 한 조사에 질문을 여러 개 넣을 수 있어요 (예: 신청/미신청 + 옷 사이즈). 질문 틀을 누르면 학생 칸에서 어떻게 보이는지 미리 보여 줘요.',
    '협의·공지: [끝남]을 누르면 첫 화면에서 빠지고, 협의·공지 탭 아래 "끝난 공지"에 모여요.',
    '학년 명부에 [전입·전출]이 생겼어요. 전입 학생을 넣고 전출을 표시하면 반별 인원(남·여·계)이 저절로 바뀌고, 기록이 날짜순으로 남아요.',
    '특별수업 주간표에서 [빈 반 보기]를 켜면 칸마다 비어 있는 반이 보여요. 누르면 그 시간으로 일정 넣기가 바로 열려요.',
  ]],
  ['2.38', '12월 28일', [
    '학년 첨부파일 폴더: 이미 함께 쓰는 선생님께 "폴더가 공유되었어요" 메일이 자꾸 가지 않게 했어요. (Code.gs 새 버전 배포 필요)',
    '설정 → 동학년 초대 칸에 [동학년 빼기]가 생겼어요. 빠진 선생님은 학년 공간에 못 들어오지만, 지난 학년도 보관함은 설정에서 계속 열어 볼 수 있어요. (Code.gs 새 버전 배포 필요)',
  ]],
  ['2.37', '12월 23일', [
    '학년 공간(넓은 화면): 왼쪽(오늘·넣기·우리 학년)과 오른쪽(참고사항·공지) 칸이 따로 움직여요. 왼쪽 일정이 길어져도 공지가 밀려 내려가지 않아요.',
    '수업자료: 링크 주소 옆에 [주소 복사] 버튼이 생겼어요. 크롬 말고 다른 브라우저에 붙여 넣을 때 써요.',
    '학년 공간: 다른 탭(수업자료 등)으로 갈 때 오늘 화면 칸이 따라오던 문제를 막았어요.',
  ]],
  ['2.36', '12월 21일', [
    '전담 수업일지(한 주 보기): 반 옆 ⇄를 누르고 다른 칸을 누르면 이번 주만 그 시간으로 옮겨요(수업이 있으면 서로 바꿔요). [되돌리기]로 바로 되돌려요.',
    '전담 보강: 쉬는 날·바뀐 시간표로 빠진 수업을 반별로 세어 "보강할 수업 ○시간"과 빠진 날을 보여 줘요. 빈칸의 +를 누르면 가장 많이 모자란 반부터 골라 바로 넣어요.',
    '전담 진도표: 학년자료의 교과서 진도표(전 학년·전 출판사)를 과목·출판사·학기만 골라 바로 넣어요. 차시·학습 주제·쪽수까지 들어가요.',
    '자료·공지: 제목을 비워도 내용 첫 줄로 제목을 붙여 저장해요. 쓰는 중에 [+ 자료 올리기]를 다시 눌러도 쓰던 글이 지워지지 않아요.',
    '학급일지 [한 주]를 눌러도 세 칸 배치(왼쪽 적기·기록, 가운데, 오른쪽 학생)가 그대로이고 가운데에 한 주 표가 떠요.',
  ]],
  ['2.35', '12월 18일', [
    '시간표: 학기 전체 시간표에서 칸을 고칠 때 칸 너비가 바뀌지 않고 그 칸 위에서만 글자를 고쳐요.',
  ]],
  ['2.34', '12월 17일', [
    '빨리 열기: 처음 열 때 오늘 앞뒤 기록과 설정만 먼저 받아 화면을 띄우고, 지난 기록·수업자료 등은 곧바로 이어서 받아요. (새 Code.gs로 바꾼 뒤부터)',
    '새 창으로 연 교실 도구(아침 안내 등) 위쪽에 [교무수첩 열기]가 생겼어요. 누르면 교무수첩 첫 화면이 새 창으로 열려요.',
    '처음 열 때나 교실 도구를 열 때 기록을 받는 동안 위쪽에 "기록을 불러오는 중이에요" 알림이 떠요.',
    '교실 도구를 누를 때마다 새 창이 하나 더 열려요. 이미 띄운 아침 안내 창은 그대로 두고 타이머 등을 따로 띄울 수 있어요.',
  ]],
  ['2.33', '12월 16일', [
    '알림장 쓰는 칸 글씨를 굵게 했어요. 안전 문구를 분류마다 10개씩 더 넣었어요(모두 90개).',
    '알림장·아침 안내: "미리 쓰는 중" 표시를 날짜·시계 뒤로 옮겼어요. 알림장 쓰는 칸 글씨를 1.5배(42px)로 키웠어요.',
  ]],
  ['2.32', '12월 15일', [
    '알림장: 화면 전체를 쓰도록 넓혔어요. 알림장 칸이 왼쪽에 넓게, 아래 끝까지 늘어나고 글씨도 28px로 커졌어요.',
    '수업자료 단원 목차: 고쳐진 진도표로 바꿨어요. 교학사(미술·체육·실과)와 5·6학년 과학 비상(강석진)이 새로 들어갔어요.',
  ]],
  ['2.31', '12월 11일', [
    '학년 공간 첫 화면(넓은 화면): 왼쪽 일정·할 일 넣기 아래에 "우리 학년"(다가오는 학년 일정 · 끝낼 일)이 떠요. 학년 참고사항은 오른쪽 위, 공지는 그 아래로 옮겼어요. 화면 전체는 스크롤 없이 칸마다 따로 스크롤돼요.',
    '수업자료 단원 목차: 1~6학년 모든 과목·출판사 진도표(업무가방 교육과정부)를 넣었어요. 과목을 고르고 출판사만 고르면 1·2학기 대단원이 바로 들어가요. 5·6학년 실과, 1·2학년 통합 과목도 생겼어요.',
    '시간표: "전담 시간 정하기"에서 요일·교시마다 전담 과목을 골라 두면 그 자리만 전담으로 세고, [이 학기 모든 주를 이대로 채우기]로 학기 전체를 한꺼번에 바꿔요(휴일은 그대로).',
    '시간표: 전담 과목마다 학기 목표 시수를 적으면 지금 시간표와 견줘서 "딱 맞아요 / ○시간 넘쳐요 / ○시간 모자라요"를 보여 줘요. 위쪽 학기 단추로 1학기·2학기를 바꿔 가며 따로 적어요.',
    '시간표: 아래 과목별 시간에서 과목을 누르면 전담 과목으로 표시돼요. 전담 칸은 파랗게 보이고, 담임 시간 · 전담 시간을 따로 세어 줘요.',
    '시간표: 아래 "학기 전체 시간표"에서도 칸을 누르면 그 자리에서 과목을 고쳐요(Enter 저장, Esc 취소). 주 번호나 기간을 누르면 전처럼 위에서 그 주가 열려요.',
    '수업 계획 "준비물 · 메모" 제목 옆에 "☀ 아침 안내에 함께 보여요" 표시를 달았어요.',
    '평가: 과목 탭을 고르면 옆에 ✎(과목 이름 고치기)와 ×(과목째 지우기)가 나와요. 잘못 적은 과목을 고치거나 지울 수 있어요.',
    '상담 탭: 적는 동안 알아본 학생(번호·이름)과 날짜를 아래에 보여 줘요. 학생을 못 찾으면 빨갛게 알려 줘요. 길게 쓰면 칸이 아래로 늘어나요.',
    '나의 공간 적기 칸: 길게 쓰면 옆으로 밀리지 않고 아래로 늘어나요. 버튼·캘린더 칸도 제자리에 있어요. Enter는 적기, Shift+Enter는 줄 바꿈이에요.',
  ]],
  ['2.30', '12월 10일', [
    '아침 안내: 가+ / 가- 로 맞춘 글씨 크기를 기억해요. 전에는 새로고침하거나 새 버전이 나오면 원래 크기로 돌아갔어요.',
    '아침 안내: 시간표 옆 메모 글씨를 조금 키웠어요. 📌 고정한 할 일을 ✎로 고쳐도 원래대로 돌아가던 문제를 고쳤어요.',
  ]],
  ['2.29', '12월 9일', [
    '예전에 아침 안내에 써 둔 메모도 그날을 열면 수업 계획 "준비물 · 메모" 칸으로 합쳐져요.',
    '알림장(만들기·크게 보기)에 수업 계획 준비물이 저절로 들어가지 않게 했어요.',
    '아침 안내 시간표 옆 메모 글씨를 작게 했어요. 이 메모는 나의 공간 수업 계획의 "준비물 · 메모" 칸과 같은 칸이라, 어느 쪽에서 고쳐도 서로 바로 바뀌어요.',
  ]],
  ['2.28', '12월 8일', [
    '수업자료: 링크를 누르면 바로 새 탭으로 열리고 주소도 복사돼요. 유튜브 주소는 앞에 빨간 유튜브 표시가 붙어요. (글·사진·파일 자료는 전처럼 눌러서 보기)',
    '학년 공간 첫 화면(넓은 화면): 공지를 달력 오른쪽에 길게, 학년 참고사항은 왼쪽 넣기 칸 아래로 옮겼어요.',
    '아침 안내: 시간표 글씨를 더 크게, 줄 간격을 넓혔어요. 급식 글씨도 조금 키웠어요(여전히 세 줄 안).',
    '아침 안내 할 일: "오늘만" 표시를 없애고, 📌로 고정하면 날마다 나와요("매일 할 일 고치기" 칸은 없앴어요). 지난 기록은 위쪽 [지난 기록] 버튼으로 봐요. 사진 버튼은 📷, "더하기"는 "추가"로 바꿨고, 아래 "안 끝난 일 내일도" 버튼은 뺐어요.',
    '아침 안내: 날짜 아래 안내 글을 시계 오른쪽으로 옮기고 "좋은 아침이에요!"는 뺐어요. 시간표는 칸 안에서 스크롤 없이 가장 크게, 급식은 늘 세 줄 안에 들어가게 글씨 크기를 맞춰요. 할 일에 넣은 사진이 잘리지 않고 할 일 칸 안에서 스크롤돼요.',
    '표에서 복사해 한글(HWP) 표에 붙이면 한 칸에 하나씩 들어가요. 학생명부에서 칸을 골라 복사하거나, 다른 표를 끌어서 복사해도 돼요.',
  ]],
  ['2.27', '12월 7일', [
    '여기저기 있던 고치기·삭제 버튼을 모두 같은 아이콘으로 바꿨어요: ✎ 고치기, × 지우기(한 번 더 누르면 지워져요). 공지, 수업자료, 나의 공간 기록·할 일, 평가, 운영자료, 자주 쓰는 문구, 탭 정리, 생활지도 기록 등.',
    '기록 불러오기를 빠르게: 바뀐 게 없으면 구글 시트를 열지 않고 바로 답해요. 나만 보는 기록을 저장할 때 다른 선생님 저장을 기다리지 않아요. (Code.gs 새 버전 배포 후)',
  ]],
  ['2.26', '12월 4일', [
    '아침 안내: 화면이 낮을 때 시간표 글씨가 작아지던 것을 원래 크기로 돌렸어요.',
    '아침 안내: 새 창으로 열 때 급식이 안 뜨던 것을 고쳤어요. 급식을 못 불러오면 잠시 뒤 다시 불러와요.',
    '화면 프로그램을 받는 서버가 느리면 다른 서버로 바꿔서 받아요.',
  ]],
  ['2.25', '12월 3일', [
    '나의 공간 첫 화면: 맨 위 오늘·내 할 일 칸 너비를 아래 칸(적기 칸·수업 계획)과 맞췄어요.',
    '날짜 칸의 일정 옆 버튼을 아이콘으로 줄였어요: ✎ 고치기, × 지우기(한 번 더 누르면 지워져요). 구글 캘린더에 보내기는 ✎ 고치기 창 안으로 옮겼고, 보낸 일정에는 📅 표시가 붙어요. 일정 이름이 한 줄로 길게 보여요.',
    '학년 공간 첫 화면 왼쪽 위에 늘 고른 날의 일정·할 일 칸이 떠요. 처음에는 오늘이 보이고, 연한 보라 바탕과 "오늘" 표시로 구분돼요.',
    '학년 공간 "달력" 탭을 없애고 첫 화면으로 합쳤어요. 첫 화면 달력에서 날짜를 누르면(오늘 포함) 왼쪽 위에 그날 일정·할 일이 떠서 바로 고치기·지우기를 하고, 아래 칸에 그날 일정을 넣어요. [오늘]을 누르면 원래대로 돌아와요.',
    '학년 공간 첫 화면: 달력에서 날짜를 누르면 왼쪽 위에 그날 일정·할 일이 뜨고, 바로 아래 넣기 칸 제목에 "→ 12월 9일(수)"처럼 그 날짜가 보여요. 날짜 없이 적으면 그날로 들어가요. "오늘"을 누르면 오늘 안내로 돌아와요.',
    '일정·할 일 넣기에서 [일정 | 할 일]을 고르지 않아도 돼요. "~까지", 제출·수합·작성처럼 끝내야 하는 말이 있으면 할 일(체크 칸)로, 아니면 일정으로 들어가요. 미리보기의 "일정으로/할 일로 들어가요"를 누르면 바꿔요. 나의 공간 입력칸도 같은 말이 있으면 #할일 없이 할 일로 들어가요.',
    '학년 공간 첫 화면을 바꿨어요: 오른쪽은 화면을 꽉 채운 큰 달력, 왼쪽 한 줄에 오늘 안내·일정 넣기·공지·학년 참고사항. 수업자료는 첫 화면에서 빼고 "수업자료" 탭에서 봐요.',
    '학년 공간 "일정 · 할 일 넣기"의 색 고르기를 자동·제출·행사·회의·업무·출장·기타만 남겨 줄였어요. 수업·평가, 학부모, 휴업·방학은 "자동"이 내용을 보고 정하고, 일정 고치기 창에서는 그대로 고를 수 있어요.',
    '알림장 "크게 보기"가 새 창으로 연 교실 도구나 전체 화면에서 안 보이던 것을 고쳤어요.',
    '아침 안내: 급식 칸은 내용만큼 보이고(안쪽 스크롤 없이), 시간표 칸이 남는 높이를 채워요.',
    '나의 공간 첫 화면: 칸 사이 회색 빈 곳을 줄였어요. 학생이 많아도 맨 위 요약 줄 아래가 벌어지지 않아요. 우리 학년은 왼쪽 메모 아래로, 오늘 학급 기록 요약은 왼쪽 이 날 기록과 겹쳐서 맨 위에서 뺐어요.',
    '나의 공간 첫 화면을 새로 배치했어요: 맨 위에 요약(오늘·내 할 일·오늘 학급 기록) 한 줄, 왼쪽은 적기 칸과 이 날 기록·메모·우리 학년, 가운데는 날짜·수업 계획·업무 메모, 오른쪽은 학생 명단이 맨 위부터 쭉.',
    '교실 도구를 누르면 사용 안내처럼 새 창(새 탭)으로 열려요. 교무수첩 화면은 그대로 두고 교실 화면에는 도구만 띄워 둘 수 있어요. 새 창의 "닫기"는 그 창을 닫아요.'
  ]],
  ['2.24', '12월 2일', [
    '타이머: 큰 숫자를 눌러 바로 시간을 고쳐요 (7 → 7분, 2:30 → 2분 30초). 아래 분 맞추기 칸은 없앴어요. 도는 중에 고치면 새 시간으로 이어서 돌아요.',
    '타이머: 시작한 뒤에도 맨 위 "무엇을 하는 시간인가요?"를 눌러 적거나 고칠 수 있어요 (비어 있으면 마우스를 올릴 때만 흐리게 보여요).',
    '아침 안내: 오늘 할 일 칸이 처음부터 급식 칸 아래 끝까지 늘어나 있어요. 할 일이 많아지면 그 칸 안에서만 스크롤되고 화면 전체 스크롤은 생기지 않아요.'
  ]],
  ['2.23', '12월 1일', [
    '체크리스트: 학생명부나 엑셀에서 한 열(여러 줄)을 복사해 칸 하나를 누르고 Ctrl+V 하면 그 학생부터 아래로 쭉 들어가요. 여러 열이면 오른쪽 칸으로도 들어가요. 체크 칸은 O·✓·제출은 체크, 다른 말은 미제출 사유가 돼요.',
    '수업자료: "여러 개 한꺼번에 고치기"로 자료를 여러 개 골라 과목·단원을 한 번에 바꾸거나 지워요. "단원 없는 것만"으로 아직 단원이 없는 자료만 볼 수 있어요. 목록에 자료마다 단원이 보여요.',
    '수업자료: "+ 자료 추가"를 목록 위쪽(과목 단추 바로 아래)으로 옮겼어요.',
    '화면 아래에 "ResizeObserver loop…" 오류 안내가 뜨던 것을 고쳤어요 (화면 높이 맞추는 부분).',
    '수업자료: 제목 줄과 주소 줄이 섞인 글(예: 영상 목록)을 통째로 붙여 넣으면 주소마다 하나씩 나눠서 한꺼번에 넣어요. 주소 위에 적힌 줄이 자료 이름이 돼요.'
  ]],
  ['2.22', '11월 30일', [
    '학년 공간 첫 화면: "일정 · 할 일 넣기" 칸 높이를 줄이고, 위쪽 칸 높이가 바뀌어도 화면에 딱 맞춰서 전체 스크롤이 생기지 않아요.',
    '학년 공간 "일정 · 할 일 넣기"의 "공문·메시지에서 뽑기"를 색 고르기 "기타" 바로 옆으로 옮겼어요.'
  ]],
  ['2.21', '11월 27일', [
    '뽑기: 결과를 이름으로 보일지 번호로 보일지 골라요 ("이름으로 / 번호로").',
    '뽑기: 아래 "이미 뽑힌 학생"이 크게 보여요. 가장 최근에 뽑힌 학생이 맨 앞이에요.',
    '학생명부: 표에서 학생 이름을 누르면 표 오른쪽에 그 학생 카드가 떠요(다시 누르거나 "카드 닫기"로 닫아요). 이름·번호는 카드 맨 위 명부 칸에서 고쳐요.',
    '출석부 위에 이번 달 한 줄 통계가 떠요 (질병결석 2명 · 3일처럼). 칸에 마우스를 올리면 누구인지 보여요.',
    '출석부 대장 정리: 결석신고서 관리대장은 "완결"을 빼고 "나이스" 칸을 "제출 완료"로 바꿨어요. 교외체험학습 대장은 장소·활동내용·완결·나이스를 빼고 짧은 "내용"과 "보고서 제출" 체크만 남겼어요. 내용 칸에는 "체험학습"이라는 말을 다시 적지 않아요.',
    '학생 이름·번호처럼 짧은 칸은 가운데 정렬로 맞췄어요 (학생명부, 학급일지 학생 표, 출석부, 체크리스트, 평가 결과, 반별 명렬). 주소처럼 긴 칸은 왼쪽 그대로예요.',
    '학급일지 수업 계획 표: 과목 칸을 좁히고 주제 칸을 넓혔어요. 위쪽 칸 이름은 가운데로 맞췄어요.'
  ]],
  ['2.20', '11월 26일', [
    '체크리스트(예전 명렬표): 위에서 항목을 추가하는 대신 빈 칸 10개가 깔려 있어요. 칸 제목을 눌러 이름·종류(단계·제출 체크·점수·짧은 글)를 정하고, 같은 자리에서 고치거나 순서를 바꾸거나 지워요.',
    '나의 공간 "학생명부" 탭을 평가와 할 일 사이로 옮겼어요.',
    '"명렬표" 탭 이름을 "체크리스트"로 바꿨어요 (학급 명부와 헷갈리지 않게).',
    '"명부"와 "학생별"을 "학생명부" 탭 하나로 합쳤어요. 처음엔 명부 전체 표가 보이고, 줄 끝 "카드 ›"를 누르면 그 학생 카드로 가요. 카드 맨 위에서 명부 칸(생년월일·보호자·주소 등)을 바로 고치고, 보호자 연락처는 눌러야 보여요. "← 명부 전체 표"로 돌아와요.',
    '체크리스트 단계 평가 기본값을 매우 잘함·잘함·보통·노력 요함으로 바꿨어요.',
    '평가 탭: 평가 줄 끝 "결과 넣기"를 누르면 우리 반 명단이 펼쳐져서 매우 잘함·잘함·보통·노력 요함을 눌러 넣어요. 옆에 성취기준·성취수준이 같이 보이고, 고른 학생(안 고르면 모두)에게 한꺼번에 넣을 수도 있어요. 시기가 지났는데 다 못 넣은 평가는 빨갛게 보여요.',
    '체크리스트에 있던 단계·점수 칸은 결과와 함께 평가 탭으로 옮겨져요. 체크리스트에는 제출 체크·짧은 글만 남아요.',
    '학급일지 학생 표의 체크 칸을 쓰면 체크리스트에 그 날짜 칸이 저절로 생겨요(체크했거나 칸 이름을 적은 날만). 체크리스트에서 고쳐도 학급일지에 같이 보여요.',
    '학급일지에 "행발 김하늘 친구를 잘 도와줌"처럼 적으면 학생은 김하늘로 읽고, 내용에는 "친구를 잘 도와줌"만 남겨요. 예전 행발 기록도 한 번 정리해요.',
    '전담: 시간표·시수의 기본 시간표 아래에서 요일마다 점심을 몇 교시 뒤로 할지 정해요(여러 학년을 맡아 요일마다 다를 때). 수업일지 한 주 보기와 하루 보기에 그대로 반영돼요.',
    '전담 주별 시간표가 안쪽 스크롤 없이 끝까지 쭉 보여요.',
    '수업일지·수업 계획 한 주 보기에서 빈 시간은 연한 회색, 점심은 연한 초록으로 구분돼요.',
    '체크리스트: 왼쪽 네모로 학생을 고르고(맨 위 네모는 모두) 칸 제목 아래 "한꺼번에"로 ✓나 단계, 점수를 한 번에 넣어요. 안 고르면 모두에게 들어가요.'
  ]],
  ['2.19', '11월 25일', [
    '수업자료·운영자료에 붙이는 파일을 이제 구글 드라이브 폴더에 저장해요. 기록 시트가 가벼워져서 열고 저장하는 게 느려지지 않아요. 파일을 누르면 드라이브에서 열려요. (예전에 올린 파일은 그대로 열려요.)'
  ]],
  ['2.18', '11월 24일', [
    '아침 안내에서 결석한 학생 이름이 날짜 왼쪽이 아니라 오른쪽 끝에 떠요.',
    '수업자료 단원 보기를 바꿨어요. 왼쪽에 단원 제목이 차례로 있고, 단원을 누르면 오른쪽에 그 단원 자료가 떠요. 자료 넣기도 오른쪽 아래에서 바로 해요.',
    '아침 안내 날짜 오른쪽에 지금 시각이 떠요.',
    '아침 안내를 먼저 열어 두었을 때 결석 이름이 안 뜨던 것을 고쳤어요. 출석부 기록이 늦게 들어와도 바로 나타나요.',
    '타이머 끝 소리를 조금 작게(70%) 줄였어요.',
    '학년 공간 첫 화면을 큰 화면(컴퓨터)에서 스크롤 없이 한눈에 보이게 맞췄어요. 달력은 화면 높이에 맞춰 늘어나고, 공지·수업자료처럼 긴 칸은 그 칸 안에서만 스크롤돼요.'
  ]],
  ['2.17', '11월 23일', [
    '전담 수업일지 "한 주 간단히" 표 맨 위에 그날 끝낼 할 일(나의 할 일·학년 할 일)이 떠요. 눌러서 끝낸 것으로 표시해요. 오늘 칸에는 지난 할 일도 빨갛게 나와요.',
    '전담 시간표·시수: 화면이 넓으면 기본 시간표 바로 옆에 반별 시수가 나란히 떠요.',
    '전담 수업일지: 한 주 보기에서 메모를 요일마다 따로 적어요 (간단히는 표 맨 아래 줄, 자세히는 날마다 맨 아래).',
    '전담 반별 명렬: 왼쪽 네모로 학생을 고르고 칸 제목 아래 "한꺼번에"로 O·X·△나 정한 말을 한 번에 넣어요 (안 고르면 모두). 새 칸을 "말로 고르기"로 만들면 잘함·보통·노력처럼 말로 눌러 넣어요.',
    '전담: "오늘 수업"과 "수업일지"를 "수업일지" 한 탭으로 합쳤어요. 위에서 한 주 간단히(요일×교시 표에 차시 한 줄) · 한 주 자세히(활동·준비물·특이사항, 똑같이 버튼) · 하루(카드)를 골라요. 아래에는 고른 날 메모를 적어요.',
    '나의 공간 "수업 계획"이 한 주 보기로 열려요. 요일 × 교시 칸에 과목이 들어가 있고, 단원·주제만 짧게 적으면 돼요. 요일 이름을 누르면 그날을 자세히 써요.',
    '명부 "칸 정리"에서 칸 제목을 바꾸고 순서도 바꿀 수 있어요 (내 화면에만). 바깥을 누르면 닫혀요. 탭 정리·과목 정리·칸 정리 모두 ⤒ 맨 위로, ⤓ 맨 아래로 버튼이 생겼어요.',
    '입력 창들을 요즘 앱처럼 바꿨어요. 오른쪽 위 ×로 닫고, 아래는 "취소 · 저장" (저장하면 바로 닫혀요). 글칸에서 Ctrl+Enter를 눌러도 저장돼요.',
    '아침 안내 "오늘 할 일"에서 안 끝난 오늘만 할 일 옆 "내일도"를 누르면 다음 등교일에도 들어가요. "안 끝난 일 내일도"로 한 번에 넘길 수도 있어요.',
    '아침 안내 날짜 왼쪽에 그날 결석한 학생 이름이 "결석 ○○○"으로 떠요. 출석부나 학급일지에 결석으로 적으면 저절로 나와요. 사유는 안 보여요.',
    '나의 공간에도 탭 줄 끝 "+ 새 탭"으로 나만 보는 표 탭을 만들 수 있어요. 학년 탭처럼 빈 표·체크리스트·학습준비물 같은 틀로 시작해요.',
    '예산: 학교에서는 품의와 동시에 집행되니까 요구금액·집행액을 나누지 않고 "사용액" 하나로 보여요. 내역 종류도 사용·증액·감액만 남겼어요.',
    '예산: "에듀파인 품의 화면 캡처로 넣기"에 품의 화면을 캡처해 붙이면 글자를 읽어 예산 줄·품의 내용·산출내역·금액을 채워 보여 줘요. 확인하고 "넣기"를 누르면 들어가요.',
    '예산 "내역"을 열면 쓴 돈 적는 칸에 날짜·종류·어디에 썼나요·산출내역·금액 이름이 붙고, 종류마다 무슨 뜻인지 설명이 나와요. 산출내역은 큰 칸 대신 내역 표의 "내용"과 "금액" 사이 칸에 적어요.',
    '학급일지에 "2번 출결 질병결석 병원진료"처럼 적으면 질병결석은 종류로 들어가고 사유에는 "병원진료"만 남아요. 예전에 적은 기록도 같은 방식으로 정리했어요.',
    '뽑기·순서 정하기에서 "오늘 빼는 학생"을 눌러 고르면 그 학생은 빼고 뽑아요. 오늘 결석으로 적힌 학생은 저절로 빠지고, 내일이 되면 다시 모두 들어가요.',
    '타이머 이름 칸을 비운 채 시작하면 이름 칸이 사라지고 숫자만 보여요. "처음으로"를 누르면 다시 나와요.',
    '할 일로 잘못 들어간 일정은 할 일을 눌러 "일정으로 옮기기", 일정으로 잘못 들어간 할 일은 일정의 "고치기"에서 "할 일로 옮기기"를 누르면 옮겨져요.',
    '출석부: "결석계"를 "결석신고서"로 바꿨어요. 감염병 같은 출석인정결석은 결석신고서 대장에 모이고, 교외체험학습만 체험학습 대장에 모여요. 잘못 들어간 줄은 대장의 "체험학습으로"·"결석신고서로" 버튼으로 옮겨요.',
    '출석부에서 결석·지각 칸에 마우스를 올리면 몇 번 누구인지, 날짜, 종류, 사유가 바로 떠요.',
    '나의 공간 "출결" 탭 이름을 "출석부"로 바꿨어요. 출석부 표는 이름 칸을 좁히고 짝수 번호 줄에 옅은 색을 넣고, 오른쪽 합계 칸은 굵은 선과 다른 색으로 나눴어요.',
    '출결 합계에서 "질결·인결" 같은 줄임말 대신 질병결석·미인정결석·기타결석·출석인정결석처럼 원래 낱말로 보여요.',
    '예산: 학년 예산에서 구분을 우리 반(예: 초록지구반)으로 정한 줄이 나의 공간 예산에도 같이 보여요. 어느 쪽에서 고쳐도 같이 바뀌어요.',
    '예산: 구분에서 "모든 반"을 고르면 그 줄이 반마다 같은 금액으로 한 줄씩 한 번에 들어가요.',
    '명부(학년·우리 반): "칸 숨기기"로 보호자 연락처 같은 칸을 내 화면에서만 숨겨요. 칸 폭은 들어 있는 글자 수에 맞춰 저절로 줄고 늘어요.',
    '교실 도구 타이머: 시간 위에 무엇을 하는 시간인지 적을 수 있어요. 시간이 끝나면 숫자가 빨개지며 흔들리고 "○○ 시간 끝!"과 함께 소리가 나요. 끝 소리는 딩동댕·삐삐삐·종소리·소리 없음 중에 골라요.',
    '처음 켤 때 학년 이름을 불러오기 전 잠깐 "3학년"으로 보이던 것을 고쳤어요. 이제 "교무수첩"으로 보이다가 우리 학년 이름으로 바뀌고, 두 번째부터는 바로 우리 학년으로 떠요.',
    '특별수업 같은 탭에서 새로고침하거나 다시 열 때 "화면을 불러오다 문제가 생겼어요"가 뜨던 것을 고쳤어요.'
  ]],
  ['2.16', '11월 20일', [
    '수업자료에서 자료를 누르면 작은 창이 떠요. "바로 열기"와 "주소 복사" 중에 골라요.',
    '수업자료에 링크 말고도 줄글, 사진, 파일(3MB까지)을 넣을 수 있어요. 주소 칸에 그냥 글을 적으면 글로 들어가고, 옆 "사진"·"파일" 버튼으로 올려요.',
    '달력 탭에서 토·일 칸을 좁히고, 오른쪽에 일정 넣기 칸과 고른 날 일정이 나란히 떠요.',
    '"1월 7일~3월 1일 겨울방학"처럼 기간을 적으면 그 사이 날짜에 색 띠가 쭉 이어져요. 고치기 창의 "끝나는 날"로도 바꿀 수 있어요.',
    '학년 달력에 넣은 일정을 고칠 수 있어요. 날짜를 누르고 아래 일정 이름이나 "고치기"를 누르면 내용·날짜·시각·대상·색을 바꿔요. 날짜를 바꾸면 그날로 옮겨져요.'
  ]],
  ['2.15', '11월 19일', [
    '큰 모니터에서 학년 첫 화면 맨 위 칸이 얇아졌어요. "끝낼 일"이 오늘 학년 일정 아래 한 줄로 붙고, 가까운 3개만 보여요. 나머지는 "+n개 더"를 누르면 할 일 탭에서 봐요.',
    '큰 모니터 학년 첫 화면: 오늘 일정은 맨 위에 보여서 가운데 "그날 일정" 칸은 숨겼어요. 달력에서 다른 날을 누르면 다시 나와요. "학년 참고사항"은 입력 칸 아래로 옮겼어요.',
    '수업자료: 과목을 고르면 단원별 칸이 생겨요. 학기마다 목차를 한 번 넣어 두면 동학년 모두에게 단원 칸이 보이고, 칸마다 자료를 넣을 수 있어요.',
    '새로고침해도 학년 공간 첫 화면이 아니라 보던 탭으로 돌아와요.',
    '예산: 줄마다 메모 칸과 산출내역 칸이 생기고, 비어 있는 에듀파인 칸(세부사업·원가통계비목)은 숨겨요. 학급 줄은 "반마다"를 누르면 반별 줄로 나눠져요.',
    '나의 공간 학생별: 왼쪽에 학생 이름이 두 줄(앞 번호 절반은 왼쪽, 뒤 절반은 오른쪽)로 있고, 누르면 오른쪽에 그 학생 카드와 누가기록이 한눈에 보이는 폭으로 나와요.',
    '알림장 제목 날짜를 내일이 아니라 쓰는 날(오늘)로 바꿨어요. 1번 시간표와 준비물은 그대로 다음 등교일 것이에요.',
    '할 일을 매주·매월 반복할 수 있어요. "매주 금요일 주간학습 안내 올리기", "매월 말일 출석부 마감"처럼 적거나, 학년 할 일 "고치기"에서 반복을 고르면 돼요. 끝내면 다음 차례가 저절로 생겨요.',
    '나의 공간에 "평가" 탭이 생겼어요. 평가 계획 한글 파일(.hwpx)을 올리면 과목·시기·단원·평가 요소가 원래 문서 순서대로 간단한 표로 정리되고, 줄을 누르면 성취기준과 성취수준이 펼쳐져요. 끝낸 평가는 체크하면 목록에서 빠지고, 이번 달 평가만 골라 보거나 직접 넣고 고칠 수도 있어요. 사진으로 올리기도 그대로 돼요.',
    '아침 안내 오늘 할 일에 긴 글(200자까지)을 쓰면 두세 줄로 넘어가요.',
    '위쪽에 "사용 안내" 버튼이 생겼어요. 누르면 화면 사진으로 된 안내서가 새 창으로 열려요. 동학년 선생님께 처음 쓰는 법을 알려 줄 때 써 보세요.',
    '수업자료 단원: 학년 진도표(한글 .hwp·.hwpx)를 "진도표 올리기"로 올리면 과목마다 "단원명" 칸을 읽어 단원 목차가 한 번에 들어가요. 3학년 출판사 목차(영어 천재 함순애, 미술 동아출판 포함)는 목록에서 고르기만 하면 돼요.',
    '아침 안내와 알림장을 미리 써 둘 수 있어요. 날짜 옆 ›를 누르면 다음 등교일로 넘어가고, 거기서 쓴 할 일·과목 메모·알림장이 그날 그대로 떠요. "오늘"을 누르면 돌아와요.',
    '위쪽 탭 줄 끝 "탭 정리"에서 안 쓰는 탭을 숨기고 ↑↓로 순서를 바꿀 수 있어요. 수업자료 과목 줄 끝 "과목 정리"로 안 쓰는 과목을 숨기거나 순서를 바꿔요. 둘 다 내 화면에만 적용돼요.'
  ]],
  ['2.12', '11월 18일 오후', [
    '큰 모니터에서 나의 공간 다른 탭을 눌러도 내용이 안 보이던 것, 학년 공간 다른 탭에서 입력 칸이 오른쪽에 붙던 것을 고쳤어요. 세 줄 배치는 학년 "오늘"과 나의 공간 "학급일지"에서만 써요.'
  ]],
  ['2.11', '11월 18일 오후', [
    '큰 모니터에서 화면을 양옆 끝까지 넓게 써요. 학년 공간은 달력 · 그날 일정과 넣기 · 공지와 자료가 세 줄로, 나의 공간은 오늘과 우리 학년 · 메모와 학급일지 · 학생 표가 세 줄로 나란히 보여요.',
    '전담 기본 시간표에 한글·엑셀 표를 붙여 넣으면 칸마다 나눠 들어가요. "기본 시간표로 다시 채우기" 버튼이 생겼어요.'
  ]],
  ['2.10', '11월 18일', [
    '교과 전담 선생님용 나의 공간이 생겼어요. 설정 맨 위 "나의 공간 쓰는 방식"에서 "교과 전담"을 고르면 오늘 수업 · 수업일지 · 진도표 · 반별 명렬 · 시간표·시수 탭으로 바뀌어요.',
    '전담 시간표·시수: 기본 시간표를 넣으면 학기 주별 시간표에 쭉 깔리고, 바뀐 주만 고쳐요. 휴일은 빼고 반별 시수를 세어 목표 시수와 비교해요. 한글·엑셀 표를 복사해 붙여 넣으면 칸마다 나눠 들어가요.',
    '전담 수업일지는 한 주 보기로 열리고, "똑같이"를 누르면 같은 학년 다른 반 빈칸에 같은 내용이 들어가요.',
    '나의 공간 첫 페이지 학생 표의 출결 칸에서 질병결석·출석인정결석 등을 바로 골라요.',
    '알림장: 줄 사이에서 Enter를 치면 아래 번호(안전 문구 포함)가 하나씩 밀려요. 그날 고른 안전 문구는 다시 열어도 그대로예요. 시간표의 "융"은 "학"으로 써요.',
    '아침 안내: 과목 옆에 짧은 메모를 쓸 수 있어요. 급식은 시간표 아래로 옮기고 오늘 할 일 칸을 넓혔어요.',
    '수업 계획에서 날짜를 넘기면 시간표도 같이 바뀌어요.'
  ]],
  ['2.09', '11월 17일', [
    '교실 도구에 "알림장"이 생겼어요. 내일 시간표·준비물·학사 일정과 안전 문구를 넣어 알림장을 만들고, 복사해서 학교종이에 붙여 넣어요. 크게 보기도 돼요.',
    '학년 공간에 "특별수업" 탭이 생겼어요. 강사 수업·검사처럼 반마다 시간을 정하는 일정을 모으고, 전담 시간·다른 수업과 겹치면 알려 줘요. 주간·월간으로 보고 달력에도 나와요.',
    '아침 안내: 점심 줄은 연한 회색, 화면을 넓게, 오늘 할 일은 한 줄에 하나씩, 고치기·사진 붙이기가 돼요.',
    '명부에서 끌어서 고를 때 화면이 따라 내려가요. 위쪽 교무수첩 아이콘이 바뀌었어요.'
  ]],
  ['2.08', '11월 17일', [
    '위쪽 탭 이름을 바꿀 수 있어요. 탭을 오른쪽 클릭하거나 두 번 누르면 돼요 (학년 탭은 학년 모두에게, 나의 공간 탭은 나에게만).',
    '이제 화면은 GitHub에서 자동으로 최신판을 받아 와요. 화면을 고칠 때마다 붙여 넣고 배포하지 않아도 돼요.',
    '화면이 제대로 안 뜨면 아래에 원인 메시지가 나와요. 캡처해서 보내 주세요.'
  ]],
  ['2.07', '11월 16일 오후', [
    '운영자료·나의 자료·공지·댓글·할 일 메모·학급일지 기록·자주 쓰는 문구에 적은 주소를 누르면 바로 열려요. 메모는 아래에 링크가 따로 생겨요.',
    '나의 공간 "자료" 탭을 맨 뒤로 옮겼어요.'
  ]],
  ['2.06', '11월 16일 오후', [
    '운영자료: 긴 글·주소가 옆 칸과 겹치지 않고 카드 안에서 스크롤돼요. 사진이 있는 자료는 한 줄 전체에 원본 크기로 보여요. 내용 칸에서 Ctrl+V로 사진을 붙여 넣어요.',
    '나의 공간에 "자료" 탭이 생겼어요. 운영자료와 같은 모양이고 나만 봐요.'
  ]],
  ['2.05', '11월 16일 오후', [
    '주소 하나로 다른 학년·다른 학교도 각자 학년 공간을 만들어 써요. 처음 열면 "새로 만들기" 또는 "초대 링크로 들어가기"를 골라요. 설정에서 동학년 선생님을 초대하고 초대 링크를 복사해요.',
    '반 이름: 학년 설정에 "사랑반, 나눔반…"을 넣으면 앱 곳곳에 반 이름으로 보여요. 나의 공간에서 맡은 반을 안 골랐으면 제목 아래에서 고르거나 직접 써요. 제목의 반 이름을 누르면 바꿔요.',
    '메모 "다 했어요"는 지우지 않고 "해결한 메모"에 모아 둬요. 다시 붙이거나 완전히 지울 수 있어요.',
    '교실 도구 아침 안내 시간표: 과목 이름만 크게, 준비물은 옆에 따로 보여요.',
    '학년 첫 화면 "오늘" 칸을 작게 줄이고 급식은 뺐어요. 새로 만든 탭에 "+ 사진 칸" 버튼이 생겼어요.'
  ]],
  ['2.04', '11월 16일 저녁', [
    '설정 → "새 학년도 시작하기": 지금 기록을 학년도 보관함에 통째로 넣은 뒤, 체크한 것(일정·할 일·공지·명부·학급일지 등)만 비워요. 새 학년도 첫날 이후 일정은 남아요.',
    '설정에서 지난 학년도 보관함을 "열어 보기"하면 그해 달력·공지·학급일지를 예전 모습 그대로 볼 수 있어요 (볼 수만 있고, 위 막대에서 돌아와요).',
    '보관할 때 구글 드라이브에 시트 백업본도 한 부씩 만들어 둬요.'
  ]],
  ['2.03', '11월 16일 저녁', [
    '협의·공지: 종류(동학년협의, 부장회의 전달, 교직원회의, 전학공, 위원회, 연수)로 나눠 보고, 글에 댓글과 투표(여러 개 고르기·마감)를 붙일 수 있어요.',
    '학년 첫 화면 공지는 최근 4개만 깔끔하게(고정 글 먼저, 내용은 두 줄). 나머지와 투표·댓글은 "지난 공지 더 보기"나 협의·공지 탭에서 봐요.',
    '학년 할 일도 일정처럼 색 분류가 저절로 붙어요("…보고서 제출" → 제출). 할 일 목록에서 분류를 바꿀 수 있어요.',
    '자료 탭은 "수업자료"로 이름을 바꾸고 "운영자료" 탭이 새로 생겼어요. 분류별 글·체크리스트·링크·사진·파일(3MB까지)을 올리고, "자주 쓰는 문구"를 복사해 바로 쓸 수 있어요.',
    '할 일 "보류", 내 할 일 분류(#학급 #학년 #학교 #업무 #연수 #개인), 상담 방법(대면·전화·문자), 체험학습 신청 기한 표시가 생겼어요.',
    '나의 공간: 제목 옆 설명 대신 내가 쓰는 한마디 칸, 메모와 입력칸을 나란히 놓고 학생 칸을 위로 올렸어요.'
  ]],
  ['2.02', '11월 16일 오후', [
    '학년 첫 화면: 제목 옆에 이번 학기 남은 등교일과 방학식 D-day가 보여요. "학년 참고사항" 칸이 생겨서 글·표(스프레드시트 색 그대로)·사진을 늘 펼쳐 둘 수 있어요.',
    '학년 달력: 날짜를 누르면 나오는 그날 칸이 입력 칸보다 위에 와요. 학년 공간에서 일일계획·알림장과 첫 화면의 "학년 탭" 칸은 뺐어요.',
    '나의 공간에 "수업 계획" 탭이 생겼어요. 교시별 단원·주제, 수업 활동, 준비물·메모, 되돌아보기를 한 표에서 넓게 써요.',
    '명부: 우리 반 명부와 학년 명부가 같은지 보여 주고, 버튼 하나로 맞추거나 "저절로 맞추기"를 켤 수 있어요. 표를 스프레드시트처럼 끌어서 고르고 복사·붙여넣기·지우기 해요.',
    '교실 도구: 뽑기는 한 번에 여러 명·여자만·남자만, 순서 정하기도 여자만·남자만. 모둠 뽑기에 쓰는 주사위(나온 숫자 빼기 선택)가 생겼어요. 아침 안내의 오늘 할 일 글씨가 커졌어요.'
  ]],
  ['2.01', '11월 16일', [
    '학년 첫 페이지 맨 위가 "끝낼 일"로 바뀌었어요. 학년 할 일과 "제출" 일정이 밀린 일 · 이번 주 · 다음 주로 모이고, 체크하면 끝, "미루기"로 다음 주로 넘겨요.',
    '학년 달력 일정에 사안별 색이 생겼어요 (제출·행사·회의·업무·수업·학부모·출장·휴업). "월 / 주" 보기도 고를 수 있고, 제목이 시간보다 먼저 보여요.',
    '나의 공간 학급일지 위에 "우리 학년" 칸이 생겼어요. 다가오는 학년 일정과 끝낼 일을 여기서도 보고 체크해요.',
    '학급일지에 학생 이름만 적어도 학생 카드로 모여요. "행발 김지한 …"처럼 적으면 학생 카드의 행발 누가기록에 쌓여요.',
    '교실 도구에 "아침 안내"가 생겼어요. 오늘 시간표·급식·매일 할 일을 교실 화면에 띄우고 체크해요.',
    '통합 검색(위쪽 "검색" 또는 Ctrl+K), 평가 계획 붙여넣기, 주간 수업일지, 칠판 모드, 예산·명부 탭, 자료 링크 과목별 페이지가 들어왔어요.',
    '구글 버전: 내 구글 캘린더로 고른 일정만 보내기, 나이스 급식·학사일정, 계정 바꾸기 버튼.'
  ]]
];
function newsHtml(list){ return `<ul class="news-l">${list.map(t => `<li>${esc(t)}</li>`).join('')}</ul>`; }
function openNews(){
  const [v, d, list] = CHANGELOG[0];
  $('#news-h').textContent = `버전 ${v} · ${d}에 바뀐 것`;
  $('#news-body').innerHTML = newsHtml(list);
  const old = CHANGELOG.slice(1);
  $('#news-old').innerHTML = old.map(([ov, od, ol]) => `<h4>버전 ${ov} · ${od}</h4>${newsHtml(ol)}`).join('');
  $('.news-old').hidden = !old.length;
  openDlg('#dlg-news');
}
function seenNews(){
  try { localStorage.setItem('seenVersion', APP_VERSION); } catch (e){}
  if (S.db && S.uid && S.profile.seenVersion !== APP_VERSION){ S.profile.seenVersion = APP_VERSION; saveProfile(); }
}
$('#news-ok').onclick = () => { seenNews(); closeDlgs(); };
$('#ver-btn').textContent = 'v' + APP_VERSION;
$('#ver-btn').onclick = openNews;
let newsChecked = false;
function maybeShowNews(){
  if (S.arc) return;
  if (newsChecked || window.__NO_NEWS) return;
  let ls = null; try { ls = localStorage.getItem('seenVersion'); } catch (e){}
  if (ls === APP_VERSION){ newsChecked = true; return; }
  if (S.uid && !S.profileLoaded) return;
  newsChecked = true;
  if (S.profile.seenVersion === APP_VERSION){ try { localStorage.setItem('seenVersion', APP_VERSION); } catch (e){} return; }
  if (!$$('.overlay').some(o => !o.hidden)) openNews();
}


/* ---------- 수업 계획 (크게 쓰는 페이지) ---------- */
/* 날짜를 넘기기 전에 쓰던 칸을 마무리해요 (사파리는 버튼을 눌러도 칸에서 커서가 안 빠져요) */
function blurIn(sel){ const a = document.activeElement; if (a && a.closest && a.closest(sel) && a.blur) a.blur(); }
const PP_F = [['t', '단원 · 주제', '3단원 분수 (2/8차시)', 1], ['a', '수업 활동', '도입 - 전개 - 정리', 1], ['p', '준비물 · 메모', '활동지 25장', 1], ['r', '되돌아보기', '잘된 점, 다음에 챙길 것', 1]];
/* 한 주 보기: 요일 × 교시에 과목과 "단원·주제" 한 줄만 (자세한 건 하루 보기) */
/* 전담 수업일지 보기: 한 주 간단히(표) · 한 주 자세히(줄 목록) · 하루(카드) — 한 탭에서 골라요 */
var JV = {v:(() => { try { const x = localStorage.getItem('gyomu.jv'); return ['week', 'detail', 'day'].includes(x) ? x : 'week'; } catch (e){ return 'week'; } })(),
  set(v){ this.v = v; try { localStorage.setItem('gyomu.jv', v); } catch (e){} } };
document.addEventListener('click', e => {
  const b = e.target.closest && e.target.closest('.jv-seg [data-jv]'); if (!b) return;
  blurIn('#p-jday'); blurIn('#p-jles'); JV.set(b.dataset.jv); renderMe();
});
const PPW = {cache:{}, view:(() => { try { return localStorage.getItem('gyomu.ppView') || 'week'; } catch (e){ return 'week'; } })()};
async function ppWeekLoad(days){
  const need = days.filter(k => k !== S.jDate && !PPW.cache[k]);
  await Promise.all(need.map(async k => { try { const sn = await S.db.doc(DAYPATH(k)).get(); PPW.cache[k] = sn.exists ? JSON.parse(JSON.stringify(sn.data())) : {}; } catch (e){ PPW.cache[k] = {}; } }));
}
const ppDayData = k => k === S.jDate ? (S.day || {}) : (PPW.cache[k] || {});
async function renderPlanWeek(){
  const mon = mondayOf(S.jDate), days = [0, 1, 2, 3, 4].map(i => ymd(addDays(fromYmd(mon), i))), fri = fromYmd(days[4]), m0 = fromYmd(mon);
  $('#pp-label').textContent = `${m0.getMonth() + 1}월 ${m0.getDate()}일 ~ ${fri.getMonth() + 1}월 ${fri.getDate()}일`;
  $('#pp-src').textContent = '과목은 시간표에서 가져와요. 칸마다 단원·주제만 짧게 적으면 돼요. 요일 이름을 누르면 그날을 자세히 써요.';
  $('#pp-ev').innerHTML = days.map(k => schoolEvents(k).map(t => `<span class="chip school">${mdShort(k)} ${esc(t)}</span>`).join('') + planOn(k).map(it => `<span class="chip">${mdShort(k)} 평가 · ${esc(it.name)}</span>`).join('')).join('');
  if (S.db && S.uid) await ppWeekLoad(days);
  if (document.activeElement && document.activeElement.closest('#pp-week')) return;
  const L = lunchAt(), tk = ymd(today());
  let h = `<div class="tablewrap"><table class="pp-wk"><thead><tr><th class="n">교시</th>${days.map(k => { const d = fromYmd(k), off = subjFor(k).off; return `<th class="${k === tk ? 'today' : ''} ${off ? 'off' : ''}"><button type="button" class="linkbtn" data-pp-day="${k}" title="이날 자세히 쓰기">${WD[d.getDay()]} ${d.getMonth() + 1}/${d.getDate()}</button>${off ? `<small>${esc(off)}</small>` : ''}</th>`; }).join('')}</tr></thead><tbody>`;
  for (let i = 0; i < 6; i++){
    if (i === L) h += `<tr class="lunch"><td colspan="6">점심</td></tr>`;
    h += `<tr><td class="n">${i + 1}</td>${days.map(k => {
      const sf = subjFor(k); if (sf.off) return '<td class="off"></td>';
      const p = (ppDayData(k).plan || [])[i] || {}, subj = p.s !== undefined && p.s !== null ? p.s : expand((sf.s || [])[i]);
      if (!subj && !p.t) return '<td class="empty"></td>';
      return `<td><div class="pw-s">${esc(subj || '')}</div><textarea id="pw-${k}-${i}" data-pw-k="${k}" data-pw-i="${i}" rows="1" placeholder="단원·주제" aria-label="${mdShort(k)} ${i + 1}교시 ${esc(subj || '')} 단원·주제">${esc(p.t || '')}</textarea></td>`;
    }).join('')}</tr>`;
  }
  h += '</tbody></table></div>';
  $('#pp-week').innerHTML = h;
  $$('#pp-week textarea').forEach(growTa);
}
$('#pp-week').addEventListener('input', e => { if (e.target.matches('textarea')) growTa(e.target); });
$('#pp-week').addEventListener('change', e => {
  const el = e.target.closest('[data-pw-k]'); if (!el || !S.uid) return;
  const k = el.dataset.pwK, i = +el.dataset.pwI, v = el.value.replace(/\s+$/, '');
  const src = k === S.jDate ? S.day : (PPW.cache[k] = PPW.cache[k] || {});
  const plan = (src.plan || []).slice(); while (plan.length < 6) plan.push({});
  plan[i] = Object.assign({}, plan[i] || {}, {t:v}); src.plan = plan;
  if (k === S.jDate) saveDay(); else { const data = Object.assign({}, src, {date:k}); queueSet(DAYPATH(k), () => data, false); }
  $('#pp-save').textContent = '저장했어요 ' + new Date().toTimeString().slice(0, 5);
});
$('#pp-week').addEventListener('click', e => { const b = e.target.closest('[data-pp-day]'); if (!b) return; ppSetView('day'); ppGo(b.dataset.ppDay); });
function ppSetView(v){ PPW.view = v; try { localStorage.setItem('gyomu.ppView', v); } catch (e){} }
$('#pp-view').addEventListener('click', e => { const b = e.target.closest('[data-v]'); if (!b) return; ppSetView(b.dataset.v); PPW.cache = {}; renderPlanPage(); });
function renderPlanPage(){
  const wk = PPW.view === 'week';
  $$('#pp-view button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === PPW.view));
  $('#pp-rows').hidden = wk; $('#pp-week').hidden = !wk; $$('#p-plan .pp-dayonly').forEach(x => { x.hidden = wk; });
  $('#pp-prev').setAttribute('aria-label', wk ? '지난주' : '전날'); $('#pp-next').setAttribute('aria-label', wk ? '다음 주' : '다음 날'); $('#pp-today').textContent = wk ? '이번 주' : '오늘';
  if (wk){ $('#pp-date').value = S.jDate; renderPlanWeek(); return; }
  const k = S.jDate, d = S.day || {};
  $('#pp-label').textContent = fmtLong(k); $('#pp-date').value = k;
  const sf = subjFor(k), tt = sf.s || [];
  $('#pp-src').textContent = sf.off ? `${sf.off} · 수업이 없는 날이에요` : '과목은 시간표에서 가져와요. 칸을 벗어나면 저장되고, 학급일지 첫 페이지의 수업 계획과 같은 기록이에요.';
  $('#pp-ev').innerHTML = schoolEvents(k).map(t => `<span class="chip school">학교 행사 · ${esc(t)}</span>`).join('') + planOn(k).map(it => `<span class="chip">평가 · ${esc(it.name)}</span>`).join('');
  if (document.activeElement && document.activeElement.closest('#pp-rows, #pp-memo')) return;
  const plan = d.plan || [], L = lunchAt();
  let h = `<div class="tablewrap"><table class="pp-t"><thead><tr><th class="n">교시</th><th class="s">과목</th>${PP_F.map(([f, n]) => `<th class="c-${f}">${n}${f === 'p' ? ' <span class="th-note" title="여기 적은 것이 교실 도구 아침 안내 시간표 옆에 그대로 떠요">☀ 아침 안내에 함께 보여요</span>' : ''}</th>`).join('')}</tr></thead><tbody>`;
  for (let i = 0; i < 6; i++){
    const p = plan[i] || {};
    const subj = p.s !== undefined && p.s !== null ? p.s : expand(tt[i]);
    if (i === L) h += `<tr class="lunch"><td colspan="${PP_F.length + 2}">점심</td></tr>`;
    h += `<tr><td class="n">${i + 1}</td><td class="s"><input id="pp-s-${i}" data-pp-i="${i}" data-pp-f="s" value="${esc(subj || '')}" placeholder="${esc(expand(tt[i]) || '과목')}" aria-label="${i + 1}교시 과목"></td>${PP_F.map(([f, n, ph]) => `<td class="c-${f}"><textarea id="pp-${f}-${i}" data-pp-i="${i}" data-pp-f="${f}" rows="1" placeholder="${i === 0 ? esc(ph) : ''}" aria-label="${i + 1}교시 ${n}">${esc(p[f] || '')}</textarea></td>`).join('')}</tr>`;
  }
  h += '</tbody></table></div>';
  $('#pp-rows').innerHTML = h;
  $$('#pp-rows textarea').forEach(growTa);
  if (document.activeElement !== $('#pp-memo')) $('#pp-memo').value = d.memo || '';
}
function growTa(t){ t.style.height = 'auto'; t.style.height = Math.min(240, t.scrollHeight + 2) + 'px'; }
$('#pp-rows').addEventListener('input', e => { if (e.target.matches('textarea')) growTa(e.target); });
$('#pp-rows').addEventListener('change', e => {
  const el = e.target.closest('[data-pp-f]'); if (!el || !S.uid) return;
  const i = +el.dataset.ppI, f = el.dataset.ppF, k = S.jDate;
  const base = (subjFor(k).s || []).map(expand);
  const plan = ((S.day && S.day.plan) || []).slice(); while (plan.length < 6) plan.push({});
  let v = el.value.replace(/\s+$/, '');
  if (f === 's') v = v.trim() === (base[i] || '') ? null : v.trim();
  plan[i] = Object.assign({}, plan[i] || {}, {[f]:v});
  S.day.plan = plan; saveDay();
  $('#pp-save').textContent = '저장했어요 ' + new Date().toTimeString().slice(0, 5);
});
$('#pp-memo').addEventListener('change', e => { if (!S.uid) return; S.day.memo = e.target.value; saveDay(); $('#pp-save').textContent = '저장했어요 ' + new Date().toTimeString().slice(0, 5); });
$('#p-plan').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#p-plan'))) renderPlanPage(); }, 0));
const ppGo = k => { blurIn('#p-plan'); PPW.cache = {}; setJDate(k); renderPlanPage(); };
$('#pp-prev').onclick = () => ppGo(ymd(addDays(fromYmd(S.jDate), PPW.view === 'week' ? -7 : -1)));
$('#pp-next').onclick = () => ppGo(ymd(addDays(fromYmd(S.jDate), PPW.view === 'week' ? 7 : 1)));
$('#pp-today').onclick = () => ppGo(ymd(today()));
$('#pp-date').addEventListener('change', e => { if (e.target.value) ppGo(e.target.value); });


/* ---------- 나의 공간: 평가 (평가 계획 사진) ---------- */
const EVP = () => `data/users/${S.uid}/evalplan`;
S.ev = {imgs:[], items:[]};
const evSave = () => { if (!S.uid) return; queueSet(EVP(), () => ({imgs:(S.ev.imgs || []).slice(), items:JSON.parse(JSON.stringify(S.ev.items || [])), updatedAt:Date.now()}), false); };
const EV = {subj:'all', when:'all', open:null, edit:null, sort:'subj', showDone:false, res:null, sel:new Set()};
try { const v = localStorage.getItem('evSort'); if (v === 'subj' || v === 'when') EV.sort = v; } catch (e){}
const EV_LV = ['매우 잘함', '잘함', '보통', '노력 요함'];
const evItems = () => (S.ev.items || []);
const evLvNames = x => x.lvNames && x.lvNames.length ? x.lvNames : (x.levels || []).length ? x.levels.map(l => l[0]) : EV_LV;
const evName = x => { const e = x.elem || x.unit || x.name0 || '평가', sj = x.subj && x.subj !== '기타' && !e.startsWith(x.subj) ? x.subj + ' ' : ''; return (sj + e).trim().slice(0, 40); };
const evResN = x => Object.values(x.res || {}).filter(v => v !== '' && v != null).length;
/* 학생 카드 '평가·제출'에 체크리스트 칸과 결과를 넣은 평가를 같이 보여 줘요 */
function sumData(){
  const items = ((S.sheet && S.sheet.items) || []).slice(), values = Object.assign({}, (S.sheet && S.sheet.values) || {});
  evItems().forEach((x, i) => { if (!evResN(x)) return; const id = 'ev' + i; items.push({id, name:(x.subj && (x.elem || '').startsWith(x.subj) ? (x.elem || '').slice(x.subj.length).trim() : (x.elem || x.unit || x.name0 || '평가')).slice(0, 40) || evName(x), type:x.rt || 'level', group:x.subj || '', levels:evLvNames(x)}); values[id] = x.res; });
  return {items, values};
}
/* 예전 체크리스트의 단계·점수 칸은 평가로 옮겨요 (적은 결과도 같이) */
function migSheetToEval(){
  if (!S.uid || !S.sheetLoaded || !S.evLoaded || S.arc) return;
  const mv = (S.sheet.items || []).filter(t => t.type === 'level' || t.type === 'score'); if (!mv.length) return;
  mv.forEach(t => {
    const m = t.date ? fromYmd(t.date).getMonth() + 1 : null;
    S.ev.items.push({subj:t.subj || t.group || '기타', when:m ? m + '월' : '', date:t.date || '', unit:t.area || '', elem:t.content || t.name, method:'', levels:[], lvText:'', lvNames:t.type === 'level' ? (t.levels || EV_LV) : undefined, rt:t.type, res:Object.assign({}, (S.sheet.values || {})[t.id] || {}), name0:t.name, done:false, doneAt:null});
    delete S.sheet.values[t.id];
  });
  S.sheet.items = S.sheet.items.filter(t => !mv.includes(t));
  saveSheet(); evSave();
  toast(`체크리스트의 평가 칸 ${mv.length}개를 평가 탭으로 옮겼어요.`);
  if (S.space === 'me' && S.meTab === 'eval') renderEval();
}
const evMonth = it => { const m = String(it.when || '').match(/(\d{1,2})\s*월/); return m ? +m[1] : null; };
const evTags = it => (String(it.method || '').match(/\[([^\]]+)\]/g) || []).map(x => x.slice(1, -1)).filter((x, i, a) => a.indexOf(x) === i);
function renderEval(){
  if (S.meTab !== 'eval') return;
  const all = evItems(), im = S.ev.imgs || [];
  $('#ev-photo-n').textContent = im.length ? `${im.length}장` : '';
  if (!all.length && im.length && !$('#ev-photos').open) $('#ev-photos').open = true;
  renderEvPhotos();
  const subs = [...new Set(all.map(x => x.subj || '기타'))];
  if (EV.subj !== 'all' && !subs.includes(EV.subj)) EV.subj = 'all';
  $('#ev-subj').innerHTML = all.length ? [['all', `전체 ${all.length}`]].concat(subs.map(x => [x, `${x} ${all.filter(y => (y.subj || '기타') === x).length}`])).map(([k, n]) => `<button type="button" class="stab" data-evs="${esc(k)}" ${EV.subj === k ? 'aria-current="page"' : ''}>${esc(n)}</button>`).join('') : '';
  { const sa = $('#ev-subact'); /* 고른 과목 이름 고치기 · 과목째 지우기 */
    if (EV.subj === 'all' || !S.uid) sa.innerHTML = '';
    else if (EV.subRen) sa.innerHTML = `<form id="ev-subren" class="row" style="gap:4px"><input type="text" value="${esc(EV.subj)}" maxlength="20" aria-label="과목 이름" style="width:8em"><button type="submit" class="btn small primary">바꾸기</button><button type="button" class="btn small" data-evsub="cancel">취소</button></form>`;
    else { const n = all.filter(y => (y.subj || '기타') === EV.subj).length; sa.innerHTML = IC_E('data-evsub="ren"', `"${EV.subj}" 과목 이름 고치기`) + IC_X(`data-evsub="del"`, false, `"${EV.subj}" 과목 지우기 (평가 ${n}개)`); }
    const f = $('#ev-subren'); if (f){ const i = f.querySelector('input'); i.focus(); i.select(); f.onsubmit = ev => { ev.preventDefault(); const v = i.value.trim().slice(0, 20); const old = EV.subj; EV.subRen = false;
      if (v && v !== old){ S.ev.items.forEach(x => { if ((x.subj || '기타') === old) x.subj = v; }); EV.subj = v; evSave(); toast(`과목 이름을 "${v}"(으)로 바꿨어요.`); }
      renderEval(); }; }
  }
  $$('#ev-when button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === EV.when));
  const cm = today().getMonth() + 1, nm = cm % 12 + 1;
  const thisN = all.filter(x => evMonth(x) === cm).length;
  const doneN = all.filter(x => x.done).length;
  $('#ev-sum').textContent = all.length ? `남은 평가 ${all.length - doneN}개 · 이번 달(${cm}월) ${all.filter(x => !x.done && evMonth(x) === cm).length}개. 끝낸 평가는 ☐를 눌러 체크해요.` : '';
  $('#ev-done-tg').hidden = !doneN; $('#ev-done-tg').textContent = EV.showDone ? '끝낸 평가 숨기기' : `끝낸 평가 ${doneN}개 보기`;
  let list = all.map((x, i) => Object.assign({_i:i}, x));
  if (EV.subj !== 'all') list = list.filter(x => (x.subj || '기타') === EV.subj);
  if (!EV.showDone) list = list.filter(x => !x.done);
  if (EV.when === 'now') list = list.filter(x => evMonth(x) === cm);
  if (EV.when === 'next') list = list.filter(x => [cm, nm].includes(evMonth(x)));
  const mo = x => { const m = evMonth(x); return m == null ? 99 : (m + 9) % 12; };
  const so = {}; subs.forEach((x, i) => so[x] = i);
  if (EV.sort === 'when') list.sort((a, b) => mo(a) - mo(b) || a._i - b._i);
  else list.sort((a, b) => a._i - b._i);
  $$('#ev-sort button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === EV.sort));
  list.forEach((x, k) => { x._first = k === 0 || (list[k - 1].subj || '기타') !== (x.subj || '기타'); });
  if (!all.length && EV.edit == null){ $('#ev-table').innerHTML = '<div class="jd-empty">평가 계획 한글 파일(.hwpx)을 가져오면 과목·시기·평가 요소가 표로 정리돼요. 위 "한글 파일(.hwpx)에서 가져오기"를 눌러 주세요.<br><small>.hwp 파일이면 한글에서 "다른 이름으로 저장 → HWPX"로 저장한 뒤 올려 주세요.</small></div>'; return; }
  let k0 = 0;
  let h = '<div class="tablewrap"><table class="ev-t"><thead><tr><th class="ck" aria-label="끝냄"></th><th class="n">시기</th><th>과목</th><th>단원</th><th>평가 요소</th><th>방법</th><th class="rs">결과</th></tr></thead><tbody>';
  if (EV.edit === -1) h += `<tr class="ev-open"><td colspan="7">${evForm({})}</td></tr>`;
  const nR = (S.profile.roster || []).length;
  list.forEach(x => {
    const m = evMonth(x), now = m === cm;
    h += `<tr class="ev-row ${x.done ? 'done' : ''} ${now ? 'now' : ''} ${EV.sort === 'subj' && x._first && k0++ ? 'grp' : ''} ${EV.open === x._i ? 'on' : ''}" data-evi="${x._i}" tabindex="0"><td class="ck"><button type="button" class="chk ${x.done ? 'on' : ''}" data-evck="${x._i}" aria-label="${x.done ? '안 끝낸 평가로 되돌리기' : '평가 끝냄'}"></button></td><td class="n">${esc(x.when || '')}</td><td class="sj">${EV.sort === 'subj' && x._first === false ? '' : esc(x.subj || '')}</td><td class="u">${esc(x.unit || '')}</td><td class="el">${esc(x.elem || '')}</td><td class="tg">${evTags(x).map(t => `<span class="chip">${esc(t)}</span>`).join('')}</td><td class="rs">${(() => { const n = evResN(x), full = nR && n >= nR, late = !full && !x.done && evMonth(x) != null && mo(x) < mo({when:cm + '월'}); return `<button type="button" class="btn small ${EV.res === x._i ? 'primary' : ''}" data-evres="${x._i}">${n ? '결과' : '결과 넣기'}</button>${nR ? `<span class="evn ${full ? 'ok' : late ? 'late' : ''}">${n}/${nR}</span>` : ''}`; })()}</td></tr>`;
    if (EV.open === x._i){
      h += `<tr class="ev-open"><td colspan="7">${EV.edit === x._i ? evForm(x) : EV.res === x._i ? evResHtml(x) : `<div class="ev-det">
        ${x.std ? `<div><b>성취기준</b><p>${esc(x.std)}</p></div>` : ''}
        ${x.method ? `<div><b>수업·평가 방법</b><p>${esc(x.method)}</p></div>` : ''}
        ${(x.levels || []).length ? `<div><b>성취수준</b><table class="ev-lv">${x.levels.map(([n, t]) => `<tr><th>${esc(n)}</th><td>${esc(t)}</td></tr>`).join('')}</table></div>` : x.lvText ? `<div><b>성취수준</b><p>${esc(x.lvText)}</p></div>` : ''}
        <div class="row"><span class="grow"></span>${IC_E(`data-evedit="${x._i}"`)}${IC_X(`data-evrm="${x._i}"`)}</div></div>`}</td></tr>`;
    }
  });
  if (!list.length && EV.edit !== -1) h += `<tr><td colspan="7" class="hint" style="text-align:center;padding:14px">${EV.when === 'now' ? '이번 달 남은 평가가 없어요.' : doneN && !EV.showDone ? '남은 평가가 없어요. 다 끝냈어요!' : '해당하는 평가가 없어요.'}</td></tr>`;
  $('#ev-table').innerHTML = h + '</tbody></table></div>';
}
function evResHtml(x){
  const roster = S.profile.roster || [], lv = evLvNames(x), res = x.res || {}, sc = x.rt === 'score';
  if (!roster.length) return '<p class="empty">학생명부에 우리 반 명단을 넣으면 여기서 결과를 넣어요.</p>';
  const allOn = roster.every(r => EV.sel.has(r.no));
  const cnt = lv.map(l => `${esc(l)} ${roster.filter(r => res[r.no] === l).length}`).join(' · ');
  const bulk = sc ? `<input type="text" inputmode="decimal" class="ev-bulk" data-evbulkt placeholder="한꺼번에 점수" aria-label="한꺼번에 점수">`
    : `<select class="ev-bulk" data-evbulk aria-label="한꺼번에 넣기"><option value="">한꺼번에 ▾</option>${lv.map(l => `<option>${esc(l)}</option>`).join('')}<option value="__clear">비우기</option></select>`;
  return `<div class="ev-res"><div class="ev-res-l">
    <div class="row"><b>${esc(evName(x))}</b><span class="hint">${evResN(x)}/${roster.length}명${sc ? '' : ' · ' + cnt}</span><span class="grow"></span>${bulk}<span class="hint">${EV.sel.size ? `고른 ${EV.sel.size}명에게` : '안 고르면 모두에게'}</span><button type="button" class="btn small" data-evresx>닫기</button></div>
    <div class="tablewrap"><table class="ev-rt"><thead><tr><th class="sel"><input type="checkbox" data-evselall ${allOn ? 'checked' : ''} aria-label="모두 고르기"></th><th>번호</th><th>이름</th><th>${sc ? '점수' : '결과'}</th></tr></thead><tbody>
    ${roster.map(r => `<tr class="${EV.sel.has(r.no) ? 'picked' : ''}"><td class="sel"><input type="checkbox" data-evsel="${r.no}" ${EV.sel.has(r.no) ? 'checked' : ''} aria-label="${esc(r.name || r.no + '번')} 고르기"></td><td class="mono">${r.no}</td><td class="nm">${esc(r.name || '')}</td><td>${sc
      ? `<input type="text" inputmode="decimal" class="ev-sc" data-evsc="${r.no}" value="${esc(res[r.no] ?? '')}" aria-label="${esc(r.name || '')} 점수">`
      : `<div class="lvbs">${lv.map((l, j) => `<button type="button" class="lvb l${j}" data-evlv="${esc(l)}" data-no="${r.no}" aria-pressed="${res[r.no] === l}">${esc(l)}</button>`).join('')}</div>`}</td></tr>`).join('')}
    </tbody></table></div></div>
    <div class="ev-res-r">${x.std ? `<div><b>성취기준</b><p>${esc(x.std)}</p></div>` : ''}
      ${(x.levels || []).length ? `<div><b>성취수준</b><table class="ev-lv">${x.levels.map(([n, t]) => `<tr><th>${esc(n)}</th><td>${esc(t)}</td></tr>`).join('')}</table></div>` : x.lvText ? `<div><b>성취수준</b><p>${esc(x.lvText)}</p></div>` : '<p class="hint">평가 계획에 성취수준을 적어 두면 여기 같이 보여요. (줄을 눌러 "고치기")</p>'}
      ${x.method ? `<div><b>수업·평가 방법</b><p>${esc(x.method)}</p></div>` : ''}</div></div>`;
}
function evSetRes(x, nos, v){ x.res = Object.assign({}, x.res); nos.forEach(no => { if (v === '' || v === '__clear' || v == null) delete x.res[no]; else x.res[no] = v; }); evSave(); renderEval(); }
function evForm(x){
  const F = (f, n, ta, ph) => `<label class="f" for="evf-${f}">${n}${ta ? `<textarea id="evf-${f}" rows="2" placeholder="${ph || ''}">${esc(x[f] || '')}</textarea>` : `<input id="evf-${f}" value="${esc(x[f] || '')}" placeholder="${ph || ''}">`}</label>`;
  const lv = x.levels && x.levels.length ? x.levels : EV_LV.map(n => [n, '']);
  return `<form class="ev-form" id="ev-form"><div class="jl-grid">${F('subj', '과목', 0, '국어')}${F('when', '평가 시기', 0, '10월')}${F('unit', '단원 (평가영역)', 0, '4. 서로 존중하며 대화해요 (듣기·말하기)')}</div>
    ${F('elem', '평가 요소', 1)}${F('std', '성취기준', 1, '[4국01-04] …')}${F('method', '수업·평가 방법', 1, '[실기][협력적 문제해결력 평가] …')}
    <div><b style="font-size:13px">성취수준</b>${lv.map(([n, t], i) => `<div class="row" style="margin-top:4px"><span style="min-width:70px;font-size:13px">${esc(n)}</span><input id="evf-lv${i}" value="${esc(t)}" style="flex:1" aria-label="${esc(n)}"></div>`).join('')}</div>
    <div class="row" style="margin-top:8px"><span class="grow"></span><button type="button" class="btn" data-evcancel>취소</button><button type="submit" class="btn primary">저장</button></div></form>`;
}
function renderEvPhotos(){
  const im = S.ev.imgs || [];
  $('#ev-list').innerHTML = im.length ? im.map((r, i) => `<figure class="ev-item"><div class="ev-bar"><b>${i + 1}</b><span class="grow"></span><button type="button" class="btn small" data-evmv="-1" data-i="${i}" ${i ? '' : 'disabled'} aria-label="${i + 1}번째 사진 위로">위로</button><button type="button" class="btn small" data-evmv="1" data-i="${i}" ${i < im.length - 1 ? '' : 'disabled'} aria-label="${i + 1}번째 사진 아래로">아래로</button>${IC_X(`data-evdel="${i}"`, false, `${i + 1}번째 사진 지우기`)}</div><div class="ev-img">${thumbsHtml([r], '')}</div></figure>`).join('')
    : '<p class="hint" style="margin:4px 0">올린 사진이 없어요.</p>';
  hydrateImgs();
}
$('#ev-subact').addEventListener('click', e => {
  const b = e.target.closest('[data-evsub]'); if (!b || !S.uid) return; const a = b.dataset.evsub;
  if (a === 'ren'){ EV.subRen = true; renderEval(); return; }
  if (a === 'cancel'){ EV.subRen = false; renderEval(); return; }
  if (a === 'del'){ const sj = EV.subj, mine = S.ev.items.filter(y => (y.subj || '기타') === sj), withRes = mine.filter(evResN).length;
    if (!twoStep(b, withRes ? `결과 있는 평가 ${withRes}개도 지워져요. 지울까요?` : `평가 ${mine.length}개 지울까요?`)) return;
    S.ev.items = S.ev.items.filter(y => (y.subj || '기타') !== sj); EV.subj = 'all'; EV.open = null; EV.edit = null; evSave(); renderEval(); toast(`"${sj}" 과목을 지웠어요.`); }
});
$('#ev-subj').addEventListener('click', e => { const b = e.target.closest('[data-evs]'); if (!b) return; EV.subRen = false; EV.subj = b.dataset.evs; EV.open = null; EV.edit = null; renderEval(); });
$('#ev-done-tg').onclick = () => { EV.showDone = !EV.showDone; renderEval(); };
$('#ev-sort').addEventListener('click', e => { const b = e.target.closest('[data-v]'); if (!b) return; EV.sort = b.dataset.v; try { localStorage.setItem('evSort', EV.sort); } catch (er){} renderEval(); });
$('#ev-when').addEventListener('click', e => { const b = e.target.closest('[data-v]'); if (!b) return; EV.when = b.dataset.v; renderEval(); });
$('#ev-new').onclick = () => { if (!S.uid) return; EV.edit = -1; EV.open = null; renderEval(); const f = $('#evf-subj'); if (f){ if (EV.subj !== 'all') f.value = EV.subj; f.focus(); } };
$('#ev-table').addEventListener('click', e => {
  const rb = e.target.closest('[data-evres]');
  if (rb){ const i = +rb.dataset.evres; if (EV.res === i){ EV.res = null; EV.open = null; } else { EV.res = i; EV.open = i; EV.edit = null; EV.sel.clear(); } renderEval(); return; }
  if (e.target.closest('[data-evresx]')){ EV.res = null; EV.open = null; renderEval(); return; }
  const lb = e.target.closest('[data-evlv]');
  if (lb){ if (!S.uid) return; const x = S.ev.items[EV.res]; if (!x) return; const no = +lb.dataset.no; evSetRes(x, [no], (x.res || {})[no] === lb.dataset.evlv ? '' : lb.dataset.evlv); return; }
  if (e.target.closest('.ev-res')) return;
  const ck = e.target.closest('[data-evck]');
  if (ck){ if (!S.uid) return; const it = S.ev.items[+ck.dataset.evck]; if (!it) return; it.done = !it.done; it.doneAt = it.done ? Date.now() : null; if (it.done && EV.open === +ck.dataset.evck) EV.open = null; evSave(); renderEval(); if (it.done) toast(`${it.subj} 평가를 끝냈어요.${EV.showDone ? '' : ' 목록에서 숨겼어요.'}`); return; }
  if (e.target.closest('[data-evcancel]')){ EV.edit = null; renderEval(); return; }
  const ed = e.target.closest('[data-evedit]'); if (ed){ EV.edit = +ed.dataset.evedit; renderEval(); return; }
  const rm = e.target.closest('[data-evrm]'); if (rm){ if (!twoStep(rm, '정말 지울까요?')) return; S.ev.items.splice(+rm.dataset.evrm, 1); EV.open = null; evSave(); renderEval(); return; }
  if (e.target.closest('.ev-form')) return;
  const r = e.target.closest('[data-evi]'); if (!r) return;
  const i = +r.dataset.evi; EV.open = EV.open === i ? null : i; EV.edit = null; renderEval();
});
$('#ev-table').addEventListener('change', e => {
  const x = S.ev.items[EV.res]; if (!x || !S.uid) return;
  const roster = S.profile.roster || [];
  if (e.target.matches('[data-evselall]')){ if (e.target.checked) roster.forEach(r => EV.sel.add(r.no)); else EV.sel.clear(); renderEval(); return; }
  if (e.target.matches('[data-evsel]')){ const no = +e.target.dataset.evsel; e.target.checked ? EV.sel.add(no) : EV.sel.delete(no); renderEval(); return; }
  if (e.target.matches('[data-evbulk], [data-evbulkt]')){
    let v = e.target.value.trim(); if (!v) return;
    if (e.target.matches('[data-evbulkt]')){ v = Number(v); if (isNaN(v)){ toast('숫자로 적어 주세요.'); return; } }
    const who = (EV.sel.size ? roster.filter(r => EV.sel.has(r.no)) : roster).map(r => r.no);
    evSetRes(x, who, v); toast(`${EV.sel.size ? who.length + '명' : '모두'}에게 ${v === '__clear' ? '비웠어요' : `"${v}"을(를) 넣었어요`}.`); return;
  }
  if (e.target.matches('[data-evsc]')){ const v = e.target.value.trim(); if (v && isNaN(Number(v))){ toast('숫자로 적어 주세요.'); return; } evSetRes(x, [+e.target.dataset.evsc], v === '' ? '' : Number(v)); }
});
$('#ev-table').addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.matches('[data-evsc]')){ e.target.blur(); return; } if (e.key === 'Enter' && e.target.matches('[data-evi]')){ e.preventDefault(); e.target.click(); } });
$('#ev-table').addEventListener('submit', e => {
  e.preventDefault(); if (!S.uid) return;
  const g = id => ($('#evf-' + id) || {}).value || '';
  const cur = EV.edit >= 0 ? S.ev.items[EV.edit] || {} : {};
  const lvNames = cur.levels && cur.levels.length ? cur.levels.map(l => l[0]) : EV_LV;
  const it = {subj:g('subj').trim() || '기타', when:g('when').trim(), unit:g('unit').trim(), elem:g('elem').trim(), std:g('std').trim(), method:g('method').trim(), levels:lvNames.map((n, i) => [n, g('lv' + i).trim()]).filter(l => l[1]), lvText:cur.lvText || '', done:!!cur.done, doneAt:cur.doneAt || null};
  if (!it.elem && !it.unit){ toast('단원이나 평가 요소를 적어 주세요.'); return; }
  S.ev.items = S.ev.items || [];
  if (EV.edit >= 0){ S.ev.items[EV.edit] = it; EV.open = EV.edit; } else { S.ev.items.push(it); EV.open = S.ev.items.length - 1; }
  EV.edit = null; evSave(); renderEval(); toast('저장했어요.');
});
/* 한글(.hwpx) 평가 계획 읽기: hwpx는 zip 안에 표가 XML로 들어 있어요 */
async function unzipText(buf, want){
  const dv = new DataView(buf), u8 = new Uint8Array(buf), out = {};
  let e = buf.byteLength - 22; while (e >= 0 && dv.getUint32(e, true) !== 0x06054b50) e--;
  if (e < 0) throw new Error('zip');
  let p = dv.getUint32(e + 16, true); const n = dv.getUint16(e + 10, true), td = new TextDecoder();
  for (let k = 0; k < n; k++){
    if (dv.getUint32(p, true) !== 0x02014b50) break;
    const method = dv.getUint16(p + 10, true), csize = dv.getUint32(p + 20, true), nl = dv.getUint16(p + 28, true), xl = dv.getUint16(p + 30, true), cl = dv.getUint16(p + 32, true), off = dv.getUint32(p + 42, true);
    const name = td.decode(u8.subarray(p + 46, p + 46 + nl)); p += 46 + nl + xl + cl;
    if (!want(name)) continue;
    const ds = off + 30 + dv.getUint16(off + 26, true) + dv.getUint16(off + 28, true), data = u8.subarray(ds, ds + csize);
    out[name] = method === 0 ? td.decode(data) : await new Response(new Blob([data]).stream().pipeThrough(new DecompressionStream('deflate-raw'))).text();
  }
  return out;
}
function evParseXml(xmls){
  const items = []; let subj = '';
  const lname = el => el.localName;
  const kids = (el, n) => [...el.children].filter(c => lname(c) === n);
  const cellText = tc => [...tc.getElementsByTagNameNS('*', 'p')].map(p => [...p.getElementsByTagNameNS('*', 't')].map(t => t.textContent).join('')).map(x => x.replace(/\s+/g, ' ').trim()).filter(Boolean).join(' ').trim();
  xmls.forEach(xml => {
    const doc = new DOMParser().parseFromString(xml, 'application/xml');
    [...doc.getElementsByTagNameNS('*', 'tbl')].forEach(tbl => {
      const rows = kids(tbl, 'tr').map(tr => kids(tr, 'tc').map(tc => { const a = kids(tc, 'cellAddr')[0], sp = kids(tc, 'cellSpan')[0]; return {c:+(a && a.getAttribute('colAddr') || 0), rs:+(sp && sp.getAttribute('rowSpan') || 1), t:cellText(tc)}; }));
      if (!rows.length) return;
      if (rows.length === 1){ const t = rows[0].map(c => c.t).join(' '); const m = t.match(/\d\s*학년\s*\d\s*학기\s*(.+)$/); if (m) subj = m[1].trim(); return; }
      const head = rows[0], col = re => (head.find(c => re.test(c.t.replace(/\s/g, ''))) || {}).c;
      const cE = col(/평가요소/); if (cE == null) return;
      const cS = col(/성취기준/), cU = col(/단원|평가영역/), cM = col(/방법/), cL = col(/성취수준/), cW = col(/시기/);
      const at = (r, c) => (c == null ? '' : ((r.find(x => x.c === c) || {}).t || ''));
      let cur = null;
      rows.slice(1).forEach(r => {
        const starts = r.some(x => x.c === cE);
        if (starts){
          cur = {subj:subj || '기타', std:at(r, cS), unit:at(r, cU), elem:at(r, cE).replace(/^▪\s*/, '').replace(/\s▪\s*/g, ' · '), method:at(r, cM).replace(/^▪\s*/, '').replace(/\s▪\s*/g, ' · '), when:at(r, cW), levels:[], lvText:''};
          items.push(cur);
        }
        if (!cur || cL == null) return;
        const nm = at(r, cL), tx = at(r, cL + 1);
        if (EV_LV.includes(nm.replace(/\s+/g, ' '))) cur.levels.push([nm, tx]);
        else if (starts && nm) cur.lvText = nm;
      });
    });
  });
  return items;
}
$('#ev-file-btn').onclick = () => { if (!S.uid) return; $('#ev-file').value = ''; $('#ev-file').click(); };
$('#ev-file').addEventListener('change', async e => {
  const f = e.target.files && e.target.files[0]; if (!f) return;
  if (/\.hwp$/i.test(f.name)){ toast('.hwp 파일은 읽을 수 없어요. 한글에서 "다른 이름으로 저장 → HWPX"로 저장한 뒤 올려 주세요.'); return; }
  try {
    const xs = await unzipText(await f.arrayBuffer(), n => /^Contents\/section\d+\.xml$/.test(n));
    const items = evParseXml(Object.keys(xs).sort((a, b) => a.localeCompare(b, 'en', {numeric:true})).map(k => xs[k]));
    if (!items.length){ toast('파일에서 평가 표를 찾지 못했어요. "평가 요소" 칸이 있는 표인지 확인해 주세요.'); return; }
    const had = (S.ev.items || []).length;
    const key = x => `${x.subj}|${x.elem}`, was = {}; (S.ev.items || []).forEach(x => { if (x.done) was[key(x)] = x.doneAt || Date.now(); });
    items.forEach(x => { if (was[key(x)]){ x.done = true; x.doneAt = was[key(x)]; } });
    S.ev.items = items; EV.subj = 'all'; EV.open = null; EV.edit = null; evSave(); renderEval();
    toast(`${new Set(items.map(x => x.subj)).size}개 과목, ${items.length}개 평가를 가져왔어요.${had ? ' (예전 목록은 바꿨어요)' : ''}`);
  } catch (er){ console.error(er); toast('파일을 읽지 못했어요. 한글에서 HWPX로 다시 저장해 보세요.'); }
});
$('#ev-list').addEventListener('click', async e => {
  if (!S.uid) return;
  const mv = e.target.closest('[data-evmv]'), del = e.target.closest('[data-evdel]');
  const im = S.ev.imgs || [];
  if (mv){ const i = +mv.dataset.i, j = i + +mv.dataset.evmv; if (j < 0 || j >= im.length) return; [im[i], im[j]] = [im[j], im[i]]; evSave(); renderEval(); return; }
  if (del){ if (!twoStep(del, '정말 지울까요?')) return; const r = im.splice(+del.dataset.evdel, 1)[0]; evSave(); renderEval(); if (r) dropImage(r); }
});
$('#p-eval').addEventListener('dragover', e => { if ([...(e.dataTransfer.types || [])].includes('Files')){ e.preventDefault(); } });
$('#p-eval').addEventListener('drop', e => { const f = [...(e.dataTransfer.files || [])].filter(x => /^image\//.test(x.type)); if (!f.length) return; e.preventDefault(); attach('eval', f); });

/* ================= 교과 전담: 시간표·시수, 오늘 수업 ================= */
const JDP = () => `data/users/${S.uid}/jd`;
function jdTermDefault(){
  const d = today(), y = d.getFullYear(), m = d.getMonth() + 1;
  if (m >= 3 && m <= 7) return [`${y}-03-02`, `${y}-07-31`];
  if (m >= 8) return [`${y}-08-17`, `${y + 1}-02-28`];
  return [`${y - 1}-08-17`, `${y}-02-28`];
}
function jdNorm(j){
  j = j || {};
  if (!j.base || typeof j.base !== 'object') j.base = {};
  for (let w = 1; w <= 5; w++){ const a = Array.isArray(j.base[w]) ? j.base[w] : []; j.base[w] = Array.from({length:6}, (_, i) => String(a[i] || '')); }
  if (!j.weeks || typeof j.weeks !== 'object') j.weeks = {};
  if (!j.targets || typeof j.targets !== 'object') j.targets = {};
  if (!j.last || typeof j.last !== 'object') j.last = {};
  const [f, t] = jdTermDefault(); if (!j.from) j.from = f; if (!j.to) j.to = t;
  j.subject = j.subject || '';
  return j;
}
S.jd = jdNorm({});
const jdSave = () => { if (!S.uid) return; queueSet(JDP(), () => JSON.parse(JSON.stringify(Object.assign({}, S.jd, {updatedAt:Date.now()}))), false); };
const jdCls = v => String(v || '').trim();
/* 41 → 4-1 처럼 읽기 좋게 */
const jdLabel = v => { v = jdCls(v); const m = v.match(/^([1-6])([1-9])$/); return m ? `${m[1]}-${m[2]}` : v; };
function jdWeekCells(mon){ const o = S.jd.weeks[mon]; return o && o.c ? o.c : null; }
function jdCell(mon, wd, p){ const c = jdWeekCells(mon); return jdCls(c ? (c[wd] || [])[p] : S.jd.base[wd][p]); }
function jdOff(k){ const d = fromYmd(k), w = d.getDay(); if (w === 0 || w === 6) return '주말'; if (HOLIDAYS[k]) return HOLIDAYS[k]; const o = subjFor(k).off; return o || ''; }
function jdWeeks(){
  const out = []; if (!S.jd.from || !S.jd.to || S.jd.from > S.jd.to) return out;
  let m = fromYmd(mondayOf(S.jd.from)); const end = S.jd.to;
  for (let i = 0; i < 60 && ymd(m) <= end; i++, m = addDays(m, 7)) out.push(ymd(m));
  return out;
}
const jdInTerm = k => k >= S.jd.from && k <= S.jd.to;
/* 전담 점심: 요일마다 따로 (여러 학년을 맡으면 요일마다 다를 수 있어요). 안 정하면 학년 설정을 따라요. */
const jdLunch = wd => { const v = +((S.jd.lunch || {})[wd]); return v >= 1 && v <= 5 ? v : lunchAt(); };
const jdLunchK = k => jdLunch(fromYmd(k).getDay());
/* 주별 반 시수: {mon: {cls: n}} — 학기 밖 날, 쉬는 날은 세지 않아요 */
function jdCount(){
  const per = {}, all = new Set();
  jdWeeks().forEach(mon => {
    const c = {};
    for (let wd = 1; wd <= 5; wd++){
      const k = ymd(addDays(fromYmd(mon), wd - 1)); if (!jdInTerm(k) || jdOff(k)) continue;
      for (let p = 0; p < 6; p++){ const v = jdCell(mon, wd, p); if (v){ c[v] = (c[v] || 0) + 1; all.add(v); } }
    }
    per[mon] = c;
  });
  Object.values(S.jd.base).forEach(a => a.forEach(v => v && all.add(jdCls(v))));
  Object.keys(S.jd.targets).forEach(v => all.add(v));
  const cls = [...all].filter(Boolean).sort((a, b) => a.localeCompare(b, 'ko', {numeric:true}));
  return {per, cls};
}
/* 한 칸 바꾸기 (이번 주만): 기본 시간표와 같아지면 그 주 바꿈을 지워요 */
function jdSetCell(mon, w, p, v){
  const o = Object.assign({}, S.jd.weeks[mon] || {});
  const c = o.c ? JSON.parse(JSON.stringify(o.c)) : JSON.parse(JSON.stringify(S.jd.base));
  c[w] = c[w] || []; c[w][p] = jdCls(v);
  const same = [1, 2, 3, 4, 5].every(x => Array.from({length:6}, (_, i) => jdCls((c[x] || [])[i])).every((y, i) => y === jdCls(S.jd.base[x][i])));
  if (same) delete o.c; else o.c = c;
  S.jd.weeks[mon] = o;
}
/* 반별 보강: 목표(없으면 평소 시간표대로라면 했을 시수) - 지금 시간표대로 할 시수, 빠진 날 */
function jdDeficit(){
  const {cls} = jdCount(), out = [];
  cls.forEach(c => {
    let planned = 0, normal = 0; const lost = [];
    jdWeeks().forEach(mon => { for (let w = 1; w <= 5; w++){ const k = ymd(addDays(fromYmd(mon), w - 1)); if (!jdInTerm(k)) continue; const off = jdOff(k) && jdOff(k) !== '주말';
      for (let p = 0; p < 6; p++){ const b = jdCls(S.jd.base[w][p]) === c, now = !off && jdCell(mon, w, p) === c;
        if (b) normal++; if (now) planned++; if (b && !now && !lost.includes(k)) lost.push(k); } } });
    const t = S.jd.targets[c], goal = t === '' || t == null ? normal : +t;
    out.push({c, planned, goal, def:goal - planned, lost});
  });
  return out;
}
const JMV = {from:null, undo:null, fill:null};
function jdUndoSet(msg){ const prev = JSON.parse(JSON.stringify(S.jd.weeks)); JMV.undo = {msg, prev}; }
function renderJdTools(){
  const el = $('#jd-tools'); if (!el) return;
  const D = jdDeficit().filter(x => x.def > 0 || x.lost.length), need = D.reduce((a, x) => a + Math.max(0, x.def), 0);
  let h = '';
  if (JMV.from){ const [dk, p] = JMV.from; h += `<div class="jmv-bar">${esc(jdLabel(JMV.fromC))} · ${mdShort(dk)} ${+p + 1}교시를 옮길 자리를 누르세요. 수업이 있는 칸을 누르면 서로 바꿔요. <button type="button" class="btn small" data-jmv-cancel>그만두기</button></div>`; }
  else if (JMV.undo) h += `<div class="jmv-bar ok">${esc(JMV.undo.msg)} <button type="button" class="btn small" data-jmv-undo>되돌리기</button></div>`;
  if (JMV.fill){ const [dk, p] = JMV.fill, cand = jdDeficit().filter(x => x.def > 0).sort((a, b) => b.def - a.def);
    h += `<div class="jfill"><div class="row"><b>${fmtMD(dk)} ${+p + 1}교시에 넣을 반</b><span class="hint grow">가장 많이 모자란 반부터 보여요</span><button type="button" class="x" data-jfill-x aria-label="닫기">×</button></div>
      ${cand.length ? cand.map(x => `<div class="jfill-it"><span class="chip">${esc(jdLabel(x.c))}</span><b>${x.def}시간 모자람</b><span class="hint">빠진 날 ${x.lost.slice(0, 6).map(mdShort).join(', ')}${x.lost.length > 6 ? ' …' : ''}</span><span class="grow"></span><button type="button" class="btn small primary" data-jfill-put="${esc(x.c)}">넣기</button></div>`).join('') : '<p class="hint" style="margin:4px 0">모자란 반이 없어요.</p>'}
      <form class="row" data-jfill-form style="margin-top:6px"><input type="text" placeholder="다른 반 (예: 5-2)" style="width:9em" aria-label="넣을 반"><button type="submit" class="btn small">넣기</button></form></div>`; }
  h += `<details class="jdef"${JMV.defOpen ? ' open' : ''}><summary>보강할 수업 <b>${need}</b>시간${D.length ? '' : ' · 모두 맞아요'}</summary>${D.length ? `<table class="jdef-t"><thead><tr><th>반</th><th>지금 시간표대로</th><th>목표</th><th>보강</th><th>빠진 날</th></tr></thead><tbody>${D.map(x => `<tr><td>${esc(jdLabel(x.c))}</td><td>${x.planned}</td><td>${x.goal}</td><td class="${x.def > 0 ? 'bad' : x.def < 0 ? 'over' : 'good'}">${x.def > 0 ? x.def + '시간 모자람' : x.def < 0 ? -x.def + '시간 많음' : '맞음'}</td><td class="hint">${x.lost.map(mdShort).join(', ')}</td></tr>`).join('')}</tbody></table><p class="hint" style="margin:6px 0 0">목표 시수는 시간표·시수 탭에서 정해요. 안 정하면 평소 시간표대로라면 했을 시수로 견줘요. 빈칸의 +를 누르면 모자란 반을 바로 넣어요.</p>` : ''}</details>`;
  el.innerHTML = h;
}
function renderJTT(){
  if (!$('#p-jtt') || S.meTab !== 'jtt') return;
  const ae = document.activeElement;
  if (ae !== $('#jt-subj')) $('#jt-subj').value = S.jd.subject || '';
  if (ae !== $('#jt-from')) $('#jt-from').value = S.jd.from || '';
  if (ae !== $('#jt-to')) $('#jt-to').value = S.jd.to || '';
  // 기본 시간표
  let b = '<table class="jt-base"><thead><tr><th></th>' + [1, 2, 3, 4, 5].map(w => `<th>${WD[w]}</th>`).join('') + '</tr></thead><tbody>';
  for (let p = 0; p < 6; p++){ b += `<tr><th>${p + 1}교시</th>` + [1, 2, 3, 4, 5].map(w => `<td><input id="jb-${w}-${p}" data-jb="${w},${p}" value="${esc(S.jd.base[w][p])}" aria-label="${WD[w]}요일 ${p + 1}교시 반"></td>`).join('') + '</tr>'; }
  b += `<tr class="jt-lunch"><th>점심</th>` + [1, 2, 3, 4, 5].map(w => `<td><select data-jlunch="${w}" aria-label="${WD[w]}요일 점심">${[1, 2, 3, 4, 5].map(n => `<option value="${n}" ${jdLunch(w) === n ? 'selected' : ''}>${n}교시 뒤</option>`).join('')}</select></td>`).join('') + '</tr>';
  $('#jt-base').innerHTML = b + '</tbody></table>';
  renderJTTWeeks(); renderJTTSum();
}
function renderJTTWeeks(){
  const {per, cls} = jdCount(), tk = ymd(today()), curMon = mondayOf(ymd(today()));
  let h = '<table class="jt-weeks"><thead><tr><th rowspan="2">주</th><th rowspan="2">기간</th><th rowspan="2">확정</th>' + [1, 2, 3, 4, 5].map(w => `<th colspan="6" class="dsep">${WD[w]}</th>`).join('') + (cls.length ? `<th colspan="${cls.length}" class="dsep">이번 주 시수</th>` : '') + '<th rowspan="2"></th></tr><tr>';
  for (let w = 1; w <= 5; w++) for (let p = 0; p < 6; p++) h += `<th class="${p === 0 ? 'dsep' : ''}">${p + 1}</th>`;
  h += cls.map((c, i) => `<th class="${i === 0 ? 'dsep' : ''}">${esc(jdLabel(c))}</th>`).join('') + '</tr></thead><tbody>';
  jdWeeks().forEach((mon, i) => {
    const m0 = fromYmd(mon), fri = addDays(m0, 4), o = S.jd.weeks[mon] || {};
    h += `<tr class="${ymd(fri) < tk ? 'past' : ''}"><td class="wk ${mon === curMon ? 'now' : ''}">${i + 1}</td><td class="wk ${mon === curMon ? 'now' : ''}">${m0.getMonth() + 1}.${m0.getDate()}~${fri.getMonth() + 1}.${fri.getDate()}</td><td><input type="checkbox" data-jok="${mon}" ${o.ok ? 'checked' : ''} aria-label="${i + 1}주 확정"></td>`;
    for (let w = 1; w <= 5; w++){
      const k = ymd(addDays(m0, w - 1)), off = !jdInTerm(k) ? '학기 밖' : jdOff(k);
      for (let p = 0; p < 6; p++){
        const v = jdCell(mon, w, p), chg = o.c && v !== jdCls(S.jd.base[w][p]);
        h += `<td class="${p === 0 ? 'dsep' : ''} ${off ? 'off' : ''} ${chg ? 'chg' : ''}" ${off && p === 0 ? `title="${esc(off)}"` : ''}><input data-jw="${mon},${w},${p}" value="${esc(v)}" aria-label="${i + 1}주 ${WD[w]} ${p + 1}교시"></td>`;
      }
    }
    h += cls.map((c, j) => { const n = (per[mon] || {})[c] || 0; return `<td class="cnt ${n ? '' : 'z'} ${j === 0 ? 'dsep' : ''}">${n}</td>`; }).join('');
    h += `<td>${o.c ? `<button type="button" class="btn small" data-jreset="${mon}" title="이 주를 기본 시간표로 되돌리기">기본으로</button>` : ''}</td></tr>`;
  });
  $('#jt-weeks').innerHTML = h + '</tbody></table>';
}
function renderJTTSum(){
  const {per, cls} = jdCount(), tk = ymd(today());
  if (!cls.length){ $('#jt-sum').innerHTML = '<p class="hint" style="margin:0">아래 기본 시간표에 반을 적으면 여기서 반별 시수를 세어 줘요.</p>'; return; }
  const sumTo = (c, lim) => { let n = 0; jdWeeks().forEach(mon => { for (let w = 1; w <= 5; w++){ const k = ymd(addDays(fromYmd(mon), w - 1)); if (!jdInTerm(k) || jdOff(k) || (lim && k > lim)) continue; for (let p = 0; p < 6; p++) if (jdCell(mon, w, p) === c) n++; } }); return n; };
  let h = '<table class="jt-sum"><thead><tr><th>반</th><th>목표 시수</th><th>시간표대로 하면</th><th>차이</th><th>오늘까지</th><th>남은 시수</th></tr></thead><tbody>';
  cls.forEach(c => {
    const t = S.jd.targets[c], tot = sumTo(c), done = sumTo(c, tk), tn = t === '' || t == null ? null : +t;
    const diff = tn == null ? '' : tot - tn;
    h += `<tr><td class="cls">${esc(jdLabel(c))}</td><td><input type="number" min="0" max="999" data-jtg="${esc(c)}" value="${tn == null ? '' : tn}" aria-label="${esc(jdLabel(c))} 목표 시수"></td><td>${tot}</td>
      <td class="${diff === '' ? '' : diff === 0 ? 'good' : 'bad'}">${diff === '' ? '' : diff === 0 ? '딱 맞음' : diff > 0 ? `${diff}시간 많음` : `${-diff}시간 모자람`}</td><td>${done}</td><td>${tn == null ? '' : Math.max(0, tn - done)}</td></tr>`;
  });
  $('#jt-sum').innerHTML = h + '</tbody></table>';
}
$('#p-jtt').addEventListener('change', e => {
  const el = e.target; if (!S.uid) return;
  if (el.id === 'jt-subj'){ S.jd.subject = el.value.trim(); jdSave(); renderHeader(); return; }
  if (el.id === 'jt-from' || el.id === 'jt-to'){ if (el.value) S.jd[el.id === 'jt-from' ? 'from' : 'to'] = el.value; jdSave(); renderJTT(); return; }
  if (el.dataset.jb){ const [w, p] = el.dataset.jb.split(',').map(Number); S.jd.base[w][p] = jdCls(el.value); jdSave(); renderJTTWeeks(); renderJTTSum(); return; }
  if (el.dataset.jw){
    const [mon, w, p] = el.dataset.jw.split(','); const o = Object.assign({}, S.jd.weeks[mon] || {});
    const c = o.c ? JSON.parse(JSON.stringify(o.c)) : JSON.parse(JSON.stringify(S.jd.base));
    c[w][+p] = jdCls(el.value);
    const same = [1, 2, 3, 4, 5].every(x => (c[x] || []).every((v, i) => jdCls(v) === jdCls(S.jd.base[x][i])));
    if (same) delete o.c; else o.c = c;
    S.jd.weeks[mon] = o; jdSave();
    const td = el.parentElement; td.classList.toggle('chg', jdCls(el.value) !== jdCls(S.jd.base[w][+p]));
    renderJTTSum(); setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#jt-weeks'))) renderJTTWeeks(); }, 0);
    return;
  }
  if (el.dataset.jok){ const mon = el.dataset.jok; S.jd.weeks[mon] = Object.assign({}, S.jd.weeks[mon] || {}, {ok:el.checked}); jdSave(); return; }
  if (el.dataset.jtg){ const v = el.value.trim(); if (v === '') delete S.jd.targets[el.dataset.jtg]; else S.jd.targets[el.dataset.jtg] = Math.max(0, Math.round(+v) || 0); jdSave(); renderJTTSum(); }
});
$('#jt-weeks').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#jt-weeks'))) renderJTTWeeks(); }, 0));
$('#jt-weeks').addEventListener('click', e => { const b = e.target.closest('[data-jreset]'); if (!b) return; const o = Object.assign({}, S.jd.weeks[b.dataset.jreset] || {}); delete o.c; S.jd.weeks[b.dataset.jreset] = o; jdSave(); renderJTTWeeks(); renderJTTSum(); });
/* 엔터·화살표로 칸 옮기기 */
$('#p-jtt').addEventListener('keydown', e => {
  const el = e.target; if (!(el.dataset && (el.dataset.jw || el.dataset.jb))) return;
  const key = e.key; if (!['Enter', 'ArrowDown', 'ArrowUp', 'ArrowLeft', 'ArrowRight'].includes(key)) return;
  if ((key === 'ArrowLeft' && el.selectionStart > 0) || (key === 'ArrowRight' && el.selectionEnd < el.value.length)) return;
  const tbl = el.closest('table'), cells = [...tbl.querySelectorAll('input[data-jw],input[data-jb]')];
  const tr = el.closest('tr'), rows = [...tbl.querySelectorAll('tbody tr')], ri = rows.indexOf(tr), ci = [...tr.querySelectorAll('input[data-jw],input[data-jb]')].indexOf(el);
  let t = null;
  if (key === 'ArrowLeft') t = cells[cells.indexOf(el) - 1];
  else if (key === 'ArrowRight') t = cells[cells.indexOf(el) + 1];
  else { const r = rows[ri + (key === 'ArrowUp' ? -1 : 1)]; if (r) t = r.querySelectorAll('input[data-jw],input[data-jb]')[ci]; }
  if (t){ e.preventDefault(); t.focus(); t.select(); }
});
/* 한글·엑셀 표를 기본 시간표에 붙여 넣기: 칸마다 나눠 넣어요 */
function jdGridFromClip(cd){
  const html = cd.getData('text/html') || '', text = cd.getData('text/plain') || '';
  let rows = [];
  if (/<table/i.test(html)){
    const doc = new DOMParser().parseFromString(html, 'text/html'), t = doc.querySelector('table');
    rows = [...t.querySelectorAll('tr')].map(tr => [...tr.children].filter(c => /^T[DH]$/.test(c.tagName)).map(c => { const v = (c.innerText || c.textContent || '').replace(/\s+/g, ' ').trim(); const span = +c.getAttribute('colspan') || 1; return Array(span).fill(v); }).flat());
  } else if (text.includes('\t') || text.trim().includes('\n')){
    rows = text.replace(/\r/g, '').replace(/\n+$/, '').split('\n').map(l => l.split('\t').map(x => x.replace(/\s+/g, ' ').trim()));
  }
  rows = rows.filter(r => r.some(Boolean));
  return rows.length > 1 || (rows[0] && rows[0].length > 1) ? rows : null;
}
$('#jt-base').addEventListener('change', e => {
  const el = e.target.closest('[data-jlunch]'); if (!el || !S.uid) return;
  S.jd.lunch = Object.assign({}, S.jd.lunch, {[el.dataset.jlunch]:+el.value}); jdSave(); toast(`${WD[+el.dataset.jlunch]}요일 점심을 ${el.value}교시 뒤로 했어요.`);
});
$('#jt-base').addEventListener('paste', e => {
  const el = e.target.closest('[data-jb]'); if (!el || !S.uid) return;
  const g = jdGridFromClip(e.clipboardData); if (!g) return;
  e.preventDefault();
  const DAYS = {'월':1, '화':2, '수':3, '목':4, '금':5};
  const dayOf = v => { const m = String(v).match(/^([월화수목금])(요일)?$/); return m ? DAYS[m[1]] : 0; };
  let colDay = null, r0 = 0;
  const hi = g.findIndex(r => r.filter(v => dayOf(v)).length >= 3);
  if (hi >= 0){ colDay = g[hi].map(dayOf); r0 = hi + 1; }
  const body = g.slice(r0);
  const perOf = v => { const m = String(v).match(/^(\d)\s*(교시)?$/); return m ? +m[1] : 0; };
  const hasPerCol = body.filter(r => perOf(r[0])).length >= Math.min(3, body.length);
  const [w0, p0] = el.dataset.jb.split(',').map(Number);
  let n = 0;
  body.forEach((r, ri) => {
    const p = hasPerCol ? perOf(r[0]) - 1 : (colDay ? ri : p0 - 0 + ri);
    if (p < 0 || p > 5) return;
    r.forEach((v, ci) => {
      if (hasPerCol && ci === 0) return;
      const w = colDay ? colDay[ci] : w0 + ci - (hasPerCol ? 1 : 0);
      if (!w || w < 1 || w > 5) return;
      S.jd.base[w][p] = jdCls(v).slice(0, 20); n++;
    });
  });
  if (!n){ toast('표에서 반을 찾지 못했어요. 요일 줄과 교시 칸까지 함께 복사해 보세요.'); return; }
  jdSave(); renderJTT(); toast(`기본 시간표 ${n}칸을 채웠어요. 주별 시간표에도 그대로 깔렸어요.`);
});
$('#jt-refill').onclick = e => {
  if (!S.uid) return;
  const ch = Object.values(S.jd.weeks).filter(o => o.c).length;
  if (ch && !twoStep(e.currentTarget, `고친 ${ch}주를 기본으로 되돌릴까요?`)) return;
  Object.keys(S.jd.weeks).forEach(m => { const o = Object.assign({}, S.jd.weeks[m]); delete o.c; S.jd.weeks[m] = o; });
  jdSave(); renderJTT(); toast('학기 전체를 기본 시간표로 채웠어요. 바뀐 주만 칸을 고치면 돼요.');
};
/* 스프레드시트 붙여 넣기 */
$('#jt-paste-open').onclick = () => { $('#jt-paste').hidden = false; $('#jt-paste-txt').focus(); };
$('#jt-paste-cancel').onclick = () => { $('#jt-paste').hidden = true; };
function jdParseSheet(text){
  const rows = String(text || '').replace(/\r/g, '').split('\n').map(l => l.split('\t'));
  const hi = rows.findIndex(r => r.filter(x => /^[1-7]$/.test(x.trim())).length >= 12);
  if (hi < 0) return {err:'교시 번호 줄(1 2 3 4 5 6 1 2 …)을 찾지 못했어요. 그 줄부터 함께 복사해 주세요.'};
  const map = []; let day = 0, prev = 99;
  rows[hi].forEach((x, ci) => { const n = +x.trim(); if (!/^[1-7]$/.test(x.trim())) return; if (n <= prev) day++; prev = n; if (day >= 1 && day <= 5 && n <= 6) map.push([ci, day, n - 1]); });
  const now = today(), sy = now.getMonth() + 1 >= 3 ? now.getFullYear() : now.getFullYear() - 1;
  const weeks = {}; let first = null, last = null;
  rows.slice(hi + 1).forEach(r => {
    const di = r.findIndex(x => /^\s*\d{1,2}\s*\.\s*\d{1,2}\s*-/.test(x)); if (di < 0) return;
    const m = r[di].match(/(\d{1,2})\s*\.\s*(\d{1,2})/); const mo = +m[1], dd = +m[2];
    const d = new Date(mo >= 3 ? sy : sy + 1, mo - 1, dd); const mon = mondayOf(ymd(d));
    const c = {1:['', '', '', '', '', ''], 2:['', '', '', '', '', ''], 3:['', '', '', '', '', ''], 4:['', '', '', '', '', ''], 5:['', '', '', '', '', '']};
    map.forEach(([ci, w, p]) => { c[w][p] = jdCls(r[ci]); });
    const ok = r.slice(di + 1, di + 3).some(x => /^(TRUE|true|✔|✓|o|O|확정)$/.test(x.trim()));
    weeks[mon] = {c, ok}; if (!first || mon < first) first = mon; if (!last || mon > last) last = mon;
  });
  if (!first) return {err:'"3. 9- 3.13"처럼 기간이 적힌 줄을 찾지 못했어요.'};
  // 기본 시간표 = 칸마다 가장 많이 나온 반
  const base = {};
  for (let w = 1; w <= 5; w++){ base[w] = []; for (let p = 0; p < 6; p++){ const cnt = {}; Object.values(weeks).forEach(o => { const v = o.c[w][p]; cnt[v] = (cnt[v] || 0) + 1; }); base[w][p] = Object.entries(cnt).sort((a, b) => b[1] - a[1])[0][0]; } }
  return {weeks, base, first, last};
}
$('#jt-paste-txt').addEventListener('input', () => { const r = jdParseSheet($('#jt-paste-txt').value); $('#jt-paste-info').textContent = r.err || `${Object.keys(r.weeks).length}주를 찾았어요 (${fmtMD(r.first)} 주 ~ ${fmtMD(r.last)} 주).`; });
$('#jt-paste-go').onclick = () => {
  if (!S.uid){ toast('로그인한 상태로 열어야 쓸 수 있어요.'); return; }
  const r = jdParseSheet($('#jt-paste-txt').value); if (r.err){ toast(r.err); return; }
  S.jd.base = r.base; S.jd.weeks = {};
  Object.entries(r.weeks).forEach(([mon, o]) => { const same = [1, 2, 3, 4, 5].every(w => o.c[w].every((v, i) => v === r.base[w][i])); S.jd.weeks[mon] = same ? {ok:o.ok} : o; });
  S.jd.from = r.first; S.jd.to = ymd(addDays(fromYmd(r.last), 4));
  jdSave(); $('#jt-paste').hidden = true; $('#jt-paste-txt').value = ''; $('#jt-paste-info').textContent = '';
  renderJTT(); toast(`${Object.keys(r.weeks).length}주 시간표를 넣었어요.`);
};

/* ---------- 오늘 수업 ---------- */
function jdDayClasses(k){
  const w = fromYmd(k).getDay(); if (w < 1 || w > 5 || !jdInTerm(k)) return [];
  const mon = mondayOf(k);
  return Array.from({length:6}, (_, p) => jdCell(mon, w, p));
}
/* 전담 오늘 수업: 한 주 보기 (요일 × 교시, 반과 차시 한 줄) */
const JDW = {view:'week'};
async function renderJDayWeek(){
  const k = S.jDate, mon = mondayOf(k), days = [0, 1, 2, 3, 4].map(i => ymd(addDays(fromYmd(mon), i))), m0 = fromYmd(mon), f0 = fromYmd(days[4]);
  $('#jd-label').textContent = `${m0.getMonth() + 1}월 ${m0.getDate()}일 ~ ${f0.getMonth() + 1}월 ${f0.getDate()}일`; $('#jd-date').value = k;
  $('#jd-memo-lab').textContent = `${fmtMD(k)} 메모`;
  $('#jd-ev').innerHTML = days.map(dk => { const off = jdOff(dk); return (off && off !== '주말' ? `<span class="chip school">${mdShort(dk)} 쉬는 날 · ${esc(off)}</span>` : '') + schoolEvents(dk).map(t => `<span class="chip school">${mdShort(dk)} ${esc(t)}</span>`).join(''); }).join('');
  if (document.activeElement !== $('#jd-memo')) $('#jd-memo').value = (S.day || {}).memo || '';
  const noTT = !Object.values(S.jd.base).some(a => a.some(Boolean)) && !Object.keys(S.jd.weeks).length;
  if (noTT){ $('#jd-week').innerHTML = '<div class="jd-empty">먼저 <a href="#me-jtt">시간표·시수</a>에 전담 시간표를 넣어 주세요. 그러면 한 주에 들어갈 반이 여기 차례로 떠요.</div>'; return; }
  if (S.db && S.uid){ await jlLoadWeek(false); if (S.meTab !== 'jday' || JDW.view !== 'week') return; }
  if (document.activeElement && document.activeElement.closest('#jd-week textarea')) return;
  const tk = ymd(today()), cl = days.map(dk => jdOff(dk) ? [] : jdDayClasses(dk)), Ls = days.map(jdLunchK);
  const maxP = Math.max(6, ...cl.map(a => a.length));
  let h = `<div class="tablewrap"><table class="pp-wk jd-wk"><thead><tr><th class="n">교시</th>${days.map(dk => { const d = fromYmd(dk), off = jdOff(dk); return `<th class="${dk === tk ? 'today' : ''} ${dk === k ? 'sel' : ''}"><button type="button" class="linkbtn" data-jd-day="${dk}" title="이날 메모로 가기">${WD[d.getDay()]} ${d.getMonth() + 1}/${d.getDate()}</button>${off ? `<small>${esc(off)}</small>` : ''}</th>`; }).join('')}</tr></thead><tbody>`;
  /* 교시 위에 그날 끝낼 할 일 (나의 할 일 + 학년 할 일). 오늘 칸에는 지난 것도 */
  { let todos = []; try { todos = myTodos(); } catch (e){}
    const cell = dk => { const its = todos.filter(t => t.due === dk || (dk === tk && t.due && t.due < tk)); return its.length ? its.slice(0, 6).map(t => `<button type="button" class="jd-todo ${t.due < tk ? 'late' : ''}" data-act="todo-toggle" data-id="${esc(t.id)}" data-src="${esc(t.src)}" title="누르면 끝낸 것으로 표시해요"><span class="bx"></span>${t.src === 'grade' ? '<small>학년</small>' : ''}${esc(t.title)}</button>`).join('') + (its.length > 6 ? `<span class="hint">+${its.length - 6}개</span>` : '') : ''; };
    if (days.some(dk => cell(dk))) h += `<tr class="jd-todo-row"><td class="n">할 일</td>${days.map(dk => `<td>${cell(dk)}</td>`).join('')}</tr>`; }
  for (let p = 0; p < maxP; p++){
    if (Ls.includes(p)) h += Ls.every(x => x === p) ? `<tr class="lunch"><td colspan="6">점심</td></tr>` : `<tr class="lunch"><td class="nl"></td>${Ls.map(x => `<td class="${x === p ? '' : 'nl'}">${x === p ? '점심' : ''}</td>`).join('')}</tr>`;
    h += `<tr><td class="n">${p + 1}</td>${days.map((dk, di) => {
      if (jdOff(dk)) return '<td class="off"></td>';
      const c = cl[di][p], mv = JMV.from && JMV.from[0] === dk && JMV.from[1] === p;
      if (!c) return `<td class="empty ${JMV.from ? 'jmv-tgt' : ''}" data-jcell="${dk}|${p}">${JMV.from ? '<span class="jmv-here">여기로</span>' : `<button type="button" class="jfill-b" data-jfill="${dk}|${p}" title="빈 시간: 모자란 반 넣기" aria-label="${mdShort(dk)} ${p + 1}교시에 반 넣기">+</button>`}</td>`;
      const L = ((jdDayDoc(dk).jd) || {})[p + 1] || {}, nx = jlNext(c), ph = (L.done || !nx) ? '차시' : jlTitle(nx);
      return `<td class="${L.done ? 'done' : ''} ${mv ? 'jmv-src' : JMV.from ? 'jmv-tgt' : ''}" data-jcell="${dk}|${p}"><div class="pw-s">${esc(jdLabel(c))}${L.done ? ' <span class="ok">✓</span>' : ''}<button type="button" class="jmv-b" data-jmv="${dk}|${p}" title="이번 주만 다른 시간으로 옮기기" aria-label="${esc(jdLabel(c))} 옮기기">⇄</button></div><textarea rows="1" data-k="${dk}" data-jdf="t" data-jdp="${p + 1}" data-jdc="${esc(c)}" placeholder="${esc(ph)}" aria-label="${mdShort(dk)} ${p + 1}교시 ${esc(jdLabel(c))} 차시">${esc(L.t || '')}</textarea></td>`;
    }).join('')}</tr>`;
  }
  h += `<tr class="jd-memo-row"><td class="n">메모</td>${days.map(dk => `<td><textarea rows="2" data-jdm="${dk}" placeholder="${mdShort(dk)} 메모" aria-label="${mdShort(dk)} 메모">${esc(jdDayDoc(dk).memo || '')}</textarea></td>`).join('')}</tr>`;
  $('#jd-week').innerHTML = h + '</tbody></table></div><div id="jd-tools"></div>';
  $$('#jd-week textarea').forEach(growTa); renderJdTools();
}
$('#jd-week').addEventListener('input', e => { if (e.target.matches('textarea')) growTa(e.target); });
/* 요일마다 메모 (그날 기록에 저장) */
function jdMemoChange(e){
  const m = e.target.closest('[data-jdm]'); if (!m || !S.uid) return;
  const dk = m.dataset.jdm, D = jdDayDoc(dk); D.memo = m.value; jdDayPut(dk);
  const tm = '저장했어요 ' + new Date().toTimeString().slice(0, 5); $('#jd-save').textContent = tm; $('#jl-save').textContent = tm;
}
$('#jd-week').addEventListener('change', e => { if (e.target.closest('[data-jdm]')) jdMemoChange(e); else jdLogChange(e); });
/* 옮기기 · 보강 넣기 */
$('#jd-week').addEventListener('click', e => {
  if (!S.uid) return;
  const rr = () => { renderJDayWeek(); renderJTTSum && $('#jt-sum') && renderJTTSum(); };
  const mvB = e.target.closest('[data-jmv]');
  if (mvB){ e.stopPropagation(); const [dk, p] = mvB.dataset.jmv.split('|'); JMV.from = [dk, +p]; JMV.fromC = jdDayClasses(dk)[+p]; JMV.fill = null; rr(); return; }
  if (e.target.closest('[data-jmv-cancel]')){ JMV.from = null; rr(); return; }
  if (e.target.closest('[data-jmv-undo]')){ if (JMV.undo){ S.jd.weeks = JMV.undo.prev; JMV.undo = null; jdSave(); toast('되돌렸어요.'); rr(); } return; }
  if (JMV.from){ const td = e.target.closest('td[data-jcell]'); if (!td || e.target.closest('textarea')) return;
    const [dk, p] = td.dataset.jcell.split('|'), [sk, sp] = JMV.from; if (dk === sk && +p === sp){ JMV.from = null; rr(); return; }
    const sv = jdDayClasses(sk)[sp], tv = jdDayClasses(dk)[+p];
    jdUndoSet(`${jdLabel(sv)}을(를) ${mdShort(dk)} ${+p + 1}교시로 ${tv ? `옮기고 ${jdLabel(tv)}와(과) 바꿨어요.` : '옮겼어요.'}`);
    jdSetCell(mondayOf(dk), fromYmd(dk).getDay(), +p, sv); jdSetCell(mondayOf(sk), fromYmd(sk).getDay(), sp, tv || '');
    JMV.from = null; jdSave(); rr(); return; }
  const fb = e.target.closest('[data-jfill]'); if (fb){ const [dk, p] = fb.dataset.jfill.split('|'); JMV.fill = [dk, +p]; renderJdTools(); return; }
  if (e.target.closest('[data-jfill-x]')){ JMV.fill = null; renderJdTools(); return; }
  const put = e.target.closest('[data-jfill-put]'); if (put && JMV.fill){ const [dk, p] = JMV.fill, c = put.dataset.jfillPut;
    jdUndoSet(`${mdShort(dk)} ${p + 1}교시에 ${jdLabel(c)} 보강을 넣었어요.`); jdSetCell(mondayOf(dk), fromYmd(dk).getDay(), p, c); JMV.fill = null; jdSave(); rr(); return; }
  if (e.target.closest('.jdef summary')) setTimeout(() => { const d = $('#jd-tools .jdef'); JMV.defOpen = !!(d && d.open); }, 0);
});
$('#jd-week').addEventListener('submit', e => { const f = e.target.closest('[data-jfill-form]'); if (!f || !JMV.fill || !S.uid) return; e.preventDefault();
  const v = jdCls(f.querySelector('input').value.replace(/^(\d)\s*[-.]\s*(\d)$/, '$1$2')); if (!v) return; const [dk, p] = JMV.fill;
  jdUndoSet(`${mdShort(dk)} ${p + 1}교시에 ${jdLabel(v)}을(를) 넣었어요.`); jdSetCell(mondayOf(dk), fromYmd(dk).getDay(), p, v); JMV.fill = null; jdSave(); renderJDayWeek(); });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && (JMV.from || JMV.fill)){ JMV.from = null; JMV.fill = null; if (S.meTab === 'jday') renderJDayWeek(); } });
$('#jd-week').addEventListener('click', e => { const b = e.target.closest('[data-jd-day]'); if (!b) return; const dk = b.dataset.jdDay; const t = $(`#jd-week [data-jdm="${dk}"]`); if (t) t.focus(); });

function renderJDay(){
  if (S.meTab !== 'jday') return;
  JDW.view = JV.v === 'day' ? 'day' : 'week';
  const wk = JDW.view === 'week';
  $('#jd-week').hidden = !wk; $('#jd-whint').hidden = !wk; $('#jd-cards').hidden = wk; $('#jd-memo').hidden = wk; $('#jd-memo-lab').hidden = wk;
  $('#jd-prev').setAttribute('aria-label', wk ? '지난주' : '전날'); $('#jd-next').setAttribute('aria-label', wk ? '다음 주' : '다음 날'); $('#jd-today').textContent = wk ? '이번 주' : '오늘';
  if (wk){ renderJDayWeek(); return; }
  $('#jd-memo-lab').textContent = '이 날 메모';
  const k = S.jDate, d = S.day || {}, log = d.jd || {};
  $('#jd-label').textContent = fmtLong(k); $('#jd-date').value = k;
  const off = jdOff(k);
  $('#jd-ev').innerHTML = (off && off !== '주말' ? `<span class="chip school">쉬는 날 · ${esc(off)}</span>` : '') + schoolEvents(k).map(t => `<span class="chip school">학교 행사 · ${esc(t)}</span>`).join('');
  if (document.activeElement && document.activeElement.closest('#jd-cards, #jd-memo')) return;
  if (document.activeElement !== $('#jd-memo')) $('#jd-memo').value = d.memo || '';
  const cls = jdDayClasses(k), has = cls.some(Boolean);
  if (!has){
    const noTT = !Object.values(S.jd.base).some(a => a.some(Boolean)) && !Object.keys(S.jd.weeks).length;
    $('#jd-cards').innerHTML = `<div class="jd-empty">${noTT ? '먼저 <a href="#me-jtt">시간표·시수</a>에 전담 시간표를 넣어 주세요. 그러면 날마다 들어갈 반이 여기 차례로 떠요.' : off ? `${esc(off)}이라 수업이 없어요.` : '이 날은 들어가는 수업이 없어요.'}</div>`;
    return;
  }
  $('#jd-cards').innerHTML = cls.map((c, p) => {
    if (!c) return '';
    const L = log[p + 1] || {}, last = S.jd.last[c];
    const showLast = last && last.date < k;
    return `<div class="jd-card ${L.done ? 'done' : ''} ${off ? 'off' : ''}">
      <div class="pn">${p + 1}교시</div>
      <div class="cl">${esc(jdLabel(c))}${L.c && L.c !== c ? `<small>원래 ${esc(jdLabel(L.c))}</small>` : ''}</div>
      <div class="bd">
        ${jlCardLine(c, L)}
        ${showLast ? `<div class="last">지난 시간 <b>${fmtMD(last.date)}</b> · ${esc(last.t || '(내용 없음)')}${last.n ? ` · <span style="color:var(--warn)">${esc(last.n)}</span>` : ''}</div>` : ''}
        <textarea rows="1" data-jdf="t" data-jdp="${p + 1}" data-jdc="${esc(c)}" placeholder="오늘 한 내용 · 진도 (예: 피구 규칙 익히기, 2/4차시)" aria-label="${p + 1}교시 ${esc(jdLabel(c))} 수업 내용">${esc(L.t || '')}</textarea>
        <div class="row"><input type="text" data-jdf="n" data-jdp="${p + 1}" data-jdc="${esc(c)}" value="${esc(L.n || '')}" placeholder="특이사항 (예: 김○○ 준비물 안 가져옴)" aria-label="${p + 1}교시 특이사항" style="flex:1">
        <label class="row" style="gap:4px;white-space:nowrap"><input type="checkbox" data-jdf="done" data-jdp="${p + 1}" data-jdc="${esc(c)}" ${L.done ? 'checked' : ''}> 수업함</label></div>
      </div></div>`;
  }).join('');
  $$('#jd-cards textarea').forEach(growTa);
}
$('#jd-cards').addEventListener('input', e => { if (e.target.matches('textarea')) growTa(e.target); });
const JLW = {days:{}, mon:null, t:0, view:'week'};
function jdDayDoc(k){ if (k === S.jDate && S.day) return S.day; return JLW.days[k] || (JLW.days[k] = {}); }
function jdDayPut(k){ const D = jdDayDoc(k); JLW.days[k] = D; if (k === S.jDate && S.day === D) saveDay(); else queueSet(DAYPATH(k), () => Object.assign({}, D, {date:k}), false); }
/* 한 칸 기록을 고치고 저장 (진도·지난 시간까지 함께) */
function jdLogPut(k, p, c, patch){
  const D = jdDayDoc(k), jd = Object.assign({}, D.jd || {});
  const L = Object.assign({c}, jd[p] || {}, patch); L.c = c;
  if (patch.t && !L.done && k <= ymd(today())) L.done = true;
  jlMarkFromDay(c, k, L);
  jd[p] = L; D.jd = jd; jdDayPut(k);
  const prev = S.jd.last[c];
  if ((L.t || L.n) && k <= ymd(today()) && (!prev || prev.date <= k)){ S.jd.last[c] = {date:k, t:L.t || '', n:L.n || ''}; jdSave(); }
  return L;
}
function jdLogChange(e){
  const el = e.target.closest('[data-jdf]'); if (!el || !S.uid) return;
  const k = el.dataset.k || S.jDate, p = el.dataset.jdp, c = el.dataset.jdc, f = el.dataset.jdf;
  const L = jdLogPut(k, p, c, {[f]:f === 'done' ? el.checked : el.value.trim()});
  const tm = '저장했어요 ' + new Date().toTimeString().slice(0, 5); $('#jd-save').textContent = tm; $('#jl-save').textContent = tm;
  if (f === 'done') { renderJDay(); renderJLes(true); }
  else { const card = el.closest('.jd-card, tr'); if (card) card.classList.toggle('done', !!L.done); const cb = card && card.querySelector('[data-jdf="done"]'); if (cb) cb.checked = !!L.done; }
}
$('#jd-cards').addEventListener('change', jdLogChange);
$('#jd-memo').addEventListener('change', e => { if (!S.uid) return; S.day.memo = e.target.value; saveDay(); $('#jd-save').textContent = '저장했어요 ' + new Date().toTimeString().slice(0, 5); });
$('#p-jday').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#jd-cards, #jd-memo, #jd-week'))) renderJDay(); }, 0));
const jdGo = k => { blurIn('#p-jday'); setJDate(k); renderJDay(); };
$('#jd-prev').onclick = () => jdGo(ymd(addDays(fromYmd(S.jDate), JDW.view === 'week' ? -7 : -1)));
$('#jd-next').onclick = () => jdGo(ymd(addDays(fromYmd(S.jDate), JDW.view === 'week' ? 7 : 1)));
$('#jd-today').onclick = () => jdGo(ymd(today()));
$('#jd-date').addEventListener('change', e => { if (e.target.value) jdGo(e.target.value); });
$('#st-role').addEventListener('change', e => { if (!S.uid || (e.target.value === 'jd') === isJD()) return; closeDlgs(); setRole(e.target.value); });
$('#cls-ask-jd').onclick = () => setRole(isJD() ? '' : 'jd');
function setRole(to){
  if (!S.uid) return;
  S.profile.role = to; if (to) S.profile.myClass = S.profile.myClass || '';
  saveProfile(); S.clsAsk = !to && !S.profile.myClass; renderHeader(); applyRoute('me'); try { history.replaceState(null, '', '#me'); } catch (e){}
  toast(to ? '전담 모드로 바꿨어요. 나의 공간 시간표·시수 탭에 전담 시간표를 넣어 주세요.' : '담임 모드로 바꿨어요.');
}


/* ---------- 전담: 학년 · 차시 수업일지 ---------- */
const JLP = () => `data/users/${S.uid}/jdles`;
const JCP = () => `data/users/${S.uid}/jdcls`;
function jlNorm(j){ j = j || {}; if (!j.g || typeof j.g !== 'object') j.g = {}; Object.values(j.g).forEach(g => { if (!Array.isArray(g.list)) g.list = []; g.list.forEach(x => { if (!x.done || typeof x.done !== 'object') x.done = {}; }); }); return j; }
S.jl = jlNorm({}); S.jc = {c:{}};
const jlSave = () => { if (!S.uid) return; queueSet(JLP(), () => JSON.parse(JSON.stringify(Object.assign({}, S.jl, {updatedAt:Date.now()}))), false); };
const jcSave = () => { if (!S.uid) return; queueSet(JCP(), () => JSON.parse(JSON.stringify(Object.assign({}, S.jc, {updatedAt:Date.now()}))), false); };
const jdMD = k => { const d = fromYmd(k); return `${d.getMonth() + 1}/${d.getDate()}`; };
const jdGrade = c => { const m = jdLabel(c).match(/^(\d)/); return m ? m[1] : '기타'; };
function jdAllCls(){ return jdCount().cls; }
function jdGrades(){ const gs = new Set(jdAllCls().map(jdGrade)); Object.keys(S.jl.g).forEach(g => gs.add(g)); return [...gs].sort((a, b) => a.localeCompare(b, 'ko', {numeric:true})); }
const jdGradeCls = g => jdAllCls().filter(c => jdGrade(c) === g);
const jlList = g => ((S.jl.g[g] || {}).list) || [];
function jlNext(c){ return jlList(jdGrade(c)).find(x => !x.done[c]) || null; }
const jlTitle = x => `${x.u ? x.u + ' · ' : ''}${x.k || ''}${x.q ? ' · ' + x.q : ''}`;
function jlCardLine(c, L){
  const les = L.les && jlList(jdGrade(c)).find(x => x.id === L.les);
  const x = les || jlNext(c); if (!x) return jlList(jdGrade(c)).length ? '<div class="last">이 반은 넣어 둔 차시를 다 했어요.</div>' : '';
  const extra = [x.pg ? `${x.pg}쪽` : '', x.prep ? `준비물 ${x.prep}` : '', x.hw ? `과제 ${x.hw}` : ''].filter(Boolean).join(' · ');
  return `<div class="last" style="color:var(--fg)">${les ? '오늘 한 차시' : '다음 차시'} <b>${esc(jlTitle(x))}</b>${extra ? ` <span style="color:var(--muted)">· ${esc(extra)}</span>` : ''}</div>`;
}
function jlMarkFromDay(c, k, L){
  const list = jlList(jdGrade(c)); if (!list.length) return;
  if (L.done){
    let x = L.les && list.find(y => y.id === L.les);
    if (!x){ x = jlNext(c); if (!x) return; L.les = x.id; }
    x.done[c] = Object.assign({}, x.done[c] || {}, {d:(x.done[c] && x.done[c].d) || k}); if (L.n) x.done[c].n = L.n;
  } else if (L.les){ const x = list.find(y => y.id === L.les); if (x && x.done[c] && x.done[c].d === k) delete x.done[c]; delete L.les; }
  jlSave();
}
function jlCurG(sel){ const gs = jdGrades(); if (!gs.includes(sel)) sel = gs[0] || null; return sel; }
function gradeTabs(el, cur, attr){ const gs = jdGrades(); el.innerHTML = gs.length ? gs.map(g => `<button type="button" class="stab" ${attr}="${esc(g)}" ${g === cur ? 'aria-current="page"' : ''}>${/^\d$/.test(g) ? g + '학년' : esc(g)}</button>`).join('') : ''; }
function jlRow(k, p, c, L, opt){
  const nx = jlNext(c), ph = (L.done || !nx) ? '' : jlTitle(nx);
  const T = f => `<td><textarea rows="1" data-k="${k}" data-jdf="${f}" data-jdp="${p + 1}" data-jdc="${esc(c)}" placeholder="${f === 't' ? esc(ph) : ''}" aria-label="${fmtMD(k)} ${p + 1}교시 ${esc(jdLabel(c))}">${esc(L[f] || '')}</textarea></td>`;
  return `<tr class="${L.done ? 'done' : ''}">${opt.day ? `<td class="n">${opt.day}</td>` : ''}<td class="n">${p + 1}</td><td class="s"><b>${esc(jdLabel(c))}</b></td>${T('t')}${T('a')}${T('pp')}${T('n')}<td class="n"><input type="checkbox" data-k="${k}" data-jdf="done" data-jdp="${p + 1}" data-jdc="${esc(c)}" ${L.done ? 'checked' : ''} aria-label="${p + 1}교시 수업함"></td><td class="n"><button type="button" class="btn small jl-cp" data-jlcp="${k}|${p + 1}|${esc(c)}" title="이 줄 내용을 같은 학년 다른 반 빈칸에 똑같이 넣어요">똑같이</button></td></tr>`;
}
const JL_HEAD = day => `<thead><tr>${day ? '<th class="n">요일</th>' : ''}<th class="n">교시</th><th class="s">반</th><th>단원 · 차시</th><th>수업 활동</th><th>준비물 · 과제</th><th>특이사항</th><th class="n">함</th><th class="n"></th></tr></thead>`;
async function jlLoadWeek(force){
  const mon = mondayOf(S.jDate);
  if (!force && JLW.mon === mon && Date.now() - JLW.t < 60000) return;
  JLW.mon = mon; JLW.t = Date.now();
  const ks = [0, 1, 2, 3, 4].map(i => ymd(addDays(fromYmd(mon), i)));
  await Promise.all(ks.map(async k => { if (k === S.jDate || busy(DAYPATH(k))) return; try { const sn = await S.db.doc(DAYPATH(k)).get(); JLW.days[k] = sn.exists ? JSON.parse(JSON.stringify(sn.data())) : {}; } catch (e){ JLW.days[k] = JLW.days[k] || {}; } }));
}
async function renderJLes(noFetch){
  if (S.meTab !== 'jles') return;
  const wk = JLW.view === 'week', k = S.jDate;
  $('#jl-today').textContent = '이번 주'; $('#jl-prev').setAttribute('aria-label', '지난주'); $('#jl-next').setAttribute('aria-label', '다음 주');
  $('#jl-memo-wrap').hidden = wk;
  if (wk){ const m = fromYmd(mondayOf(k)), f = addDays(m, 4); $('#jl-label').textContent = `${m.getMonth() + 1}월 ${m.getDate()}일 ~ ${f.getMonth() + 1}월 ${f.getDate()}일`; }
  else $('#jl-label').textContent = fmtLong(k);
  $('#jl-date').value = k;
  if (document.activeElement && document.activeElement.closest('#jl-rows textarea, #jl-memo')) return;
  if (wk && S.db && S.uid && !noFetch){ await jlLoadWeek(false); if (S.meTab !== 'jles' || (document.activeElement && document.activeElement.closest('#jl-rows textarea'))) return; }
  const noTT = !Object.values(S.jd.base).some(a => a.some(Boolean)) && !Object.keys(S.jd.weeks).length;
  if (noTT){ $('#jl-ev').innerHTML = ''; $('#jl-rows').innerHTML = '<div class="jd-empty">먼저 <a href="#me-jtt">시간표·시수</a>에 전담 시간표를 넣어 주세요.</div>'; return; }
  if (wk){
    const mon = mondayOf(k); let h = '', any = false;
    $('#jl-ev').innerHTML = '';
    for (let i = 0; i < 5; i++){
      const dk = ymd(addDays(fromYmd(mon), i)), off = jdOff(dk), cls = jdDayClasses(dk), log = (jdDayDoc(dk).jd) || {}, ev = schoolEvents(dk);
      const lab = `${WD[fromYmd(dk).getDay()]}<br><small>${fromYmd(dk).getMonth() + 1}/${fromYmd(dk).getDate()}</small>`;
      h += `<tr class="jl-dayh ${dk === ymd(today()) ? 'today' : ''}"><td colspan="9"><b>${fmtMD(dk)}</b>${off && off !== '주말' ? ` <span class="chip school">쉬는 날 · ${esc(off)}</span>` : ''}${ev.map(t => ` <span class="chip school">${esc(t)}</span>`).join('')}${!cls.some(Boolean) && !off ? ' <span class="hint">수업 없음</span>' : ''}</td></tr>`;
      if (off) continue;
      cls.forEach((c, p) => { if (c){ any = true; h += jlRow(dk, p, c, log[p + 1] || {}, {day:lab}); } });
      h += `<tr class="jl-memo"><td colspan="9"><textarea rows="1" data-jdm="${dk}" placeholder="${fmtMD(dk)} 메모" aria-label="${fmtMD(dk)} 메모">${esc(jdDayDoc(dk).memo || '')}</textarea></td></tr>`;
    }
    $('#jl-rows').innerHTML = `<div class="tablewrap"><table class="pp-t jl-t">${JL_HEAD(true)}<tbody>${h}</tbody></table></div>`;
  } else {
    const d = S.day || {}, log = d.jd || {}, off = jdOff(k);
    $('#jl-ev').innerHTML = (off && off !== '주말' ? `<span class="chip school">쉬는 날 · ${esc(off)}</span>` : '') + schoolEvents(k).map(t => `<span class="chip school">학교 행사 · ${esc(t)}</span>`).join('');
    if (document.activeElement !== $('#jl-memo')) $('#jl-memo').value = d.memo || '';
    const cls = jdDayClasses(k);
    if (!cls.some(Boolean)){ $('#jl-rows').innerHTML = `<div class="jd-empty">${off ? `${esc(off)}이라 수업이 없어요.` : '이 날은 들어가는 수업이 없어요.'}</div>`; return; }
    const L0 = jdLunchK(k); let h = '';
    cls.forEach((c, p) => {
      if (p === L0) h += '<tr class="lunch"><td colspan="8">점심</td></tr>';
      if (!c){ h += `<tr class="none"><td class="n">${p + 1}</td><td class="s" colspan="7" style="color:var(--muted)">—</td></tr>`; return; }
      h += jlRow(k, p, c, log[p + 1] || {}, {});
    });
    $('#jl-rows').innerHTML = `<div class="tablewrap"><table class="pp-t jl-t">${JL_HEAD(false)}<tbody>${h}</tbody></table></div>`;
  }
  $$('#jl-rows textarea').forEach(growTa);
}
/* 똑같이: 같은 학년 다른 반의 빈칸에 이 줄 내용을 넣어요 (하루 보기는 그날, 주간 보기는 그 주) */
$('#jl-rows').addEventListener('click', e => {
  const b = e.target.closest('[data-jlcp]'); if (!b || !S.uid) return;
  const [k, p, c] = b.dataset.jlcp.split('|');
  const src = (jdDayDoc(k).jd || {})[p] || {};
  const pick = {t:src.t || '', a:src.a || '', pp:src.pp || ''};
  if (!pick.t && !pick.a && !pick.pp){ toast('먼저 이 줄에 내용을 적어 주세요.'); return; }
  const g = jdGrade(c), days = JLW.view === 'week' ? [0, 1, 2, 3, 4].map(i => ymd(addDays(fromYmd(mondayOf(S.jDate)), i))) : [S.jDate];
  let n = 0; const got = new Set();
  days.forEach(dk => {
    if (jdOff(dk)) return;
    jdDayClasses(dk).forEach((c2, p2) => {
      if (!c2 || c2 === c || jdGrade(c2) !== g || got.has(c2)) return;
      const L = (jdDayDoc(dk).jd || {})[p2 + 1] || {};
      const patch = {}; ['t', 'a', 'pp'].forEach(f => { if (!L[f] && pick[f]) patch[f] = pick[f]; });
      if (!Object.keys(patch).length) return;
      jdLogPut(dk, String(p2 + 1), c2, patch); n++; got.add(c2);
    });
  });
  toast(n ? `같은 학년 ${n}칸에 똑같이 넣었어요.` : '채울 빈칸이 없어요. (같은 학년 다른 반의 빈칸에만 넣어요)');
  renderJLes(true);
});
$('#jl-rows').addEventListener('input', e => { if (e.target.matches('textarea')) growTa(e.target); });
$('#jl-rows').addEventListener('change', e => { if (e.target.closest('[data-jdm]')) jdMemoChange(e); else jdLogChange(e); });
$('#jl-memo').addEventListener('change', e => { if (!S.uid) return; S.day.memo = e.target.value; saveDay(); $('#jl-save').textContent = '저장했어요 ' + new Date().toTimeString().slice(0, 5); });
$('#p-jles').addEventListener('focusout', () => setTimeout(() => { if (!(document.activeElement && document.activeElement.closest('#jl-rows, #jl-memo'))) renderJLes(true); }, 0));
const jlGo = k => { blurIn('#p-jles'); setJDate(k); renderJLes(); };
$('#jl-prev').onclick = () => jlGo(ymd(addDays(fromYmd(S.jDate), JLW.view === 'week' ? -7 : -1)));
$('#jl-next').onclick = () => jlGo(ymd(addDays(fromYmd(S.jDate), JLW.view === 'week' ? 7 : 1)));

$('#jl-today').onclick = () => jlGo(ymd(today()));
$('#jl-date').addEventListener('change', e => { if (e.target.value) jlGo(e.target.value); });
function jlParse(text, g){
  const out = []; let unit = '';
  String(text || '').replace(/\r/g, '').split('\n').forEach(line => {
    if (!line.trim()) return;
    if (line.includes('\t')){
      const c = line.split('\t').map(x => x.trim());
      if (/^(단원|단원명)$/.test(c[0]) || /^(차시|학습\s*문제|학습\s*주제)$/.test(c[1] || '') || /^학습\s*(문제|주제|목표)$/.test(c[2] || '')) return;
      if (c[0]) unit = c[0];
      if (!c[1] && !c[2]) return;
      out.push({u:unit, k:c[1] || '', q:c[2] || '', pg:c[3] || ''});
      return;
    }
    const m = line.trim().match(/^(.*?)[\s(]*(\d{1,2})\s*(차시|시간)?\)?$/);
    if (m && m[1] && +m[2] > 0 && +m[2] <= 20){ unit = m[1].trim(); for (let i = 1; i <= +m[2]; i++) out.push({u:unit, k:`${i}/${m[2]}`, q:'', pg:''}); }
    else { unit = line.trim(); out.push({u:unit, k:'1/1', q:'', pg:''}); }
  });
  return out.map((x, i) => Object.assign({id:'l' + Date.now().toString(36) + i, prep:'', hw:'', flow:'', board:'', done:{}}, x));
}
$('#jl-paste').addEventListener('input', () => { const r = jlParse($('#jl-paste').value); $('#jl-paste-info').textContent = r.length ? `${new Set(r.map(x => x.u)).size}개 단원, ${r.length}개 차시를 찾았어요.` : ''; });
$('#jl-paste-go').onclick = () => {
  if (!S.uid || !JP.g) return;
  const r = jlParse($('#jl-paste').value); if (!r.length){ toast('붙여 넣은 내용이 없어요.'); return; }
  const g = S.jl.g[JP.g] = S.jl.g[JP.g] || {list:[]}; g.list = g.list.concat(r); jlSave();
  $('#jl-paste').value = ''; $('#jl-paste-info').textContent = ''; $('#jl-add').open = false; renderJProg(); toast(`${r.length}개 차시를 넣었어요.`);
};
const JDO_IDX = {"1":{"kor":{"국정":{"1":["1kor1",126],"2":["1kor2",118]}},"math":{"국정":{"1":["1math3",57],"2":["1math4",64]}},"int":{"국정":{"1":["1int5",192],"2":["1int6",192]}}},"2":{"kor":{"국정":{"1":["2kor7",118],"2":["2kor8",117]}},"math":{"국정":{"1":["2math9",64],"2":["2math10",64]}},"int":{"국정":{"1":["2int11",192],"2":["2int12",192]}}},"3":{"sci":{"동아(장신호)":{"1":["3sci13",42],"2":["3sci14",43]},"미래엔(양일호)":{"1":["3sci15",48],"2":["3sci16",48]},"비상":{"1":["3sci17",48],"2":["3sci18",48]},"아이스크림":{"1":["3sci19",48],"2":["3sci20",48]},"지학사(권치순)":{"1":["3sci21",46],"2":["3sci22",43]},"천재(이상원)":{"1":["3sci23",48],"2":["3sci24",48]},"천재(정용재)":{"1":["3sci25",48],"2":["3sci26",48]}},"kor":{"국정":{"1":["3kor27",100],"2":["3kor28",102]}},"eth":{"국정":{"1":["3eth29",16],"2":["3eth30",16]}},"art":{"교학사(김해경)":{"1":["3art31",36],"2":["3art32",28]},"금성(김정선)":{"1":["3art33",51],"2":["3art34",16]},"동아(김정희)":{"1":["3art35",34],"2":["3art36",34]},"미래엔(류재만)":{"1":["3art37",37],"2":["3art38",31]},"비상":{"1":["3art39",34],"2":["3art40",34]},"아이스크림":{"1":["3art41",35],"2":["3art42",31]},"지학사(송미영)":{"1":["3art43",36],"2":["3art44",32]},"천재(안금희)":{"1":["3art45",34],"2":["3art46",30]}},"soc":{"YBM(남상준)":{"1":["3soc47",48],"2":["3soc48",48]},"동아(박영석)":{"1":["3soc49",45],"2":["3soc50",45]},"미래엔(전종한)":{"1":["3soc51",48],"2":["3soc52",48]},"비상":{"1":["3soc53",43],"2":["3soc54",43]},"아이스크림":{"1":["3soc55",48],"2":["3soc56",48]},"지학사(이간용)":{"1":["3soc57",45],"2":["3soc58",45]},"천재(김정인)":{"1":["3soc59",45],"2":["3soc60",45]},"천재(박기범)":{"1":["3soc61",45],"2":["3soc62",45]}},"math":{"YBM(류희찬)":{"1":["3math63",66],"2":["3math64",67]},"동아(나귀수)":{"1":["3math65",64],"2":["3math66",64]},"미래엔(장혜원)":{"1":["3math67",64],"2":["3math68",64]},"비상":{"1":["3math69",64],"2":["3math70",64]},"아이스크림":{"1":["3math71",68],"2":["3math72",68]},"지학사(강문봉)":{"1":["3math73",62],"2":["3math74",62]},"천재(박만구)":{"1":["3math75",68],"2":["3math76",68]},"천재(한대희)":{"1":["3math77",64],"2":["3math78",64]}},"eng":{"YBM(김혜리)":{"1":["3eng79",30],"2":["3eng80",28]},"YBM(최희경)":{"1":["3eng81",30],"2":["3eng82",28]},"동아(윤여범)":{"1":["3eng83",34],"2":["3eng84",31]},"미래엔(강정진)":{"1":["3eng85",32],"2":["3eng86",30]},"아이스크림":{"1":["3eng87",31],"2":["3eng88",30]},"천재(김태은)":{"1":["3eng89",30],"2":["3eng90",28]},"천재(이동환)":{"1":["3eng91",27],"2":["3eng92",27]},"천재(함순애)":{"1":["3eng93",31],"2":["3eng94",31]}},"mus":{"YBM(양소영)":{"1":["3mus95",34],"2":["3mus96",34]},"동아(최미영)":{"1":["3mus97",34],"2":["3mus98",34]},"미래엔(조성기)":{"1":["3mus99",50],"2":["3mus100",25]},"비상":{"1":["3mus101",34],"2":["3mus102",34]},"아이스크림":{"1":["3mus103",34],"2":["3mus104",34]},"지학사(허정미)":{"1":["3mus105",50],"2":["3mus106",20]},"천재(최은아)":{"1":["3mus107",35],"2":["3mus108",33]}},"pe":{"YBM(이기청)":{"1":["3pe109",76],"2":["3pe110",26]},"교학사(김방출)":{"1":["3pe111",75],"2":["3pe112",27]},"금성(이제행)":{"1":["3pe113",74],"2":["3pe114",22]},"동아(최의창)":{"1":["3pe115",82],"2":["3pe116",20]},"미래엔(안양옥)":{"1":["3pe117",80],"2":["3pe118",22]},"비상":{"1":["3pe119",82],"2":["3pe120",20]},"아이스크림":{"1":["3pe121",82],"2":["3pe122",20]},"지학사(신기철)":{"1":["3pe123",81],"2":["3pe124",21]},"천재(고문수)":{"1":["3pe125",78],"2":["3pe126",18]}}},"4":{"sci":{"동아(장신호)":{"1":["4sci127",47],"2":["4sci128",42]},"미래엔(양일호)":{"1":["4sci129",48],"2":["4sci130",48]},"비상":{"1":["4sci131",48],"2":["4sci132",48]},"아이스크림":{"1":["4sci133",48],"2":["4sci134",48]},"지학사(권치순)":{"1":["4sci135",51],"2":["4sci136",42]},"천재(이상원)":{"1":["4sci137",48],"2":["4sci138",48]},"천재(정용재)":{"1":["4sci139",48],"2":["4sci140",48]}},"kor":{"국정":{"1":["4kor141",100],"2":["4kor142",102]}},"eth":{"국정":{"1":["4eth143",16],"2":["4eth144",16]}},"art":{"교학사(김해경)":{"1":["4art145",74]},"금성(김정선)":{"1":["4art146",34],"2":["4art147",34]},"동아(김정희)":{"1":["4art148",34],"2":["4art149",34]},"미래엔(류재만)":{"1":["4art150",38],"2":["4art151",30]},"비상":{"1":["4art152",68]},"아이스크림":{"1":["4art153",35],"2":["4art154",31]},"지학사(송미영)":{"1":["4art155",34],"2":["4art156",34]},"천재(안금희)":{"1":["4art157",32],"2":["4art158",32]}},"soc":{"YBM(남상준)":{"1":["4soc159",48],"2":["4soc160",66]},"동아(박영석)":{"1":["4soc161",45],"2":["4soc162",45]},"미래엔(전종한)":{"1":["4soc163",49],"2":["4soc164",48]},"비상":{"1":["4soc165",43],"2":["4soc166",43]},"아이스크림":{"1":["4soc167",48],"2":["4soc168",48]},"지학사(이간용)":{"1":["4soc169",45],"2":["4soc170",45]},"천재(김정인)":{"1":["4soc171",45],"2":["4soc172",45]},"천재(박기범)":{"1":["4soc173",45],"2":["4soc174",45]}},"math":{"YBM(류희찬)":{"1":["4math175",66],"2":["4math176",66]},"동아(나귀수)":{"1":["4math177",64],"2":["4math178",64]},"미래엔(장혜원)":{"1":["4math179",64],"2":["4math180",64]},"비상":{"1":["4math181",64],"2":["4math182",64]},"아이스크림":{"1":["4math183",68],"2":["4math184",68]},"지학사(강문봉)":{"1":["4math185",62],"2":["4math186",62]},"천재(박만구)":{"1":["4math187",68],"2":["4math188",68]},"천재(한대희)":{"1":["4math189",64],"2":["4math190",64]}},"eng":{"YBM(김혜리)":{"1":["4eng191",30],"2":["4eng192",28]},"YBM(최희경)":{"1":["4eng193",30],"2":["4eng194",28]},"동아(윤여범)":{"1":["4eng195",34],"2":["4eng196",31]},"미래엔(강정진)":{"1":["4eng197",34],"2":["4eng198",28]},"아이스크림":{"1":["4eng199",31],"2":["4eng200",31]},"천재(김태은)":{"1":["4eng201",30],"2":["4eng202",28]},"천재(이동환)":{"1":["4eng203",27],"2":["4eng204",27]},"천재(함순애)":{"1":["4eng205",34],"2":["4eng206",27]}},"mus":{"YBM(양소영)":{"1":["4mus207",34],"2":["4mus208",34]},"동아(최미영)":{"1":["4mus209",34],"2":["4mus210",34]},"미래엔(조성기)":{"1":["4mus211",50],"2":["4mus212",25]},"비상":{"1":["4mus213",34],"2":["4mus214",34]},"아이스크림":{"1":["4mus215",34],"2":["4mus216",34]},"지학사(허정미)":{"1":["4mus217",50],"2":["4mus218",20]},"천재(최은아)":{"1":["4mus219",35],"2":["4mus220",33]}},"pe":{"YBM(이기청)":{"1":["4pe221",75],"2":["4pe222",27]},"교학사(김방출)":{"1":["4pe223",75],"2":["4pe224",27]},"금성(이제행)":{"1":["4pe225",72],"2":["4pe226",24]},"동아(최의창)":{"1":["4pe227",82],"2":["4pe228",20]},"미래엔(안양옥)":{"1":["4pe229",80],"2":["4pe230",22]},"비상":{"1":["4pe231",82],"2":["4pe232",20]},"아이스크림":{"1":["4pe233",82],"2":["4pe234",20]},"지학사(신기철)":{"1":["4pe235",81],"2":["4pe236",21]},"천재(고문수)":{"1":["4pe237",76],"2":["4pe238",20]}}},"5":{"sci":{"미래엔(양일호)":{"1":["5sci239",48],"2":["5sci240",48]},"비상(강석진)":{"1":["5sci241",48],"2":["5sci242",48]},"아이스크림":{"1":["5sci243",48],"2":["5sci244",47]},"지학사(권치순)":{"1":["5sci245",46],"2":["5sci246",44]},"천재(정용재)":{"1":["5sci247",48],"2":["5sci248",48]}},"kor":{"국정":{"1":["5kor249",102],"2":["5kor250",102]}},"eth":{"국정":{"1":["5eth251",16],"2":["5eth252",16]}},"art":{"교학사(김해경)":{"1":["5art253",34],"2":["5art254",34]},"금성(김정선)":{"1":["5art255",34],"2":["5art256",34]},"동아(김정희)":{"1":["5art257",34],"2":["5art258",34]},"미래엔(류재만)":{"1":["5art259",34],"2":["5art260",32]},"비상(이재영)":{"1":["5art261",34],"2":["5art262",34]},"아이스크림":{"1":["5art263",37],"2":["5art264",33]},"지학사(송미영)":{"1":["5art265",38],"2":["5art266",33]},"천재(안금희)":{"1":["5art267",34],"2":["5art268",34]}},"soc":{"YBM(남상준)":{"1":["5soc269",48],"2":["5soc270",48]},"동아(박영석)":{"1":["5soc271",45],"2":["5soc272",45]},"미래엔(전종한)":{"1":["5soc273",48],"2":["5soc274",48]},"비상(설규주)":{"1":["5soc275",45],"2":["5soc276",45]},"아이스크림":{"1":["5soc277",48],"2":["5soc278",48]},"지학사(이간용)":{"1":["5soc279",46],"2":["5soc280",46]},"천재(김정인)":{"1":["5soc281",45],"2":["5soc282",48]},"천재(박기범)":{"1":["5soc283",48],"2":["5soc284",48]}},"math":{"YBM(류희찬)":{"1":["5math285",60],"2":["5math286",60]},"동아(나귀수)":{"1":["5math287",64],"2":["5math288",64]},"미래엔(장혜원)":{"1":["5math289",64],"2":["5math290",64]},"비상(방정숙)":{"1":["5math291",64],"2":["5math292",64]},"아이스크림":{"1":["5math293",68],"2":["5math294",68]},"지학사(강문봉)":{"1":["5math295",62],"2":["5math296",61]},"천재(박만구)":{"1":["5math297",68],"2":["5math298",68]},"천재(한대희)":{"1":["5math299",64],"2":["5math300",64]}},"prac":{"YBM(이상원)":{"1":["5prac301",36],"2":["5prac302",28]},"교학사(최지연)":{"1":["5prac303",42],"2":["5prac304",24]},"금성(류청산)":{"1":["5prac305",40],"2":["5prac306",28]},"동아(서우석)":{"1":["5prac307",39],"2":["5prac308",25]},"미래엔(이철현)":{"1":["5prac309",32],"2":["5prac310",32]},"비상(송현순)":{"1":["5prac311",46],"2":["5prac312",18]},"아이스크림":{"1":["5prac313",42],"2":["5prac314",29]},"지학사(김차명)":{"1":["5prac315",35],"2":["5prac316",33]},"천재(이춘식)":{"1":["5prac317",32],"2":["5prac318",32]}},"eng":{"YBM(김혜리)":{"1":["5eng319",42],"2":["5eng320",42]},"YBM(최희경)":{"1":["5eng321",42],"2":["5eng322",42]},"동아(정은숙)":{"1":["5eng323",42],"2":["5eng324",42]},"미래엔(강정진)":{"1":["5eng325",42],"2":["5eng326",42]},"비상(우길주)":{"1":["5eng327",36],"2":["5eng328",36]},"아이스크림":{"1":["5eng329",41],"2":["5eng330",41]},"천재(김태은)":{"1":["5eng331",49],"2":["5eng332",39]},"천재(이동환)":{"1":["5eng333",39],"2":["5eng334",39]},"천재(함순애)":{"1":["5eng335",44],"2":["5eng336",44]}},"mus":{"YBM(양소영)":{"1":["5mus337",34],"2":["5mus338",34]},"금성(김용희)":{"1":["5mus339",34],"2":["5mus340",34]},"동아(최미영)":{"1":["5mus341",33],"2":["5mus342",33]},"미래엔(조성기)":{"1":["5mus343",50],"2":["5mus344",25]},"비상(주대창)":{"1":["5mus345",34],"2":["5mus346",34]},"아이스크림":{"1":["5mus347",34],"2":["5mus348",34]},"지학사(허정미)":{"1":["5mus349",50],"2":["5mus350",22]},"천재(최은아)":{"1":["5mus351",34],"2":["5mus352",34]}},"pe":{"YBM(이기청)":{"1":["5pe353",76],"2":["5pe354",26]},"교학사(김방출)":{"1":["5pe355",77],"2":["5pe356",25]},"금성(이제행)":{"1":["5pe357",76],"2":["5pe358",20]},"동아(최의창)":{"1":["5pe359",83],"2":["5pe360",19]},"미래엔(안양옥)":{"1":["5pe361",80],"2":["5pe362",22]},"비상(송지환)":{"1":["5pe363",81],"2":["5pe364",21]},"아이스크림":{"1":["5pe365",81],"2":["5pe366",21]},"지학사(신기철)":{"1":["5pe367",81],"2":["5pe368",21]},"천재(고문수)":{"1":["5pe369",79],"2":["5pe370",23]}}},"6":{"sci":{"미래엔(양일호)":{"1":["6sci371",82],"2":["6sci372",73]},"비상(강석진)":{"1":["6sci373",48],"2":["6sci374",48]},"아이스크림":{"1":["6sci375",70],"2":["6sci376",62]},"지학사(권치순)":{"1":["6sci377",48],"2":["6sci378",41]},"천재(정용재)":{"1":["6sci379",94],"2":["6sci380",78]}},"kor":{"국정":{"1":["6kor381",102],"2":["6kor382",102]}},"eth":{"국정":{"1":["6eth383",16],"2":["6eth384",16]}},"art":{"교학사(김해경)":{"1":["6art385",34],"2":["6art386",30]},"금성(김정선)":{"1":["6art387",52],"2":["6art388",16]},"동아(김정희)":{"1":["6art389",34],"2":["6art390",34]},"미래엔(류재만)":{"1":["6art391",34],"2":["6art392",34]},"비상(이재영)":{"1":["6art393",34],"2":["6art394",34]},"아이스크림":{"1":["6art395",37],"2":["6art396",33]},"지학사(송미영)":{"1":["6art397",36],"2":["6art398",35]},"천재(안금희)":{"1":["6art399",34],"2":["6art400",34]}},"soc":{"YBM(남상준)":{"1":["6soc401",47],"2":["6soc402",48]},"동아(박영석)":{"1":["6soc403",50],"2":["6soc404",45]},"미래엔(전종한)":{"1":["6soc405",48],"2":["6soc406",48]},"비상(설규주)":{"1":["6soc407",45],"2":["6soc408",45]},"아이스크림":{"1":["6soc409",48],"2":["6soc410",48]},"지학사(이간용)":{"1":["6soc411",52],"2":["6soc412",46]},"천재(김정인)":{"1":["6soc413",55],"2":["6soc414",55]},"천재(박기범)":{"1":["6soc415",54],"2":["6soc416",54]}},"math":{"YBM(류희찬)":{"1":["6math417",60],"2":["6math418",60]},"동아(나귀수)":{"1":["6math419",64],"2":["6math420",64]},"미래엔(장혜원)":{"1":["6math421",64],"2":["6math422",64]},"비상(방정숙)":{"1":["6math423",64],"2":["6math424",64]},"아이스크림":{"1":["6math425",68],"2":["6math426",68]},"지학사(강문봉)":{"1":["6math427",61],"2":["6math428",61]},"천재(박만구)":{"1":["6math429",68],"2":["6math430",68]},"천재(한대희)":{"1":["6math431",64],"2":["6math432",64]}},"prac":{"YBM(이상원)":{"1":["6prac433",36],"2":["6prac434",28]},"교학사(최지연)":{"1":["6prac435",34],"2":["6prac436",34]},"금성(류청산)":{"1":["6prac437",38],"2":["6prac438",30]},"동아(서우석)":{"1":["6prac439",36],"2":["6prac440",28]},"미래엔(이철현)":{"1":["6prac441",32],"2":["6prac442",32]},"비상(송현순)":{"1":["6prac443",37],"2":["6prac444",27]},"아이스크림":{"1":["6prac445",43],"2":["6prac446",28]},"지학사(김차명)":{"1":["6prac447",34],"2":["6prac448",34]},"천재(이춘식)":{"1":["6prac449",32],"2":["6prac450",32]}},"eng":{"YBM(김혜리)":{"1":["6eng451",42],"2":["6eng452",42]},"YBM(최희경)":{"1":["6eng453",42],"2":["6eng454",42]},"동아(정은숙)":{"1":["6eng455",42],"2":["6eng456",40]},"미래엔(강정진)":{"1":["6eng457",42],"2":["6eng458",42]},"비상(우길주)":{"1":["6eng459",36],"2":["6eng460",36]},"아이스크림":{"1":["6eng461",41],"2":["6eng462",41]},"천재(김태은)":{"1":["6eng463",49],"2":["6eng464",39]},"천재(이동환)":{"1":["6eng465",39],"2":["6eng466",39]},"천재(함순애)":{"1":["6eng467",44],"2":["6eng468",44]}},"mus":{"YBM(양소영)":{"1":["6mus469",34],"2":["6mus470",34]},"금성(김용희)":{"1":["6mus471",34],"2":["6mus472",34]},"동아(최미영)":{"1":["6mus473",50],"2":["6mus474",16]},"미래엔(조성기)":{"1":["6mus475",50],"2":["6mus476",24]},"비상(주대창)":{"1":["6mus477",34],"2":["6mus478",34]},"아이스크림":{"1":["6mus479",34],"2":["6mus480",34]},"지학사(허정미)":{"1":["6mus481",50],"2":["6mus482",22]},"천재(최은아)":{"1":["6mus483",34],"2":["6mus484",34]}},"pe":{"YBM(이기청)":{"1":["6pe485",76],"2":["6pe486",21]},"교학사(김방출)":{"1":["6pe487",77],"2":["6pe488",25]},"금성(이제행)":{"1":["6pe489",76],"2":["6pe490",20]},"동아(최의창)":{"1":["6pe491",82],"2":["6pe492",20]},"미래엔(안양옥)":{"1":["6pe493",80],"2":["6pe494",22]},"비상(송지환)":{"1":["6pe495",82],"2":["6pe496",20]},"아이스크림":{"1":["6pe497",81],"2":["6pe498",21]},"지학사(신기철)":{"1":["6pe499",81],"2":["6pe500",21]},"천재(고문수)":{"1":["6pe501",80],"2":["6pe502",22]}}}};
const JDO_SRC = ['https://cdn.jsdelivr.net/gh/alltangerines-lab/yusun1@670f8a5b7b1ff5b2d2d74ac09078f59f0847aa27/jindo/', 'https://fastly.jsdelivr.net/gh/alltangerines-lab/yusun1@670f8a5b7b1ff5b2d2d74ac09078f59f0847aa27/jindo/', 'https://gcore.jsdelivr.net/gh/alltangerines-lab/yusun1@670f8a5b7b1ff5b2d2d74ac09078f59f0847aa27/jindo/'];
const JDO_CACHE = {}, JDO_WAIT = {};
window.__jdo = (id, rows) => { JDO_CACHE[id] = rows; (JDO_WAIT[id] || []).forEach(f => f(rows)); delete JDO_WAIT[id]; };
function jdoLoad(id){
  if (JDO_CACHE[id]) return Promise.resolve(JDO_CACHE[id]);
  return new Promise((ok, no) => {
    (JDO_WAIT[id] = JDO_WAIT[id] || []).push(ok);
    if (JDO_WAIT[id].length > 1) return;
    let i = 0;
    const tryOne = () => {
      if (i >= JDO_SRC.length){ delete JDO_WAIT[id]; no(new Error('load')); return; }
      const s = document.createElement('script'); s.src = JDO_SRC[i++] + id + '.js'; s.async = true;
      s.onerror = () => { s.remove(); tryOne(); }; s.onload = () => { s.remove(); if (!JDO_CACHE[id]) tryOne(); };
      document.head.appendChild(s);
    };
    tryOne();
  });
}
const JPK = {};
function jdoSubjGuess(){ const t = (S.jd && S.jd.subject) || ''; const f = SUBJ.find(x => t.includes(x[1])); return f ? f[0] : ''; }
function renderJdoPick(){
  const box = $('#jdo-pick'); if (!box) return;
  const g = JP.g, lib = JDO_IDX[g];
  if (!lib){ box.innerHTML = `<span class="hint">${esc(g || '')}학년 교과서 진도표는 아직 없어요. 아래에 붙여 넣어 주세요.</span>`; return; }
  const pick = Object.assign({}, (S.jl.pick || {})[g] || {}, JPK[g] || {});
  const subs = SUBJ.filter(x => lib[x[0]]).map(x => x[0]);
  let s = subs.includes(pick.s) ? pick.s : (subs.includes(jdoSubjGuess()) ? jdoSubjGuess() : subs[0]);
  const pubs = Object.keys(lib[s] || {}).sort((a, b) => (a.includes('예전') - b.includes('예전')) || a.localeCompare(b, 'ko'));
  const p = pubs.includes(pick.p) ? pick.p : pubs[0];
  const sems = Object.keys((lib[s] || {})[p] || {}).sort();
  const m = sems.includes(pick.m) ? pick.m : (sems.includes(curSem()) ? curSem() : sems[0]);
  JPK[g] = {s, p, m};
  const hit = (((lib[s] || {})[p] || {})[m]) || null, has = jlList(g).length;
  const opt = (arr, v, lab) => arr.map(x => `<option value="${esc(x)}" ${x === v ? 'selected' : ''}>${esc(lab ? lab(x) : x)}</option>`).join('');
  box.innerHTML = `<select data-jdo="s" aria-label="과목">${opt(subs, s, subjName)}</select>`
    + `<select data-jdo="p" aria-label="출판사">${opt(pubs, p)}</select>`
    + `<select data-jdo="m" aria-label="학기">${opt(sems, m, x => x + '학기')}</select>`
    + `<span class="hint grow">${hit ? `${hit[1]}차시` : ''}</span>`
    + (has ? `<button type="button" class="btn small" data-jdo-go="add">뒤에 이어 넣기</button><button type="button" class="btn primary small" data-jdo-go="rep">이걸로 바꾸기</button>` : `<button type="button" class="btn primary small" data-jdo-go="rep">${esc(g)}학년에 넣기</button>`);
}
$('#jdo-pick').addEventListener('change', e => { const el = e.target.closest('[data-jdo]'); if (!el) return; const g = JP.g; JPK[g] = Object.assign({}, JPK[g], {[el.dataset.jdo]:el.value}); if (el.dataset.jdo === 's') { delete JPK[g].p; } renderJdoPick(); });
$('#jdo-pick').addEventListener('click', async e => {
  const b = e.target.closest('[data-jdo-go]'); if (!b || !S.uid || !JP.g) return;
  const g = JP.g, k = JPK[g] || {}, hit = ((((JDO_IDX[g] || {})[k.s] || {})[k.p] || {})[k.m]); if (!hit) return;
  const rep = b.dataset.jdoGo === 'rep', old = jlList(g);
  if (rep && old.some(x => Object.keys(x.done || {}).length) && !twoStep(b, '한 날짜 기록까지 지워져요. 바꿀까요?')) return;
  b.disabled = true; const lab = b.textContent; b.textContent = '불러오는 중…';
  let rows;
  try { rows = await jdoLoad(hit[0]); } catch (err) { b.disabled = false; b.textContent = lab; toast('진도표를 불러오지 못했어요. 인터넷 연결을 확인하고 다시 눌러 주세요.'); return; }
  const t = Date.now().toString(36);
  const items = rows.map((r, i) => ({id:'l' + t + i, u:r[0] || '', k:r[1] || '', q:r[2] || '', pg:r[3] || '', prep:'', hw:'', flow:'', board:'', done:{}}));
  const G = S.jl.g[g] = S.jl.g[g] || {list:[]};
  G.list = rep ? items : G.list.concat(items);
  S.jl.pick = S.jl.pick || {}; S.jl.pick[g] = {s:k.s, p:k.p, m:k.m};
  jlSave(); $('#jl-add').open = false; renderJProg();
  toast(`${subjName(k.s)} ${k.p} ${k.m}학기 ${items.length}차시를 ${rep ? '넣었어요' : '뒤에 이어 넣었어요'}.`);
});
$('#jl-clear').onclick = e => { if (!S.uid || !JP.g || !jlList(JP.g).length) return; if (!twoStep(e.currentTarget, `${JP.g}학년 차시 목록을 다 지울까요?`)) return; delete S.jl.g[JP.g]; jlSave(); renderJProg(); };

/* ---------- 전담: 진도표 ---------- */
const JP = {g:null, v:'les', month:null};
function renderJProg(){
  if (S.meTab !== 'jprog') return;
  JP.g = jlCurG(JP.g); gradeTabs($('#jp-grades'), JP.g, 'data-jpg');
  $$('#jp-view button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === JP.v));
  $('#jp-les').hidden = JP.v !== 'les'; $('#jp-cal').hidden = JP.v !== 'cal';
  $('#jp-grades').style.visibility = JP.v === 'cal' ? 'hidden' : '';
  if (JP.v === 'cal') return renderJProgCal();
  $('#jl-add').hidden = !JP.g;
  renderJdoPick();
  if (!JP.g){ $('#jp-table').innerHTML = '<div class="jd-empty">먼저 <a href="#me-jtt">시간표·시수</a>에 전담 시간표를 넣어 주세요.</div>'; return; }
  const list = jlList(JP.g), cls = jdGradeCls(JP.g);
  if (!list.length){ $('#jp-table').innerHTML = `<div class="jd-empty">${JP.g}학년 차시 목록이 아직 없어요. 위에서 <b>교과서 진도표</b>를 고르면 반별 진도표가 바로 만들어져요.</div>`; $('#jl-add').open = true; return; }
  const nexts = {}; cls.forEach(c => { const n = jlNext(c); if (n) nexts[c] = n.id; });
  const cnt = c => list.filter(x => x.done[c]).length;
  let h = `<table class="jp-t"><thead><tr><th>단원</th><th>차시</th><th>학습 문제</th>${cls.map(c => `<th>${esc(jdLabel(c))}<br><small>${cnt(c)}/${list.length}</small></th>`).join('')}</tr></thead><tbody>`;
  let pu = null;
  list.forEach(x => {
    h += `<tr><td class="u">${x.u !== pu ? esc(x.u || '') : ''}</td><td>${esc(x.k || '')}</td><td class="q" title="${esc(x.q || '')}">${esc(x.q || '')}</td>${cls.map(c => { const d = x.done[c]; return `<td class="c ${d ? 'on' : ''} ${nexts[c] === x.id ? 'next' : ''}" data-jpc="${x.id}" data-c="${esc(c)}" title="${d && d.n ? esc(d.n) : ''}">${d ? `${fromYmd(d.d).getMonth() + 1}/${fromYmd(d.d).getDate()}` : ''}</td>`; }).join('')}</tr>`;
    pu = x.u;
  });
  $('#jp-table').innerHTML = h + '</tbody></table>';
}
function renderJProgCal(){
  const t = today(); if (!JP.month) JP.month = new Date(t.getFullYear(), t.getMonth(), 1);
  const m = JP.month, y = m.getFullYear(), mo = m.getMonth();
  $('#jpc-label').textContent = `${y}년 ${mo + 1}월`;
  const by = {};
  Object.entries(S.jl.g).forEach(([g, o]) => (o.list || []).forEach(x => Object.entries(x.done || {}).forEach(([c, d]) => { (by[d.d] = by[d.d] || []).push({c, x}); })));
  let h = [1, 2, 3, 4, 5].map(w => `<div class="h">${WD[w]}</div>`).join('');
  let d = fromYmd(mondayOf(ymd(m))); const tk = ymd(t);
  for (let i = 0; i < 6 && (i === 0 || d.getMonth() === mo); i++){
    for (let w = 0; w < 5; w++){
      const k = ymd(addDays(d, w)), dd = addDays(d, w), off = jdOff(k);
      const es = (by[k] || []).sort((a, b) => a.c.localeCompare(b.c, 'ko', {numeric:true}));
      h += `<div class="d ${dd.getMonth() !== mo ? 'out' : ''} ${k === tk ? 'today' : ''}"><div class="n">${dd.getDate()}${off && off !== '주말' ? ` <span style="color:var(--holiday)">${esc(off)}</span>` : ''}</div>${es.map(e => `<div class="e"><b>${esc(jdLabel(e.c))}</b> ${esc(e.x.k || '')} ${esc((e.x.q || e.x.u || '').slice(0, 18))}</div>`).join('')}</div>`;
    }
    d = addDays(d, 7);
  }
  $('#jpc-grid').innerHTML = h;
}
$('#jp-grades').addEventListener('click', e => { const b = e.target.closest('[data-jpg]'); if (!b) return; JP.g = b.dataset.jpg; renderJProg(); });
$('#jp-view').addEventListener('click', e => { const b = e.target.closest('[data-v]'); if (!b) return; JP.v = b.dataset.v; renderJProg(); });
$('#jpc-prev').onclick = () => { JP.month = new Date(JP.month.getFullYear(), JP.month.getMonth() - 1, 1); renderJProgCal(); };
$('#jpc-next').onclick = () => { JP.month = new Date(JP.month.getFullYear(), JP.month.getMonth() + 1, 1); renderJProgCal(); };
$('#jpc-now').onclick = () => { JP.month = null; renderJProgCal(); };
$('#jp-table').addEventListener('click', e => {
  const td = e.target.closest('[data-jpc]'); if (!td || !S.uid) return;
  const x = jlList(JP.g).find(y => y.id === td.dataset.jpc); if (!x) return;
  const c = td.dataset.c; if (x.done[c]) delete x.done[c]; else x.done[c] = {d:ymd(today())};
  jlSave(); renderJProg();
});

/* ---------- 전담: 반별 명렬표 · 누가기록 ---------- */
const JC = {c:null, paste:false, sel:new Set()};
/* 칸마다 고를 말: 기본은 O X △, "말로" 칸은 선생님이 정한 말 (예: 잘함, 보통, 노력) */
const jcMarks = cl => Array.isArray(cl.m) && cl.m.length ? cl.m : ['O', 'X', '△'];
const jcCls = v => v === 'O' ? 'O' : v === 'X' ? 'X' : v === '△' ? 'T' : v ? 'W' : '';
function jcData(c){ const o = S.jc.c[c] = S.jc.c[c] || {}; if (!Array.isArray(o.st)) o.st = []; if (!Array.isArray(o.cols)) o.cols = []; if (!o.v) o.v = {}; if (!Array.isArray(o.notes)) o.notes = []; return o; }
const JC_CYCLE = ['', 'O', 'X', '△'];
function renderJCls(){
  if (S.meTab !== 'jcls') return;
  const cls = jdAllCls().concat(Object.keys(S.jc.c).filter(c => !jdAllCls().includes(c)));
  if (!cls.includes(JC.c)) JC.c = cls[0] || null;
  $('#jc-tabs').innerHTML = cls.map(c => `<button type="button" class="stab" data-jcc="${esc(c)}" ${c === JC.c ? 'aria-current="page"' : ''}>${esc(jdLabel(c))}</button>`).join('');
  if (!JC.c){ $('#jc-main').innerHTML = '<div class="jd-empty">먼저 <a href="#me-jtt">시간표·시수</a>에 전담 시간표를 넣어 주세요. 시간표에 나온 반마다 명렬표가 생겨요.</div>'; return; }
  const o = jcData(JC.c), st = o.st;
  const ae = document.activeElement;
  let h = `<section class="jt-sec"><div class="row" style="flex-wrap:wrap;gap:8px 14px"><b style="font-size:16px">${esc(jdLabel(JC.c))}</b>
    <label class="row" for="jc-teacher" style="gap:6px">담임 <input id="jc-teacher" value="${esc(o.teacher || '')}" placeholder="선생님 이름" style="width:120px"></label>
    <span class="hint">학생 ${st.length}명</span><span class="grow"></span><button type="button" class="btn small" id="jc-paste-open">${st.length ? '명단 다시 붙여 넣기' : '명단 붙여 넣기'}</button></div>
    <div id="jc-paste" ${JC.paste || !st.length ? '' : 'hidden'} style="margin-top:8px"><p class="hint" style="margin:0 0 4px">한 줄에 한 명씩 붙여 넣어요. "번호[탭]이름"이나 이름만 있어도 돼요. 담임 선생님께 받은 명단을 그대로 복사해 오면 돼요.</p>
    <textarea id="jc-paste-txt" rows="4" placeholder="1	김가나&#10;2	이다라"></textarea><div class="row" style="margin-top:6px"><span class="grow"></span><button type="button" class="btn primary" id="jc-paste-go">명단 넣기</button></div></div></section>`;
  if (st.length){
    h += `<section class="jt-sec"><div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:8px"><b>체크 · 평가</b><span class="hint">칸을 누를 때마다 다음 말로 바뀌어요 (O → X → △ → 빈칸). 왼쪽 네모로 학생을 고르고 칸 제목 아래 "한꺼번에"를 쓰면 고른 학생(안 고르면 모두)에게 한 번에 넣어요.</span><span class="grow"></span>
      <input id="jc-col-name" placeholder="새 칸 이름 (예: 과제 1, 줄넘기 평가)" style="width:220px"><select id="jc-col-type" style="width:auto"><option value="chk">체크 (O X △)</option><option value="word">말로 고르기</option><option value="txt">글·점수 (직접 쓰기)</option></select><input id="jc-col-words" placeholder="고를 말 (예: 잘함, 보통, 노력)" style="width:200px" hidden><button type="button" class="btn small" id="jc-col-add">칸 더하기</button></div>
      ${JC.sel.size ? `<p class="hint" style="margin:0 0 6px"><b>${JC.sel.size}명</b> 골랐어요. "한꺼번에"는 이 학생들에게만 들어가요. <button type="button" class="btn small" id="jc-sel-clear">고르기 풀기</button></p>` : ''}
      <div class="jt-wrap"><table class="jc-t"><thead><tr><th class="sel"><input type="checkbox" id="jc-sel-all" ${JC.sel.size && JC.sel.size === st.length ? 'checked' : ''} aria-label="모두 고르기"></th><th>번호</th><th>이름</th>${o.cols.map(cl => `<th>${esc(cl.name)}<small>${cl.d ? fmtMD(cl.d) : ''} <button type="button" class="x" data-jcdel="${cl.id}" aria-label="${esc(cl.name)} 칸 지우기" style="font-size:11px">×</button></small>${cl.t === 'txt' ? `<input class="jc-bulk-in" data-jcbulkt="${cl.id}" placeholder="한꺼번에 쓰기" aria-label="${esc(cl.name)} 한꺼번에 쓰기">` : `<select class="jc-bulk" data-jcbulk="${cl.id}" aria-label="${esc(cl.name)} 한꺼번에 넣기"><option value="">한꺼번에 ▾</option>${jcMarks(cl).map(m => `<option value="${esc(m)}">${esc(m)}</option>`).join('')}<option value="__clear">비우기</option></select>`}</th>`).join('')}</tr></thead><tbody>`;
    st.forEach(s0 => { h += `<tr class="${JC.sel.has(s0.no) ? 'picked' : ''}"><td class="sel"><input type="checkbox" data-jcsel="${esc(s0.no)}" ${JC.sel.has(s0.no) ? 'checked' : ''} aria-label="${esc(s0.name)} 고르기"></td><td>${esc(s0.no)}</td><td class="nm">${esc(s0.name)}</td>${o.cols.map(cl => { const v = (o.v[cl.id] || {})[s0.no] || ''; return cl.t === 'txt' ? `<td><input data-jcv="${cl.id}" data-no="${esc(s0.no)}" value="${esc(v)}" aria-label="${esc(s0.name)} ${esc(cl.name)}"></td>` : `<td><button type="button" class="ck ${jcCls(v)}" data-jck="${cl.id}" data-no="${esc(s0.no)}" aria-label="${esc(s0.name)} ${esc(cl.name)} ${v || '빈칸'}">${esc(v)}</button></td>`; }).join('')}</tr>`; });
    h += `<tr><td colspan="3" class="jc-sum">모은 수</td>${o.cols.map(cl => { if (cl.t === 'txt') return '<td></td>'; const vs = st.map(s0 => (o.v[cl.id] || {})[s0.no] || ''); return `<td class="jc-sum">${jcMarks(cl).map(m => `${esc(m)} ${vs.filter(v => v === m).length}`).join(' · ')} · 빈칸 ${vs.filter(v => !v).length}</td>`; }).join('')}</tr>`;
    h += '</tbody></table></div></section>';
    h += `<section class="jt-sec"><b>누가기록</b><form id="jc-note-form" class="row" style="flex-wrap:wrap;gap:6px;margin-top:8px"><input type="date" id="jc-note-d" value="${ymd(today())}" style="width:auto" aria-label="날짜"><select id="jc-note-no" style="width:auto" aria-label="학생"><option value="">반 전체</option>${st.map(s0 => `<option value="${esc(s0.no)}">${esc(s0.no)} ${esc(s0.name)}</option>`).join('')}</select><input id="jc-note-t" placeholder="예: 줄넘기 모둠 활동에서 친구를 잘 도와줌" style="flex:1;min-width:200px" aria-label="기록"><button type="submit" class="btn small primary">적기</button></form>
      <div class="jc-notes">${o.notes.slice().sort((a, b) => a.d < b.d ? 1 : a.d > b.d ? -1 : 0).map(n => { const s1 = st.find(s0 => s0.no === n.no); return `<div class="jc-note"><span class="dt">${fmtMD(n.d)}</span><span class="who">${s1 ? esc(s1.no + ' ' + s1.name) : '반 전체'}</span><span class="tx">${esc(n.t)}</span><button type="button" class="x" data-jcnd="${n.id}" aria-label="지우기">×</button></div>`; }).join('') || '<p class="hint" style="margin:4px 0 0">아직 기록이 없어요.</p>'}</div></section>`;
  }
  $('#jc-main').innerHTML = h;
}
$('#jc-tabs').addEventListener('click', e => { const b = e.target.closest('[data-jcc]'); if (!b) return; JC.c = b.dataset.jcc; JC.paste = false; JC.sel.clear(); renderJCls(); });
$('#jc-main').addEventListener('click', e => {
  if (!S.uid || !JC.c) return; const o = jcData(JC.c);
  if (e.target.id === 'jc-paste-open'){ JC.paste = true; renderJCls(); $('#jc-paste-txt').focus(); return; }
  if (e.target.id === 'jc-paste-go'){
    const rows = $('#jc-paste-txt').value.replace(/\r/g, '').split('\n').map(l => l.split('\t').map(x => x.trim()).filter(Boolean)).filter(r => r.length);
    let auto = 0; const st = [];
    rows.forEach(r => { let no, name; if (r.length >= 2 && /^\d+$/.test(r[0])){ no = r[0]; name = r[1]; } else { const m = r[0].match(/^(\d+)[.\s]+(.+)$/); if (m){ no = m[1]; name = m[2]; } else { no = String(++auto); name = r[0]; } } if (/^\d+$/.test(no)) auto = Math.max(auto, +no); if (name && !/^(이름|성명|번호)$/.test(name)) st.push({no, name:name.slice(0, 20)}); });
    if (!st.length){ toast('명단을 찾지 못했어요.'); return; }
    o.st = st; JC.paste = false; jcSave(); renderJCls(); toast(`${st.length}명을 넣었어요.`); return;
  }
  if (e.target.id === 'jc-col-add'){
    const name = $('#jc-col-name').value.trim(); if (!name){ $('#jc-col-name').focus(); return; }
    const ty = $('#jc-col-type').value, col = {id:'c' + Date.now().toString(36), name:name.slice(0, 20), t:ty === 'txt' ? 'txt' : 'chk', d:ymd(today())};
    if (ty === 'word'){ const ws = $('#jc-col-words').value.split(/[,，、\/·]+/).map(x => x.trim()).filter(Boolean).slice(0, 8).map(x => x.slice(0, 8)); if (!ws.length){ toast('고를 말을 쉼표로 적어 주세요. 예: 잘함, 보통, 노력'); $('#jc-col-words').focus(); return; } col.m = ws; }
    o.cols.push(col); jcSave(); renderJCls(); return;
  }
  if (e.target.id === 'jc-sel-clear'){ JC.sel.clear(); renderJCls(); return; }
  const ck = e.target.closest('[data-jck]');
  if (ck){ const cl = o.cols.find(c => c.id === ck.dataset.jck) || {}, cyc = [''].concat(jcMarks(cl)); const m = o.v[ck.dataset.jck] = o.v[ck.dataset.jck] || {}; const v = cyc[(cyc.indexOf(m[ck.dataset.no] || '') + 1) % cyc.length]; if (v) m[ck.dataset.no] = v; else delete m[ck.dataset.no]; jcSave(); renderJCls(); return; }
  const cd = e.target.closest('[data-jcdel]');
  if (cd){ if (!twoStep(cd, '지울까요?')) return; o.cols = o.cols.filter(c => c.id !== cd.dataset.jcdel); delete o.v[cd.dataset.jcdel]; jcSave(); renderJCls(); return; }
  const nd = e.target.closest('[data-jcnd]');
  if (nd){ if (!twoStep(nd, '지울까요?')) return; o.notes = o.notes.filter(n => n.id !== nd.dataset.jcnd); jcSave(); renderJCls(); }
});
$('#jc-main').addEventListener('change', e => {
  if (!S.uid || !JC.c) return; const o = jcData(JC.c);
  if (e.target.id === 'jc-teacher'){ o.teacher = e.target.value.trim().slice(0, 20); jcSave(); return; }
  if (e.target.id === 'jc-col-type'){ $('#jc-col-words').hidden = e.target.value !== 'word'; if (e.target.value === 'word') $('#jc-col-words').focus(); return; }
  if (e.target.id === 'jc-sel-all'){ if (e.target.checked) o.st.forEach(s0 => JC.sel.add(s0.no)); else JC.sel.clear(); renderJCls(); return; }
  if (e.target.matches('[data-jcsel]')){ e.target.checked ? JC.sel.add(e.target.dataset.jcsel) : JC.sel.delete(e.target.dataset.jcsel); renderJCls(); return; }
  /* 한꺼번에: 고른 학생(없으면 모두)에게 같은 말·글 */
  const bk = e.target.closest('[data-jcbulk], [data-jcbulkt]');
  if (bk){
    const cid = bk.dataset.jcbulk || bk.dataset.jcbulkt, val = bk.dataset.jcbulk ? bk.value : bk.value.trim().slice(0, 40); if (!val && bk.dataset.jcbulk) return;
    const who = JC.sel.size ? o.st.filter(s0 => JC.sel.has(s0.no)) : o.st, m = o.v[cid] = o.v[cid] || {};
    who.forEach(s0 => { if (val === '__clear' || !val) delete m[s0.no]; else m[s0.no] = val; });
    jcSave(); toast(`${JC.sel.size ? who.length + '명' : '모두'}에게 ${val === '__clear' || !val ? '비웠어요' : `"${val}"을(를) 넣었어요`}.`); renderJCls(); return;
  }
  const v = e.target.closest('[data-jcv]'); if (v){ const m = o.v[v.dataset.jcv] = o.v[v.dataset.jcv] || {}; const t = v.value.trim(); if (t) m[v.dataset.no] = t.slice(0, 40); else delete m[v.dataset.no]; jcSave(); }
});
$('#jc-main').addEventListener('submit', e => {
  if (e.target.id !== 'jc-note-form') return; e.preventDefault(); if (!S.uid || !JC.c) return;
  const t = $('#jc-note-t').value.trim(); if (!t){ $('#jc-note-t').focus(); return; }
  const o = jcData(JC.c); o.notes.push({id:'n' + Date.now().toString(36), d:$('#jc-note-d').value || ymd(today()), no:$('#jc-note-no').value, t:t.slice(0, 300)});
  jcSave(); renderJCls(); $('#jc-note-t').focus();
});
$('#jc-main').addEventListener('focusout', () => setTimeout(() => { const a = document.activeElement; if (!(a && a.closest('#jc-main'))) renderJCls(); }, 0));


/* ---------- 학년 참고사항 (글·표·사진) ---------- */
const GM_TAGS = new Set(['B', 'STRONG', 'I', 'EM', 'U', 'BR', 'P', 'DIV', 'SPAN', 'TABLE', 'THEAD', 'TBODY', 'TR', 'TD', 'TH', 'UL', 'OL', 'LI', 'H3', 'H4', 'COLGROUP', 'COL']);
const GM_CSS = ['background-color', 'color', 'font-weight', 'text-align', 'font-style', 'text-decoration'];
function cleanHtml(html){
  const doc = new DOMParser().parseFromString(`<div>${html || ''}</div>`, 'text/html');
  const walk = node => {
    [...node.childNodes].forEach(ch => {
      if (ch.nodeType === 3) return;
      if (ch.nodeType !== 1){ ch.remove(); return; }
      if (/^(SCRIPT|STYLE|META|LINK|TITLE|IFRAME|OBJECT|EMBED|SVG|MATH|TEMPLATE|NOSCRIPT)$/.test(ch.tagName)){ ch.remove(); return; }
      walk(ch);
      if (!GM_TAGS.has(ch.tagName)){ ch.replaceWith(...ch.childNodes); return; }
      const keep = {};
      if ((ch.tagName === 'TD' || ch.tagName === 'TH')){ ['colspan', 'rowspan'].forEach(a => { const v = ch.getAttribute(a); if (v && /^\d{1,2}$/.test(v)) keep[a] = v; }); }
      const st = ch.getAttribute('style') || '';
      const css = st.split(';').map(x => x.split(':')).filter(([p, v]) => p && v && GM_CSS.includes(p.trim().toLowerCase()) && /^[#a-z0-9(),.\s%-]+$/i.test(v.trim())).map(([p, v]) => `${p.trim().toLowerCase()}:${v.trim()}`).join(';');
      [...ch.attributes].forEach(a => ch.removeAttribute(a.name));
      Object.entries(keep).forEach(([a, v]) => ch.setAttribute(a, v));
      if (css) ch.setAttribute('style', css);
    });
  };
  const root = doc.body.firstChild; walk(root);
  return root.innerHTML;
}
function renderGMemo(){
  const ed = $('#gm-edit'); if (!ed) return;
  const m = S.gmemo || {};
  ed.contentEditable = S.canWrite ? 'true' : 'false';
  if (document.activeElement !== ed && !S.gmDirty) ed.innerHTML = cleanHtml(m.html || '');
  ed.classList.toggle('empty', !ed.textContent.trim() && !ed.querySelector('table'));
  $('#gm-thumbs').innerHTML = thumbsHtml(m.imgs || [], S.canWrite ? 'gmemo' : '');
}
async function saveGMemo(){
  if (!S.gmDirty || !S.canWrite || !S.db) return;
  const html = cleanHtml($('#gm-edit').innerHTML);
  S.gmDirty = false;
  try { await S.db.doc('grade/memo').set(Object.assign({}, S.gmemo || {}, {html, updatedAt:Date.now(), updatedBy:S.uid})); toast('학년 참고사항을 저장했어요.'); }
  catch (e){ S.gmDirty = true; wErr(e, true); }
}
$('#gm-edit').addEventListener('input', () => { S.gmDirty = true; $('#gm-edit').classList.remove('empty'); });
$('#gm-edit').addEventListener('blur', () => { saveGMemo(); });
$('#gm-edit').addEventListener('paste', e => {
  const cd = e.clipboardData; if (!cd) return;
  const html = cd.getData('text/html'), text = cd.getData('text/plain');
  if ([...(cd.files || [])].length && !text) return; // 사진은 아래 사진 칸으로
  e.preventDefault();
  let ins;
  if (html && /<table/i.test(html)) ins = cleanHtml(html.replace(/[\s\S]*?(<table[\s\S]*<\/table>)[\s\S]*/i, '$1'));
  else if (text && /\t/.test(text)) ins = '<table><tbody>' + pasteRows(text).map(r => '<tr>' + r.map(c => `<td>${esc(c)}</td>`).join('') + '</tr>').join('') + '</tbody></table>';
  else ins = esc(text || '').replace(/\n/g, '<br>');
  document.execCommand('insertHTML', false, ins + (/<table/.test(ins) ? '<p><br></p>' : ''));
  S.gmDirty = true;
});


/* ---------- 상담 방법 ---------- */
function cnsWay(t){ t = String(t || ''); if (/방문|대면|면담|내교|만나/.test(t)) return '대면'; if (/전화|통화|콜/.test(t)) return '전화'; if (/문자|하이톡|알림장|메시지|메세지|카톡|e알리미|이알리미|클래스팅/.test(t)) return '문자'; return ''; }

/* ---------- 할 일 분류 ---------- */
const TD_AREAS = ['학급', '학년', '학교', '업무', '연수', '개인'];
const areaOf = p => (p.tags || []).map(t => t.replace(/\s/g, '')).find(t => TD_AREAS.includes(t)) || null;
$('#cns-way').addEventListener('click', e => { const b = e.target.closest('[data-w]'); if (!b) return; S.cnsW = b.dataset.w; renderCns(); });
$('#td-area').addEventListener('click', e => { const b = e.target.closest('[data-area]'); if (!b) return; S.tdArea = b.dataset.area; renderTodo(); });

/* ---------- 공지 종류 ---------- */
const NK = ['공지', '동학년협의', '부장회의 전달', '교직원회의', '전학공', '위원회', '연수', '기타'];
function guessNk(t){ t = String(t || ''); if (/부장/.test(t)) return '부장회의 전달'; if (/전학공|전문적\s*학습/.test(t)) return '전학공'; if (/위원회|학운위|학성위|선도/.test(t)) return '위원회'; if (/연수/.test(t)) return '연수'; if (/교직원|월례|전직원/.test(t)) return '교직원회의'; if (/학년\s*(협의|회의)|동학년|협의/.test(t)) return '동학년협의'; return '공지'; }
const nkOf = n => NK.includes(n.kind) ? n.kind : guessNk(n.title);
$('#nk-tabs').addEventListener('click', e => { const b = e.target.closest('[data-nk]'); if (!b) return; S.nk = b.dataset.nk; renderNotices(); resolveNames(); });
$('#notices').addEventListener('change', async e => { const sl = e.target.closest('[data-nk-set]'); if (!sl) return; try { await S.db.doc('notices/' + sl.dataset.nkSet).update({kind:sl.value}); } catch (er){ wErr(er, true); } });

/* ---------- 공지 댓글 · 투표 ---------- */
function mkPoll(text, multi){
  const opts = String(text || '').split('\n').map(x => x.trim()).filter(Boolean).slice(0, 12);
  if (opts.length < 2) return null;
  return {options:opts.map((t, i) => ({id:'o' + i, text:t.slice(0, 60)})), multi:!!multi, votes:{}, closed:false, createdAt:Date.now()};
}
function pollHtml(n){
  if (S.pollEdit === n.id && !n.poll) return `<div class="poll-mk"><textarea id="pm-${n.id}" rows="3" placeholder="고를 것을 한 줄에 하나씩"></textarea><div class="row"><label class="row hint" for="pmm-${n.id}"><input type="checkbox" id="pmm-${n.id}"> 여러 개 고를 수 있게</label><span class="grow"></span><button type="button" class="btn small" data-act="poll-cancel" data-id="${n.id}">취소</button><button type="button" class="btn small primary" data-act="poll-save" data-id="${n.id}">투표 붙이기</button></div></div>`;
  const p = n.poll; if (!p || !Array.isArray(p.options)) return '';
  const votes = p.votes || {}, voters = Object.keys(votes).filter(u => Array.isArray(votes[u]) && votes[u].length);
  const mine = (votes[S.uid] || []);
  const cnt = o => voters.filter(u => votes[u].includes(o.id));
  const max = Math.max(1, ...p.options.map(o => cnt(o).length));
  const can = S.canWrite && !p.closed;
  return `<div class="poll ${p.closed ? 'closed' : ''}"><div class="poll-h"><b>투표</b><span class="hint">${p.multi ? '여러 개 고를 수 있어요 · ' : ''}${voters.length}명 참여${p.closed ? ' · 마감' : ''}</span>
    ${S.canWrite && (n.createdBy === S.uid || S.isOwner) ? `<button type="button" class="btn small" data-act="poll-close" data-id="${n.id}">${p.closed ? '다시 열기' : '마감'}</button>` : ''}</div>
    ${p.options.map(o => { const who = cnt(o), on = mine.includes(o.id); return `<button type="button" class="poll-o ${on ? 'on' : ''}" data-act="vote" data-id="${n.id}" data-opt="${o.id}" ${can ? '' : 'disabled'} aria-pressed="${on}">
      <i style="width:${Math.round(who.length / max * 100)}%"></i><span class="t">${on ? '✓ ' : ''}${esc(o.text)}</span><span class="c">${who.length}</span>
      ${who.length ? `<span class="who">${who.map(author).join(', ')}</span>` : ''}</button>`; }).join('')}</div>`;
}
function commentsHtml(n){
  const cm = Object.entries(n.comments || {}).filter(([, c]) => c && c.text).sort((a, b) => (a[1].at || 0) - (b[1].at || 0));
  const open = (S.openCmt || new Set()).has(n.id);
  const head = `<button type="button" class="linkbtn cm-toggle" data-act="cm-toggle" data-id="${n.id}">댓글 ${cm.length ? cm.length : '달기'}${open ? ' ▴' : ' ▾'}</button>`;
  if (!open) return `<div class="cm">${head}</div>`;
  return `<div class="cm open">${head}<div class="cm-list">${cm.map(([cid, c]) => `<div class="cm-i"><b>${author(c.by)}</b><span class="t">${linkify(esc(c.text))}</span><span class="mono hint">${c.at ? fmtMD(ymd(new Date(c.at))) : ''}</span>${c.by === S.uid ? `<button type="button" class="x" data-act="cm-del" data-id="${n.id}" data-cid="${cid}" aria-label="댓글 지우기">×</button>` : ''}</div>`).join('')}</div>
    ${S.canWrite ? `<div class="cm-add"><input type="text" id="cm-${n.id}" data-cm="${n.id}" placeholder="댓글 달기" autocomplete="off" aria-label="댓글"><button type="button" class="btn small primary" data-act="cm-add" data-id="${n.id}">등록</button></div>` : ''}</div>`;
}
async function noticeUpd(id, data){ try { await S.db.doc('notices/' + id).update(data); } catch (e){ wErr(e, true); } }
$('#notices').addEventListener('click', async e => {
  const b = e.target.closest('[data-act]'); if (!b) return;
  const act = b.dataset.act, id = b.dataset.id, n = S.notices.find(x => x.id === id);
  if (!['vote', 'cm-toggle', 'cm-add', 'cm-del', 'poll-open', 'poll-cancel', 'poll-save', 'poll-close'].includes(act)) return;
  e.stopPropagation();
  if (act === 'cm-toggle'){ S.openCmt = S.openCmt || new Set(); S.openCmt.has(id) ? S.openCmt.delete(id) : S.openCmt.add(id); renderNotices(); resolveNames(); if (S.openCmt.has(id)){ const i = $('#cm-' + id); if (i) i.focus(); } return; }
  if (!S.canWrite || !n){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  if (act === 'vote'){
    const p = n.poll; if (!p || p.closed) return;
    let mine = ((p.votes || {})[S.uid] || []).slice();
    const o = b.dataset.opt;
    mine = mine.includes(o) ? mine.filter(x => x !== o) : (p.multi ? mine.concat(o) : [o]);
    await noticeUpd(id, {poll:{votes:{[S.uid]:mine}}});
  } else if (act === 'cm-add'){
    const inp = $('#cm-' + id), t = inp.value.trim(); if (!t) return;
    inp.value = ''; inp.blur();
    await noticeUpd(id, {comments:{['c' + Date.now().toString(36) + Math.random().toString(36).slice(2, 5)]:{by:S.uid, text:t.slice(0, 500), at:Date.now()}}});
  } else if (act === 'cm-del'){
    if (!twoStep(b, '지울까요?')) return;
    await noticeUpd(id, {comments:{[b.dataset.cid]:null}});
  } else if (act === 'poll-open'){ S.pollEdit = id; renderNotices(); const t = $('#pm-' + id); if (t) t.focus(); }
  else if (act === 'poll-cancel'){ S.pollEdit = null; renderNotices(); }
  else if (act === 'poll-save'){
    const p = mkPoll($('#pm-' + id).value, $('#pmm-' + id).checked);
    if (!p){ toast('고를 것을 두 줄 이상 적어 주세요.'); return; }
    S.pollEdit = null; document.activeElement.blur(); await noticeUpd(id, {poll:p});
  } else if (act === 'poll-close'){ await noticeUpd(id, {poll:{closed:!(n.poll && n.poll.closed)}}); }
});
$('#notices').addEventListener('keydown', e => { const i = e.target.closest('[data-cm]'); if (i && e.key === 'Enter' && !e.isComposing){ e.preventDefault(); const b = i.parentElement.querySelector('[data-act="cm-add"]'); if (b) b.click(); } });
$('#notices').addEventListener('focusout', () => setTimeout(() => { if (S.noticeLater && !($('#notices').contains(document.activeElement) && document.activeElement.matches('input, textarea'))){ renderNotices(); resolveNames(); } }, 0));


/* ---------- 나의 공간 한마디 ---------- */
function renderMotto(){ const el = $('#me-motto'); if (!el || document.activeElement === el) return; el.textContent = S.profile.motto || ''; el.classList.toggle('empty', !S.profile.motto); }
$('#me-motto').addEventListener('keydown', e => { if (e.key === 'Enter'){ e.preventDefault(); e.target.blur(); } });
$('#me-motto').addEventListener('paste', e => { e.preventDefault(); const t = (e.clipboardData.getData('text/plain') || '').replace(/\s+/g, ' '); document.execCommand('insertText', false, t); });
$('#me-motto').addEventListener('blur', e => {
  if (!S.uid) return;
  const v = e.target.textContent.replace(/\s+/g, ' ').trim().slice(0, 120);
  if (v === (S.profile.motto || '')) { renderMotto(); return; }
  S.profile.motto = v; saveProfile(); renderMotto();
});

/* ================= 운영자료 ================= */
const OPS_CATS = ['학교 안내', '복무·결재', '문서 양식', '업무', '연수', '안전', '기타'];
const FILE_MAX = 3 * 1024 * 1024, PART = 200000;
const fmtSize = n => n >= 1048576 ? (n / 1048576).toFixed(1) + 'MB' : Math.max(1, Math.round(n / 1024)) + 'KB';
/* 글 속 주소(https://…, www.…)를 누를 수 있는 링크로 바꿔요. esc()를 거친 글에 써요. */
function linkify(h){
  return String(h || '').replace(/(^|[\s(（\[「『>])((?:https?:\/\/|www\.)[^\s<]+?)(?=[.,;:!?)\]」』'"]*(?:\s|<|$))/gi, (all, pre, u) => {
    const href = /^www\./i.test(u) ? 'https://' + u : u;
    return `${pre}<a class="autolink" href="${href}" target="_blank" rel="noopener noreferrer">${u}</a>`;
  });
}
document.addEventListener('click', e => { if (e.target.closest && e.target.closest('a.autolink')) e.stopPropagation(); }, true);
function bodyHtml(t){
  return esc(t || '').split('\n').map(l => {
    l = linkify(l);
    const m = l.match(/^\s*[-*]\s*\[( |x|X)\]\s*(.*)$/);
    if (m) return `<span class="ck-line"><span class="ckb">${m[1].trim() ? '☑' : '☐'}</span>${m[2]}</span>`;
    const b = l.match(/^\s*[-*•]\s+(.*)$/);
    if (b) return `<span class="ul-line">• ${b[1]}</span>`;
    return l ? `<span class="p-line">${l}</span>` : '<span class="sp-line"></span>';
  }).join('');
}
/* 운영자료(학년)와 나의 공간 자료는 같은 틀로 그려요 */
const OPG = {k:'g', p:'', stage:'ops', cat:'all', edit:null, files:[], list:() => S.ops || [], can:() => S.canWrite, shared:true,
  col:() => S.db.collection('ops'), doc:id => S.db.doc('ops/' + id), fdoc:(fid, i) => S.db.doc(`opsfiles/${fid}_${i}`), on:() => S.page === 'ops' && S.space === 'grade',
  empty:'학교 운영 안내, 복무·결재 라인, 문서 양식 파일처럼 자주 찾는 자료를 올려 두세요.'};
const OPM = {k:'m', p:'m', stage:'mops', cat:'all', edit:null, files:[], list:() => S.mops || [], can:() => !!(S.uid && S.db && !S.arc), shared:false,
  col:() => S.db.doc(PROFILE()).collection('ops'), doc:id => S.db.doc(PROFILE() + '/ops/' + id), fdoc:(fid, i) => S.db.doc(`data/users/${S.uid}/of_${fid}_${i}`), on:() => S.space === 'me' && S.meTab === 'mops',
  empty:'나만 볼 자료를 모아 두세요. 학급 운영 체크리스트, 자주 여는 링크, 양식 파일, 캡처 사진 같은 것들이요.'};
const opsEl = (C, id) => $('#' + C.p + id);
function opsCats(C){ return [...new Set((C.k === 'g' ? OPS_CATS : ['학급 운영', '수업', '업무', '개인', '기타']).concat(C.list().map(o => o.cat).filter(Boolean)))]; }
function renderOps(C){
  C = C || OPG;
  if (!C.on()) return;
  const list = C.list().slice().sort((a, b) => (a.cat || '').localeCompare(b.cat || '', 'ko') || (b.updatedAt || b.createdAt || 0) - (a.updatedAt || a.createdAt || 0));
  const used = [...new Set(list.map(o => o.cat || '기타'))];
  if (C.cat !== 'all' && !used.includes(C.cat)) C.cat = 'all';
  opsEl(C, 'ops-cats').innerHTML = [['all', `전체 <small>${list.length}</small>`]].concat(used.map(c => [c, `${esc(c)} <small>${list.filter(o => (o.cat || '기타') === c).length}</small>`])).map(([k, n]) => `<button type="button" class="stab" data-ocat="${esc(k)}" ${C.cat === k ? 'aria-current="page"' : ''}>${n}</button>`).join('');
  opsEl(C, 'of-cats').innerHTML = opsCats(C).map(c => `<option value="${esc(c)}">`).join('');
  const show = C.cat === 'all' ? list : list.filter(o => (o.cat || '기타') === C.cat);
  const canEd = C.can();
  opsEl(C, 'ops-list').innerHTML = show.length ? show.map(o => {
    const ok = /^https?:\/\//i.test(o.url || '');
    const wide = (o.imgs || []).length > 0;
    return `<article class="ops-card ${wide ? 'wide' : ''}"><div class="oc-h"><span class="chip">${esc(o.cat || '기타')}</span><h3>${esc(o.title || '(제목 없음)')}</h3>
      ${canEd ? `<span class="grow"></span>${IC_E(`data-oact="edit" data-id="${o.id}"`)}${IC_X(`data-oact="del" data-id="${o.id}"`)}` : ''}</div>
      <div class="oc-scroll">
      ${o.body ? `<div class="oc-body">${bodyHtml(o.body)}</div>` : ''}
      ${ok ? `<a class="oc-link" href="${esc(o.url)}" target="_blank" rel="noopener noreferrer">${esc(o.url.replace(/^https?:\/\//, ''))}</a>` : ''}
      ${wide ? `<div class="oc-imgs">${thumbsHtml(o.imgs, '')}</div>` : ''}
      </div>
      ${(o.files || []).length ? `<div class="oc-files">${o.files.map(f => `<button type="button" class="ofile" data-oact="get" data-id="${o.id}" data-fid="${esc(f.fid)}"><span class="ico">${esc((f.name.split('.').pop() || '').slice(0, 4).toUpperCase())}</span><span class="nm">${esc(f.name)}</span><span class="sz">${fmtSize(f.size || 0)}</span></button>`).join('')}</div>` : ''}
    </article>`;
  }).join('') : `<p class="empty">${list.length ? '이 분류에 올린 자료가 없어요.' : C.empty}</p>`;
  hydrateImgs();
  if (C.k === 'g') renderPhrases();
}
function opsFormOpen(C, o){
  C.edit = o ? o.id : null;
  opsEl(C, 'ops-form').hidden = false;
  opsEl(C, 'of-title').value = o ? o.title || '' : '';
  opsEl(C, 'of-cat').value = o ? o.cat || '' : (C.cat !== 'all' ? C.cat : '');
  opsEl(C, 'of-body').value = o ? o.body || '' : '';
  opsEl(C, 'of-url').value = o ? o.url || '' : '';
  S.stage[C.stage] = o ? (o.imgs || []).slice() : []; renderStage(C.stage);
  C.files = o ? (o.files || []).map(f => Object.assign({}, f)) : [];
  renderOpsFiles(C);
  opsEl(C, 'of-save').textContent = o ? '고친 것 저장' : '저장';
  opsEl(C, 'of-title').focus();
}
function renderOpsFiles(C){
  opsEl(C, 'of-files').innerHTML = C.files.map((f, i) => `<span class="ofile small"><span class="nm">${esc(f.name)}</span><span class="sz">${f.pending ? '올릴 파일 · ' : ''}${fmtSize(f.size || 0)}</span><button type="button" class="x" data-ofrm="${i}" aria-label="파일 빼기">×</button></span>`).join('');
}
const readB64 = f => new Promise((res, rej) => { const r = new FileReader(); r.onload = () => res(String(r.result).split(',')[1] || ''); r.onerror = rej; r.readAsDataURL(f); });
/* 첨부파일: 구글 웹 앱에서는 드라이브 폴더에 올리고 기록에는 주소만 남겨요. 드라이브를 못 쓰면 예전처럼 기록 안에 나눠 넣어요. */
async function fileSave(f, scope, fdoc, prog){
  const b64 = await readB64(f), type = f.type || '';
  if (window.gasRun){
    try { if (prog) prog(`${f.name} 드라이브에 올리는 중…`); const r = await window.gasRun('fileUp', f.name, type, b64, scope); if (r && r.id) return {fid:'d' + r.id, did:r.id, name:f.name, size:f.size, type}; }
    catch (e){ console.warn('드라이브에 못 올려서 기록 안에 넣어요', e); toast('드라이브에 못 올려서 예전처럼 기록 안에 넣어요. (' + String((e && e.message) || e).replace(/^.*?:\s*/, '').slice(0, 60) + ')'); }
  }
  const fid = 'f' + rid(), n = Math.max(1, Math.ceil(b64.length / PART));
  for (let i = 0; i < n; i++){ if (prog) prog(`${f.name} 올리는 중 ${i + 1}/${n}`); await fdoc(fid, i).set({d:b64.slice(i * PART, (i + 1) * PART), i, n, by:S.uid}); }
  return {fid, name:f.name, size:f.size, type, parts:n};
}
async function fileDrop(f, fdoc){
  if (f.did){ if (window.gasRun) window.gasRun('fileDel', f.did).catch(() => {}); return; }
  for (let i = 0; i < (f.parts || 1); i++){ try { await fdoc(f.fid, i).delete(); } catch (e){} }
}
/* 드라이브 파일은 새 창에서 드라이브로 열고(거기서 내려받기), 기록 안 파일은 바로 내려받아요. */
async function fileOpen(f, fdoc, btn){
  if (f.did){ window.open('https://drive.google.com/file/d/' + encodeURIComponent(f.did) + '/view', '_blank', 'noopener'); return; }
  if (btn) btn.disabled = true; toast(`${f.name} 받는 중…`);
  try {
    let b64 = ''; for (let i = 0; i < (f.parts || 1); i++){ const sn = await fdoc(f.fid, i).get(); if (!sn.exists) throw {code:'missing'}; b64 += sn.data().d || ''; }
    const bin = atob(b64), u8 = new Uint8Array(bin.length); for (let i = 0; i < bin.length; i++) u8[i] = bin.charCodeAt(i);
    await save(f.name, new Blob([u8], {type:f.type || 'application/octet-stream'}));
  } catch (er){ toast(er && er.code === 'missing' ? '파일 일부를 찾지 못했어요. 다시 올려 주세요.' : '파일을 받지 못했어요.'); }
  if (btn) btn.disabled = false;
}
function putFile(C, f){ return fileSave(f.file, C.k === 'g' ? 'g' : 'm', C.fdoc, t => { opsEl(C, 'of-filehint').textContent = t; }); }
function dropFile(C, f){ return fileDrop(f, C.fdoc); }
function wireOps(C){
  const noPerm = () => toast(C.k === 'g' ? '학년 공간을 고칠 권한이 없어요.' : '로그인한 상태에서만 올릴 수 있어요.');
  opsEl(C, 'ops-new').onclick = () => { if (!C.can()){ noPerm(); return; } const fm = opsEl(C, 'ops-form'); if (!fm.hidden && !C.edit){ fm.scrollIntoView({block:'nearest', behavior:'smooth'}); opsEl(C, 'of-title').focus(); toast('쓰던 자료가 그대로 있어요. 다 쓰고 [저장]을 눌러 주세요.'); return; } opsFormOpen(C, null); };
  opsEl(C, 'of-cancel').onclick = () => { opsEl(C, 'ops-form').hidden = true; C.edit = null; C.files = []; S.stage[C.stage] = []; };
  opsEl(C, 'of-file').addEventListener('change', e => {
    [...(e.target.files || [])].forEach(f => {
      if (f.size > FILE_MAX){ toast(`${f.name}은(는) 3MB가 넘어서 올릴 수 없어요. 큰 파일은 구글 드라이브에 두고 링크로 넣어 주세요.`); return; }
      C.files.push({name:f.name, size:f.size, type:f.type || '', pending:true, file:f});
    });
    e.target.value = ''; renderOpsFiles(C);
  });
  opsEl(C, 'of-files').addEventListener('click', e => { const b = e.target.closest('[data-ofrm]'); if (!b) return; C.files.splice(+b.dataset.ofrm, 1); renderOpsFiles(C); });
  opsEl(C, 'ops-form').addEventListener('submit', async e => {
    e.preventDefault();
    if (!C.can() || !S.db){ noPerm(); return; }
    const body0 = opsEl(C, 'of-body').value.trim(), url0 = opsEl(C, 'of-url').value.trim();
    let title = opsEl(C, 'of-title').value.trim();
    if (!title) title = (body0.split('\n').map(x => x.trim()).find(Boolean) || '').slice(0, 30) || url0.replace(/^https?:\/\//i, '').slice(0, 30) || ((C.files[0] || {}).name || '') || ((S.stage[C.stage] || []).length ? '사진 자료' : '');
    if (!title){ toast('저장할 내용이 없어요. 제목이나 내용을 적어 주세요.'); opsEl(C, 'of-title').focus(); return; }
    let url = opsEl(C, 'of-url').value.trim(); if (url && !/^https?:\/\//i.test(url)) url = 'https://' + url;
    const btn = opsEl(C, 'of-save'); btn.disabled = true;
    try {
      const files = [];
      for (const f of C.files) files.push(f.pending ? await putFile(C, f) : Object.assign({fid:f.fid, name:f.name, size:f.size, type:f.type}, f.did ? {did:f.did} : {parts:f.parts}));
      const prev = C.edit ? C.list().find(o => o.id === C.edit) : null;
      if (prev) (prev.files || []).filter(f => !files.some(x => x.fid === f.fid)).forEach(f => dropFile(C, f));
      const data = {title, cat:opsEl(C, 'of-cat').value.trim() || '기타', body:opsEl(C, 'of-body').value.replace(/\s+$/, ''), url, imgs:(S.stage[C.stage] || []).slice(), files, updatedAt:Date.now(), updatedBy:S.uid};
      if (prev) await C.doc(prev.id).update(data);
      else await C.col().add(Object.assign(data, {createdBy:S.uid, createdAt:Date.now()}));
      opsEl(C, 'ops-form').hidden = true; C.edit = null; C.files = []; S.stage[C.stage] = []; C.cat = data.cat;
      toast('자료를 저장했어요.'); renderOps(C);
    } catch (er){ wErr(er, C.shared); }
    btn.disabled = false; opsEl(C, 'of-filehint').textContent = '한 파일 3MB까지 (한글·엑셀·PDF 등)';
  });
  opsEl(C, 'ops-cats').addEventListener('click', e => { const b = e.target.closest('[data-ocat]'); if (!b) return; C.cat = b.dataset.ocat; renderOps(C); });
  opsEl(C, 'ops-list').addEventListener('click', async e => {
    const b = e.target.closest('[data-oact]'); if (!b) return;
    const o = C.list().find(x => x.id === b.dataset.id); if (!o) return;
    if (b.dataset.oact === 'edit'){ opsFormOpen(C, o); window.scrollTo({top:opsEl(C, 'ops-form').getBoundingClientRect().top + window.scrollY - 80}); }
    else if (b.dataset.oact === 'del'){ if (!twoStep(b, '지울까요?')) return; try { (o.files || []).forEach(f => dropFile(C, f)); await C.doc(o.id).delete(); toast('지웠어요.'); } catch (er){ wErr(er, C.shared); } }
    else if (b.dataset.oact === 'get'){
      const f = (o.files || []).find(x => x.fid === b.dataset.fid); if (!f) return;
      await fileOpen(f, C.fdoc, b);
    }
  });
}
wireOps(OPG); wireOps(OPM);

/* ---------- 자주 쓰는 문구 ---------- */
const PH = {sc:'g', edit:null};
const phCol = () => PH.sc === 'g' ? S.db.collection('phrases') : S.db.doc(PROFILE()).collection('phrases');
function renderPhrases(){
  $$('#ph-scope button').forEach(b => b.setAttribute('aria-pressed', b.dataset.sc === PH.sc));
  const l = ((PH.sc === 'g' ? S.phG : S.phM) || []).slice().sort((a, b) => (a.title || '').localeCompare(b.title || '', 'ko'));
  const can = PH.sc === 'g' ? S.canWrite : !!S.uid;
  $('#ph-new').disabled = !can;
  $('#ph-list').innerHTML = l.length ? l.map(p => `<div class="ph"><div class="ph-h"><b>${esc(p.title || '문구')}</b><span class="grow"></span><button type="button" class="btn small primary" data-pact="copy" data-id="${p.id}">복사</button>${can ? `${IC_E(`data-pact="edit" data-id="${p.id}"`)}${IC_X(`data-pact="del" data-id="${p.id}"`)}` : ''}</div><div class="ph-t">${linkify(esc(p.text || ''))}</div></div>`).join('')
    : `<p class="hint" style="margin:0">${PH.sc === 'g' ? '학년이 함께 쓰는 하이톡·알림 문구를 모아 두면 "복사"로 바로 붙여 쓸 수 있어요.' : '나만 쓰는 문구예요. 다른 선생님에게는 보이지 않아요.'}</p>`;
}
$('#ph-scope').addEventListener('click', e => { const b = e.target.closest('[data-sc]'); if (!b) return; PH.sc = b.dataset.sc; $('#ph-form').hidden = true; renderPhrases(); });
$('#ph-new').onclick = () => { PH.edit = null; $('#ph-title').value = ''; $('#ph-text').value = ''; $('#ph-form').hidden = false; $('#ph-title').focus(); };
$('#ph-cancel').onclick = () => { $('#ph-form').hidden = true; PH.edit = null; };
$('#ph-form').addEventListener('submit', async e => {
  e.preventDefault(); if (!S.db) return;
  const title = $('#ph-title').value.trim(), text = $('#ph-text').value.replace(/\s+$/, '');
  if (!text){ toast('문구를 적어 주세요.'); return; }
  try {
    if (PH.edit) await phCol().doc(PH.edit).update({title:title || text.slice(0, 20), text, updatedAt:Date.now()});
    else await phCol().add({title:title || text.slice(0, 20), text, createdBy:S.uid, createdAt:Date.now()});
    $('#ph-form').hidden = true; PH.edit = null; toast('문구를 저장했어요.');
  } catch (er){ wErr(er, PH.sc === 'g'); }
});
$('#ph-list').addEventListener('click', async e => {
  const b = e.target.closest('[data-pact]'); if (!b) return;
  const l = (PH.sc === 'g' ? S.phG : S.phM) || [], p = l.find(x => x.id === b.dataset.id); if (!p) return;
  if (b.dataset.pact === 'copy'){
    try { await navigator.clipboard.writeText(p.text || ''); toast('복사했어요. 하이톡·메신저에 붙여 넣으면 돼요.'); }
    catch (er){ const t = b.closest('.ph').querySelector('.ph-t'); const r = document.createRange(); r.selectNodeContents(t); const sel = getSelection(); sel.removeAllRanges(); sel.addRange(r); toast('글을 골라 두었어요. Ctrl+C로 복사해 주세요.'); }
  } else if (b.dataset.pact === 'edit'){ PH.edit = p.id; $('#ph-title').value = p.title || ''; $('#ph-text').value = p.text || ''; $('#ph-form').hidden = false; $('#ph-text').focus(); }
  else if (b.dataset.pact === 'del'){ if (!twoStep(b, '지울까요?')) return; try { await phCol().doc(p.id).delete(); } catch (er){ wErr(er, PH.sc === 'g'); } }
});

BUD.g = makeBudget('g'); BUD.m = makeBudget('m');
/* ================= 학년 수요조사 · 반편성 · 전입·전출 도움 ================= */
const ROS_MAXC = () => Math.max(1, Math.min(20, +S.settings.classCount || 4));
const stuKey = s => s.id || ('k' + (s.no ?? '') + (s.name || ''));
/* 전출 안 한 학생만 (반 번호 n) */
function activeStu(n){ return ((((S.rosG || {})['c' + n] || {}).students) || []).filter(s => !s.outDate && (s.name || s.no != null)).map(s => Object.assign({key:stuKey(s)}, s)); }
async function copyTable(rows, msg){
  const t = rows.map(r => r.map(x => String(x ?? '').replace(/[\t\n]/g, ' ')).join('\t')).join('\n');
  try {
    if (window.ClipboardItem && navigator.clipboard && navigator.clipboard.write){
      await navigator.clipboard.write([new ClipboardItem({'text/plain':new Blob([t], {type:'text/plain'}), 'text/html':new Blob([tsvHtml(t)], {type:'text/html'})})]);
    } else await navigator.clipboard.writeText(t);
    toast(msg || '표를 복사했어요. 한글·엑셀에 붙이면 한 칸에 하나씩 들어가요.');
  } catch (e){ toast('복사하지 못했어요. 다시 눌러 주세요.'); }
}

/* ---------- 1. 학년 수요조사 ---------- */
const SV = {sel:null, cls:null, edit:null, draft:[]};
/* 질문 틀: 누르면 질문이 하나 생겨요 */
const SV_TPL = [
  {k:'apply', name:'신청 / 미신청', kind:'choice', label:'신청', opts:['신청', '미신청']},
  {k:'agree', name:'동의 / 비동의', kind:'choice', label:'동의', opts:['동의', '비동의']},
  {k:'size', name:'옷 사이즈', kind:'choice', label:'옷 사이즈', opts:['110', '120', '130', '140', '150', '160']},
  {k:'pick', name:'여러 개 중 하나', kind:'choice', label:'', opts:['', '']},
  {k:'multi', name:'여러 개 고르기 (중복)', kind:'multi', label:'', opts:['', '', '']},
  {k:'num', name:'숫자 적기', kind:'num', label:'개수', opts:[]},
  {k:'text', name:'짧게 적기', kind:'text', label:'메모', opts:[]}
];
const svQs = sv => (sv.qs && sv.qs.length) ? sv.qs : [{id:'_', label:sv.title || '', kind:sv.kind === 'yn' ? 'choice' : (sv.kind || 'choice'), opts:sv.kind === 'yn' ? ['예', '아니오'] : (sv.opts || [])}];
const svGet = (sv, vals, k, q) => (sv.qs && sv.qs.length) ? ((vals[k] || {})[q.id]) : vals[k];
function svSet(sv, vals, k, q, v){
  if (sv.qs && sv.qs.length){ const o = Object.assign({}, vals[k] || {}); if (v === undefined || v === '') delete o[q.id]; else o[q.id] = v; if (Object.keys(o).length) vals[k] = o; else delete vals[k]; }
  else { if (v === undefined || v === '') delete vals[k]; else vals[k] = v; }
}
const svHas = v => v !== undefined && v !== null && v !== '' && !(Array.isArray(v) && !v.length);
const svIn = (x, o) => Array.isArray(x) ? x.includes(o) : x === o;
const svTxt = x => Array.isArray(x) ? x.join(', ') : (x ?? '');
const svToggle = (x, o, multi) => multi ? (a => a.includes(o) ? a.filter(y => y !== o) : a.concat(o))(Array.isArray(x) ? x : (svHas(x) ? [x] : [])) : (x === o ? undefined : o);
const svList = () => (S.surveys || []).slice().sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));
const svVal = (sid, n) => ((S.surveyv || []).find(x => x.id === `${sid}_c${n}`) || {});
/* 반 n의 질문 q 통계 */
function svStatQ(sv, n, q){
  const st = activeStu(n), v = svVal(sv.id, n).vals || {};
  const o = {total:st.length, got:0, by:{}, sum:0};
  st.forEach(s => { const x = svGet(sv, v, s.key, q); if (!svHas(x)) return; o.got++; if (q.kind === 'num') o.sum += Number(x) || 0; else (Array.isArray(x) ? x : [x]).forEach(y => { o.by[y] = (o.by[y] || 0) + 1; }); });
  return o;
}
/* 모든 질문에 답한 학생 수 */
function svDoneN(sv, n){ const st = activeStu(n), v = svVal(sv.id, n).vals || {}, qs = svQs(sv); return {got:st.filter(s => qs.every(q => svHas(svGet(sv, v, s.key, q)))).length, total:st.length}; }
function svSumRows(sv){
  const nC = ROS_MAXC(), qs = svQs(sv), multi = qs.length > 1;
  const head1 = ['반'], head2 = [''];
  qs.forEach(q => { const cols = q.kind === 'num' ? ['합계'] : q.kind === 'text' ? ['적은 학생'] : q.opts; cols.forEach((c, i) => { head1.push(i === 0 ? (q.label || '질문') : ''); head2.push(c); }); });
  head1.push('다 답함', '인원'); head2.push('', '');
  const rows = []; const T = qs.map(() => ({by:{}, sum:0, got:0})); let tg = 0, tt = 0;
  for (let n = 1; n <= nC; n++){
    const r = [clsLabel(n + '반')];
    qs.forEach((q, i) => { const s = svStatQ(sv, n, q); T[i].sum += s.sum; T[i].got += s.got; q.opts.forEach(o => { T[i].by[o] = (T[i].by[o] || 0) + (s.by[o] || 0); }); if (q.kind === 'num') r.push(s.sum); else if (q.kind === 'text') r.push(s.got); else q.opts.forEach(o => r.push(s.by[o] || 0)); });
    const d = svDoneN(sv, n); tg += d.got; tt += d.total; r.push(d.got, d.total); rows.push(r);
  }
  const tr = ['합계']; qs.forEach((q, i) => { if (q.kind === 'num') tr.push(T[i].sum); else if (q.kind === 'text') tr.push(T[i].got); else q.opts.forEach(o => tr.push(T[i].by[o] || 0)); }); tr.push(tg, tt); rows.push(tr);
  return {head:multi ? [head1, head2] : [head2.map((h, i) => i === 0 ? '반' : h || head1[i])], rows};
}
function svHeadGroups(h){ const g = []; h.forEach((c, i) => { if (i > 0 && c === '' && g.length && !['반', '다 답함', '인원'].includes(g[g.length - 1][0])) g[g.length - 1][1]++; else g.push([c, 1]); }); return g; }
function renderSurvey(){
  if (S.page !== 'survey' || S.space !== 'grade') return;
  const box = $('#sv-body'); if (!box) return;
  const ae = document.activeElement; if (ae && box.contains(ae) && ae.matches('input[type=text], input[type=number], textarea')) return;
  const list = svList();
  if (SV.sel && !list.some(x => x.id === SV.sel)) SV.sel = null;
  if (!SV.sel && list.length) SV.sel = list[0].id;
  const my = clsNo(S.profile.myClass);
  if (!SV.cls) SV.cls = my && my <= ROS_MAXC() ? my : 1;
  const nC = ROS_MAXC();
  const left = list.length ? list.map(sv => {
    if (svIsT(sv)) return `<button type="button" class="sv-it ${SV.sel === sv.id ? 'on' : ''}" data-svsel="${esc(sv.id)}"><b>${esc(sv.title)}</b><span class="hint"><span class="chip">선생님별</span> ${sv.due ? `${mdShort(sv.due)}까지 · ` : ''}응답 ${svTGot(sv)}명</span></button>`;
    let done = 0, got = 0, tot = 0;
    for (let n = 1; n <= nC; n++){ const s = svDoneN(sv, n); got += s.got; tot += s.total; if (svVal(sv.id, n).done) done++; }
    const late = sv.due && sv.due < ymd(today()) && done < nC;
    return `<button type="button" class="sv-it ${SV.sel === sv.id ? 'on' : ''}" data-svsel="${esc(sv.id)}"><b>${esc(sv.title)}</b><span class="hint">${sv.due ? `${mdShort(sv.due)}까지 · ` : ''}반 ${done}/${nC} 끝 · ${got}/${tot}명</span>${late ? '<span class="chip warn">마감 지남</span>' : ''}</button>`;
  }).join('') : '<p class="empty">아직 수요조사가 없어요. "+ 새 수요조사"로 만들어 보세요.</p>';
  const sv = list.find(x => x.id === SV.sel);
  let right = '';
  if (sv && svIsT(sv)){
    const can = S.canWrite;
    right = `<div class="sv-head"><div><h3>${esc(sv.title)}</h3>${sv.note ? `<p class="hint" style="margin:2px 0 0;white-space:pre-wrap">${esc(sv.note)}</p>` : ''}<p class="hint" style="margin:2px 0 0">선생님별 · 질문 ${svQs(sv).length}개${sv.due ? ` · ${fmtMD(sv.due)}까지` : ''}</p></div><span class="grow"></span>
      <button type="button" class="btn small" data-svact="tcopy">표 복사</button>${can ? `${IC_E('data-svact="edit"', '고치기')}${IC_X('data-svact="del"', false, '조사 지우기')}` : ''}</div>${svTRender(sv, can)}`;
  } else if (sv){
    const qs = svQs(sv), T = svSumRows(sv);
    const sum = `<div class="tablewrap"><table class="sv-sum"><thead>${T.head.length > 1 ? `<tr>${svHeadGroups(T.head[0]).map(([c, n], i) => `<th colspan="${n}" ${i === 0 || c === '다 답함' || c === '인원' ? 'rowspan="2"' : ''}>${esc(c)}</th>`).join('')}</tr><tr>${T.head[1].map((c, i) => T.head[0][i] === '반' || T.head[0][i] === '다 답함' || T.head[0][i] === '인원' ? '' : `<th>${esc(c)}</th>`).join('')}</tr>` : `<tr>${T.head[0].map(c => `<th>${esc(c)}</th>`).join('')}</tr>`}</thead><tbody>${T.rows.map((r, i) => `<tr class="${i === T.rows.length - 1 ? 'tot' : ''}">${r.map(c => `<td>${esc(c)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`;
    const st = activeStu(SV.cls), vv = svVal(sv.id, SV.cls), v = vv.vals || {};
    const can = S.canWrite, dis = can ? '' : 'disabled';
    const cell = (s, q) => {
      const x = svGet(sv, v, s.key, q), a = `data-svk="${esc(s.key)}" data-svq="${esc(q.id)}"`;
      if (q.kind === 'num') return `<input type="number" inputmode="decimal" class="sv-num" ${a} value="${esc(x ?? '')}" ${dis} aria-label="${esc((s.name || '') + ' ' + (q.label || ''))}">`;
      if (q.kind === 'text') return `<input type="text" class="sv-txt" ${a} value="${esc(x ?? '')}" ${dis} aria-label="${esc((s.name || '') + ' ' + (q.label || ''))}">`;
      return `<div class="sv-ops ${q.kind === 'multi' ? 'multi' : ''}">${q.opts.map(o => `<button type="button" class="sv-op ${svIn(x, o) ? 'on' : ''}" ${a} data-svo="${esc(o)}" ${dis} aria-pressed="${svIn(x, o)}">${q.kind === 'multi' ? (svIn(x, o) ? '☑ ' : '☐ ') : ''}${esc(o)}</button>`).join('')}</div>`;
    };
    const cls = Array.from({length:nC}, (_, i) => i + 1).map(n => `<button type="button" data-svc="${n}" aria-pressed="${SV.cls === n}">${esc(clsLabel(n + '반'))}${svVal(sv.id, n).done ? ' ✓' : ''}${n === my ? ' <small>우리 반</small>' : ''}</button>`).join('');
    const choiceQs = qs.filter(q => q.kind === 'choice');
    const bulk = choiceQs.length && can ? `<select id="sv-bulk" aria-label="빈 칸 한꺼번에 채우기"><option value="">빈 칸 한꺼번에 ▾</option>${choiceQs.map(q => `<optgroup label="${esc(q.label || '질문')}">${q.opts.map(o => `<option value="${esc(q.id + '\u0001' + o)}">${esc(o)}</option>`).join('')}</optgroup>`).join('')}</select>` : '';
    const dn = svDoneN(sv, SV.cls);
    right = `<div class="sv-head"><div><h3>${esc(sv.title)}</h3>${sv.note ? `<p class="hint" style="margin:2px 0 0;white-space:pre-wrap">${esc(sv.note)}</p>` : ''}<p class="hint" style="margin:2px 0 0">질문 ${qs.length}개${sv.due ? ` · ${fmtMD(sv.due)}까지` : ''}</p></div><span class="grow"></span>
      <button type="button" class="btn small" data-svact="copy">집계표 복사</button><button type="button" class="btn small" data-svact="copyall">학생별 복사</button>${can ? `${IC_E('data-svact="edit"', '고치기')}${IC_X('data-svact="del"', false, '조사 지우기')}` : ''}</div>
      ${sum}
      <div class="seg sv-cls" role="group" aria-label="반 고르기">${cls}</div>
      ${st.length ? `<div class="row" style="gap:6px;flex-wrap:wrap"><span class="hint grow">${esc(clsLabel(SV.cls + '반'))} ${st.length}명 · 다 답한 학생 ${dn.got}명</span>${bulk}${can ? `<button type="button" class="btn small ${vv.done ? '' : 'primary'}" data-svact="done">${vv.done ? '마침 풀기' : '이 반 다 했어요'}</button>` : ''}</div>
      <div class="tablewrap"><table class="sv-tbl"><thead><tr><th>번호</th><th>이름</th>${qs.map(q => `<th>${esc(q.label || '응답')}</th>`).join('')}</tr></thead><tbody>${st.map(s => `<tr><td class="mono">${esc(s.no ?? '')}</td><td>${esc(s.name || '')}</td>${qs.map(q => `<td>${cell(s, q)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`
      : `<p class="empty">${esc(clsLabel(SV.cls + '반'))} 학년 명부가 비어 있어요. "명부" 탭에서 먼저 넣어 주세요.</p>`}`;
  }
  box.innerHTML = `<div class="sv-wrap"><div class="sv-list">${left}</div><div class="sv-main">${right}</div></div>`;
  if (sv && svIsT(sv)) resolveNames();
}
/* 선생님별 조사: 선생님마다 자기 줄을 채워요 */
const svIsT = sv => sv.target === 'tch';
const svTRows = sv => { const pre = sv.id + '_u'; const r = (S.surveyv || []).filter(x => x.id.startsWith(pre) && x.uid); if (S.uid && !r.some(x => x.uid === S.uid)) r.unshift({id:pre + S.uid, uid:S.uid, vals:{}, me:true}); return r.sort((a, b) => (b.uid === S.uid) - (a.uid === S.uid)); };
const svTGot = sv => svTRows(sv).filter(r => svQs(sv).some(q => svHas((r.vals || {})[q.id]))).length;
function svTSaveMine(sv, fn){
  const id = `${sv.id}_u${S.uid}`;
  S.surveyv = S.surveyv || [];
  let d = S.surveyv.find(x => x.id === id);
  if (!d){ d = {id, sv:sv.id, uid:S.uid, vals:{}}; S.surveyv.push(d); }
  d.vals = Object.assign({}, d.vals || {}); fn(d.vals);
  queueSet('surveyv/' + id, () => ({sv:sv.id, uid:S.uid, vals:d.vals, updatedAt:Date.now()}), true);
}
function svTSumRows(sv){
  const qs = svQs(sv), rows = svTRows(sv).filter(r => !r.me);
  const head1 = [''], head2 = [''], r = ['전체'];
  qs.forEach(q => { const cols = q.kind === 'num' ? ['합계'] : q.kind === 'text' ? ['적은 사람'] : q.opts; cols.forEach((c, i) => { head1.push(i === 0 ? (q.label || '질문') : ''); head2.push(c); });
    const vs = rows.map(x => (x.vals || {})[q.id]).filter(svHas);
    if (q.kind === 'num') r.push(vs.reduce((a, b) => a + (Number(b) || 0), 0)); else if (q.kind === 'text') r.push(vs.length); else q.opts.forEach(o => r.push(vs.filter(v => svIn(v, o)).length)); });
  head1.push('응답'); head2.push(''); r.push(svTGot(sv));
  return {head:qs.length > 1 ? [head1, head2] : [head2.map((h, i) => i === 0 ? '' : h || head1[i])], rows:[r]};
}
function svTRender(sv, can){
  const qs = svQs(sv), T = svTSumRows(sv), rows = svTRows(sv);
  const head = T.head.length > 1 ? `<tr>${svHeadGroups(T.head[0]).map(([c, n], i) => `<th colspan="${n}" ${i === 0 || c === '응답' ? 'rowspan="2"' : ''}>${esc(c)}</th>`).join('')}</tr><tr>${T.head[1].map((c, i) => i === 0 || T.head[0][i] === '응답' ? '' : `<th>${esc(c)}</th>`).join('')}</tr>` : `<tr>${T.head[0].map(c => `<th>${esc(c)}</th>`).join('')}</tr>`;
  const sum = `<div class="tablewrap"><table class="sv-sum"><thead>${head}</thead><tbody>${T.rows.map(r => `<tr class="tot">${r.map(c => `<td>${esc(c)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`;
  const cell = (r, q) => {
    const x = (r.vals || {})[q.id], mine = r.uid === S.uid && can, a = `data-svtq="${esc(q.id)}"`;
    if (!mine) return esc(svTxt(x));
    if (q.kind === 'num') return `<input type="number" inputmode="decimal" class="sv-num" ${a} value="${esc(x ?? '')}" aria-label="내 ${esc(q.label || '')}">`;
    if (q.kind === 'text') return `<input type="text" class="sv-txt" ${a} value="${esc(x ?? '')}" aria-label="내 ${esc(q.label || '')}">`;
    return `<div class="sv-ops">${q.opts.map(o => `<button type="button" class="sv-op ${svIn(x, o) ? 'on' : ''}" ${a} data-svto="${esc(o)}" aria-pressed="${svIn(x, o)}">${q.kind === 'multi' ? (svIn(x, o) ? '☑ ' : '☐ ') : ''}${esc(o)}</button>`).join('')}</div>`;
  };
  return `${sum}<p class="hint" style="margin:0">선생님마다 <b>자기 줄</b>만 채워요. 다른 선생님 답은 볼 수만 있어요.</p>
    <div class="tablewrap"><table class="sv-tbl sv-ttbl"><thead><tr><th>선생님</th>${qs.map(q => `<th>${esc(q.label || '응답')}</th>`).join('')}</tr></thead><tbody>${rows.map(r => `<tr class="${r.uid === S.uid ? 'me' : ''}"><td>${r.uid === S.uid ? '<b>나</b>' : author(r.uid)}</td>${qs.map(q => `<td>${cell(r, q)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`;
}
/* 내가 아직 답하지 않은 조사: 선생님별은 내 줄이 비어 있을 때, 학생별은 우리 반이 아직 '다 했어요'가 아닐 때 */
function svTodo(){
  if (!S.uid) return [];
  const my = clsNo((S.profile || {}).myClass), nC = ROS_MAXC();
  return svList().filter(sv => {
    if (svIsT(sv)) return !svQs(sv).some(q => svHas(((((S.surveyv || []).find(x => x.id === `${sv.id}_u${S.uid}`) || {}).vals) || {})[q.id]));
    return !isJD() && my && my <= nC && activeStu(my).length && !svVal(sv.id, my).done;
  });
}
function svBadges(){ try { renderStrip(); if (S.space === 'grade' && S.page === 'main') renderPageHead(); } catch (e){} }
function svSaveVals(sid, n, fn){
  const id = `${sid}_c${n}`;
  S.surveyv = S.surveyv || [];
  let d = S.surveyv.find(x => x.id === id);
  if (!d){ d = {id, sv:sid, cls:n, vals:{}}; S.surveyv.push(d); }
  d.vals = Object.assign({}, d.vals || {}); fn(d);
  queueSet('surveyv/' + id, () => ({sv:sid, cls:n, vals:d.vals, done:!!d.done, updatedBy:S.uid, updatedAt:Date.now()}), true);
}
/* 질문 만들기 칸: 질문마다 "답하는 모습"을 미리 보여 줘요 */
function svDraftRender(){
  const box = $('#svf-qs');
  box.innerHTML = SV.draft.length ? SV.draft.map((q, i) => {
    const prev = q.kind === 'num' ? '<span class="sv-pv-in">3</span> <small>숫자를 적어요</small>' : q.kind === 'text' ? '<span class="sv-pv-in wide">예: 견과류 알레르기</span> <small>짧게 적어요</small>' : (q.opts.filter(Boolean).length ? q.opts.filter(Boolean).map((o, j) => `<span class="sv-op ${j === 0 || (q.kind === 'multi' && j === 1) ? 'on' : ''}">${q.kind === 'multi' ? (j <= 1 ? '☑ ' : '☐ ') : ''}${esc(o)}</span>`).join('') + (q.kind === 'multi' ? ' <small>여러 개 골라도 돼요</small>' : '') : '<small>고를 것을 적으면 여기에 단추로 보여요</small>');
    return `<div class="svq" data-svqi="${i}">
      <div class="row" style="gap:6px;align-items:center"><b class="svq-n">${i + 1}</b><input type="text" data-svqf="label" value="${esc(q.label)}" placeholder="질문 이름 (예: 신청, 옷 사이즈)" aria-label="${i + 1}번 질문 이름" style="flex:1;min-width:0">${IC_X(`data-svqdel="${i}"`, false, '질문 빼기')}</div>
      ${q.kind === 'choice' || q.kind === 'multi' ? `<label class="f">고를 것 <span class="hint">쉼표로 나눠요</span><input type="text" data-svqf="opts" value="${esc(q.opts.join(', '))}" placeholder="예: 1부, 2부, 안 함"></label>` : ''}
      <div class="sv-pv"><span class="hint">학생 칸에서 이렇게 보여요 →</span> ${prev}</div></div>`;
  }).join('') : '<p class="hint" style="margin:0">아래 단추를 눌러 질문을 넣어 주세요. 여러 개 넣을 수 있어요. (예: 신청 / 미신청 + 옷 사이즈)</p>';
  $('#svf-tpl').innerHTML = SV_TPL.map(t => `<button type="button" class="svtpl" data-svtpl="${t.k}"><b>+ ${esc(t.name)}</b><span class="sv-pv">${t.kind === 'num' ? '<span class="sv-pv-in">3</span>' : t.kind === 'text' ? '<span class="sv-pv-in wide">짧은 글</span>' : t.k === 'pick' ? '<span class="sv-op on">가</span><span class="sv-op">나</span><span class="sv-op">다</span>' : t.k === 'multi' ? '<span class="sv-op on">☑ 가</span><span class="sv-op on">☑ 나</span><span class="sv-op">☐ 다</span>' : t.opts.slice(0, 3).map((o, j) => `<span class="sv-op ${j === 0 ? 'on' : ''}">${esc(o)}</span>`).join('') + (t.opts.length > 3 ? '<small>…</small>' : '')}</span></button>`).join('');
}
function svTargetRender(){ $$('#svf-target [data-svtg]').forEach(b => b.setAttribute('aria-pressed', b.dataset.svtg === SV.target)); }
function svOpenForm(sv){
  SV.edit = sv ? sv.id : null;
  $('#svf-h').textContent = sv ? '수요조사 고치기' : '새 수요조사';
  $('#svf-title').value = sv ? sv.title : ''; $('#svf-due').value = sv ? (sv.due || '') : ''; $('#svf-note').value = sv ? (sv.note || '') : '';
  SV.draft = sv ? JSON.parse(JSON.stringify(svQs(sv))) : [];
  SV.target = sv && sv.target === 'tch' ? 'tch' : 'stu'; svTargetRender();
  SV.legacy = !!(sv && !(sv.qs && sv.qs.length));
  svDraftRender();
  $('#sv-form').hidden = false; $('#svf-title').focus();
}
function wireSurvey(){
  $('#sv-new').onclick = () => { if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; } svOpenForm(null); };
  $('#svf-cancel').onclick = () => { $('#sv-form').hidden = true; };
  $('#svf-target').addEventListener('click', e => { const b = e.target.closest('[data-svtg]'); if (!b) return; if (SV.edit && b.dataset.svtg !== SV.target && (S.surveyv || []).some(x => x.id.startsWith(SV.edit + '_'))){ toast('이미 답이 있는 조사는 대상을 바꿀 수 없어요. 새로 만들어 주세요.'); return; } SV.target = b.dataset.svtg; svTargetRender(); });
  $('#svf-tpl').addEventListener('click', e => {
    const b = e.target.closest('[data-svtpl]'); if (!b) return;
    if (SV.draft.length >= 8){ toast('질문은 8개까지 넣을 수 있어요.'); return; }
    const t = SV_TPL.find(x => x.k === b.dataset.svtpl);
    SV.draft.push({id:'q' + rid(), label:t.label, kind:t.kind, opts:t.opts.slice()}); svDraftRender();
    const ins = $$('#svf-qs [data-svqf="label"]'); const last = ins[ins.length - 1]; if (last && !last.value) last.focus();
  });
  $('#svf-qs').addEventListener('input', e => {
    const w = e.target.closest('[data-svqi]'), f = e.target.dataset.svqf; if (!w || !f) return;
    const q = SV.draft[+w.dataset.svqi];
    if (f === 'label') q.label = e.target.value;
    if (f === 'opts'){ q.opts = e.target.value.split(/[,\n·/]+/).map(x => x.trim()); const pv = $('.sv-pv', w); const os = q.opts.filter(Boolean); pv.innerHTML = '<span class="hint">학생 칸에서 이렇게 보여요 →</span> ' + (os.length ? os.map((o, j) => `<span class="sv-op ${j === 0 || (q.kind === 'multi' && j === 1) ? 'on' : ''}">${q.kind === 'multi' ? (j <= 1 ? '☑ ' : '☐ ') : ''}${esc(o)}</span>`).join('') + (q.kind === 'multi' ? ' <small>여러 개 골라도 돼요</small>' : '') : '<small>고를 것을 적으면 여기에 단추로 보여요</small>'); }
  });
  $('#svf-qs').addEventListener('click', e => { const b = e.target.closest('[data-svqdel]'); if (!b) return; SV.draft.splice(+b.dataset.svqdel, 1); svDraftRender(); });
  $('#sv-form').addEventListener('submit', async e => {
    e.preventDefault();
    const title = $('#svf-title').value.trim(); if (!title){ toast('조사 이름을 적어 주세요.'); $('#svf-title').focus(); return; }
    const qs = SV.draft.map(q => ({id:q.id, label:(q.label || '').trim(), kind:q.kind, opts:q.kind === 'choice' || q.kind === 'multi' ? [...new Set(q.opts.map(x => String(x).trim()).filter(Boolean))].slice(0, 12) : []}));
    if (!qs.length){ toast('질문을 하나 이상 넣어 주세요.'); return; }
    const bad = qs.findIndex(q => (q.kind === 'choice' || q.kind === 'multi') && q.opts.length < 2);
    if (bad >= 0){ toast(`${bad + 1}번 질문의 고를 것을 두 개 이상 적어 주세요.`); return; }
    qs.forEach((q, i) => { if (!q.label) q.label = qs.length === 1 ? title : `질문 ${i + 1}`; });
    const d = {title, due:$('#svf-due').value || '', note:$('#svf-note').value.trim(), target:SV.target === 'tch' ? 'tch' : 'stu'};
    try {
      if (SV.edit){
        const old = svList().find(x => x.id === SV.edit);
        if (SV.legacy && qs.length === 1 && qs[0].id === '_') Object.assign(d, {kind:qs[0].kind, opts:qs[0].opts});
        else {
          d.qs = qs.map(q => q.id === '_' ? Object.assign({}, q, {id:'q' + rid()}) : q);
          /* 예전 한 질문짜리 응답을 새 질문 칸으로 옮겨요 */
          if (SV.legacy && old){ const nid = (d.qs.find((q, i) => qs[i].id === '_') || {}).id; if (nid) for (let n = 1; n <= ROS_MAXC(); n++){ const vv = svVal(old.id, n); if (!vv.vals) continue; svSaveVals(old.id, n, x => { const nv = {}; Object.entries(x.vals).forEach(([k, v]) => { nv[k] = typeof v === 'object' && v ? v : {[nid]:v}; }); x.vals = nv; }); } }
        }
        await S.db.doc('surveys/' + SV.edit).update(Object.assign(d, {updatedAt:Date.now()}));
      } else { const r = await S.db.collection('surveys').add(Object.assign(d, {qs, createdBy:S.uid, createdAt:Date.now()})); SV.sel = r.id; }
      $('#sv-form').hidden = true; toast(SV.edit ? '고쳤어요.' : '수요조사를 만들었어요. 담임 선생님들이 자기 반 칸을 채우면 돼요.'); renderSurvey();
    } catch (er){ wErr(er, true); }
  });
  const box = $('#sv-body');
  box.addEventListener('click', async e => {
    const it = e.target.closest('[data-svsel]'); if (it){ SV.sel = it.dataset.svsel; renderSurvey(); return; }
    const c = e.target.closest('[data-svc]'); if (c){ SV.cls = +c.dataset.svc; renderSurvey(); return; }
    const sv = svList().find(x => x.id === SV.sel); if (!sv) return;
    const to = e.target.closest('[data-svto]');
    if (to){ if (!S.canWrite || !S.uid) return; const q = svQs(sv).find(x => x.id === to.dataset.svtq); if (!q) return; const o = to.dataset.svto; svTSaveMine(sv, v => { const nv = svToggle(v[q.id], o, q.kind === 'multi'); if (svHas(nv)) v[q.id] = nv; else delete v[q.id]; }); renderSurvey(); return; }
    const op = e.target.closest('[data-svo]');
    if (op){ if (!S.canWrite) return; const k = op.dataset.svk, o = op.dataset.svo, q = svQs(sv).find(x => x.id === op.dataset.svq); if (!q) return; svSaveVals(sv.id, SV.cls, d => { svSet(sv, d.vals, k, q, svToggle(svGet(sv, d.vals, k, q), o, q.kind === 'multi')); }); renderSurvey(); return; }
    const b = e.target.closest('[data-svact]'); if (!b) return;
    const act = b.dataset.svact, nC = ROS_MAXC(), qs = svQs(sv);
    if (act === 'copy'){ const T = svSumRows(sv); copyTable(T.head.concat(T.rows)); return; }
    if (act === 'tcopy'){ const tb = $('.sv-ttbl', box); const rows = [['선생님', ...qs.map(q => q.label || '응답')]].concat(svTRows(sv).map((r, i) => { const tr = tb && tb.tBodies[0].rows[i]; return [tr ? tr.cells[0].textContent.trim() : '', ...qs.map(q => svTxt((r.vals || {})[q.id]))]; })); const T = svTSumRows(sv); copyTable(rows.concat([[]], T.head, T.rows), '선생님별 응답과 합계를 복사했어요.'); return; }
    if (act === 'copyall'){
      const rows = [['반', '번호', '이름', ...qs.map(q => q.label || '응답')]];
      for (let n = 1; n <= nC; n++){ const v = svVal(sv.id, n).vals || {}; activeStu(n).forEach(s => rows.push([clsLabel(n + '반'), s.no ?? '', s.name || '', ...qs.map(q => svTxt(svGet(sv, v, s.key, q)))])); }
      copyTable(rows, '학생별 응답을 복사했어요.'); return;
    }
    if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
    if (act === 'edit'){ svOpenForm(sv); return; }
    if (act === 'del'){
      if (!twoStep(b, '응답까지 지울까요?')) return;
      try { await S.db.doc('surveys/' + sv.id).delete(); for (const x of (S.surveyv || []).filter(x => x.id.startsWith(sv.id + '_'))) await S.db.doc('surveyv/' + x.id).delete(); toast('지웠어요.'); } catch (er){ wErr(er, true); }
      return;
    }
    if (act === 'done'){ svSaveVals(sv.id, SV.cls, d => { d.done = !d.done; }); renderSurvey(); toast(svVal(sv.id, SV.cls).done ? `${clsLabel(SV.cls + '반')} 마침으로 표시했어요.` : '마침을 풀었어요.'); return; }
  });
  box.addEventListener('change', e => {
    const sv = svList().find(x => x.id === SV.sel); if (!sv || !S.canWrite) return;
    if (e.target.id === 'sv-bulk'){
      const [qid, o] = e.target.value.split('\u0001'); if (!o) return;
      const q = svQs(sv).find(x => x.id === qid); if (!q) return;
      const st = activeStu(SV.cls);
      svSaveVals(sv.id, SV.cls, d => { st.forEach(s => { if (!svHas(svGet(sv, d.vals, s.key, q))) svSet(sv, d.vals, s.key, q, o); }); });
      renderSurvey(); toast(`${q.label || '질문'} 빈 칸을 모두 "${o}"(으)로 채웠어요.`); return;
    }
    const ti = e.target.closest('input[data-svtq]');
    if (ti){ const q = svQs(sv).find(x => x.id === ti.dataset.svtq); if (!q) return; const val = ti.value.trim(); svTSaveMine(sv, v => { if (val === '') delete v[q.id]; else v[q.id] = q.kind === 'num' ? Number(val) : val; }); return; }
    const inp = e.target.closest('input[data-svk]'); if (!inp) return;
    const k = inp.dataset.svk, q = svQs(sv).find(x => x.id === inp.dataset.svq), val = inp.value.trim(); if (!q) return;
    svSaveVals(sv.id, SV.cls, d => { svSet(sv, d.vals, k, q, val === '' ? undefined : (q.kind === 'num' ? Number(val) : val)); });
  });
  box.addEventListener('focusout', () => setTimeout(() => { const ae = document.activeElement; if (!(ae && box.contains(ae) && ae.matches('input[type=text], input[type=number]'))) renderSurvey(); }, 0));
  box.addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.matches('input[data-svk]')){ e.preventDefault(); const all = $$('input[data-svk]', box); const i = all.indexOf(e.target); (all[i + 1] || e.target).focus(); } });
}

/* ---------- 3. 학년 말 반편성 ---------- */
const BP = {pick:null};
const BP_TAGS0 = ['특수', '다문화', '학습 지원', '생활 지도'];
const bpDoc = () => S.banpy || {};
function bpStudents(){
  const out = [];
  for (let n = 1; n <= ROS_MAXC(); n++) activeStu(n).forEach(s => out.push({key:'c' + n + ':' + s.key, cur:n, no:s.no, name:s.name || '', sex:s.sex || ''}));
  return out;
}
function bpSave(fn){
  const d = JSON.parse(JSON.stringify(bpDoc())); fn(d); S.banpy = d;
  queueSet('grade/banpy', () => Object.assign({}, S.banpy, {updatedBy:S.uid, updatedAt:Date.now()}), true);
}
const bpN = () => Math.max(2, Math.min(20, +bpDoc().n || ROS_MAXC()));
const bpName = i => { const nm = (bpDoc().names || [])[i]; return nm || `${i + 1}반`; };
function bpCost(cls, s, info, d){
  const sepSet = d.sepMap[s.key] || [];
  let c = cls.length * 12;
  cls.forEach(o => {
    if (o.sex && o.sex === s.sex) c += 3;
    if (o.cur === s.cur) c += 2;
    if (info[o.key].lv && info[o.key].lv === info[s.key].lv) c += 2;
    (info[s.key].t || []).forEach(t => { if ((info[o.key].t || []).includes(t)) c += 9; });
    if (sepSet.includes(o.key)) c += 1000;
  });
  return c;
}
function bpRun(){
  const d = bpDoc(), all = bpStudents(), N = bpN();
  const info = {}; all.forEach(s => { info[s.key] = (d.st || {})[s.key] || {}; });
  const sepMap = {}; (d.sep || []).forEach(([a, b]) => { (sepMap[a] = sepMap[a] || []).push(b); (sepMap[b] = sepMap[b] || []).push(a); });
  const ctx = {sepMap};
  const lvR = {상:0, 중:1, 하:2};
  const order = all.slice().sort((a, b) => ((info[b.key].t || []).length - (info[a.key].t || []).length) || ((sepMap[b.key] || []).length - (sepMap[a.key] || []).length) || ((lvR[info[a.key].lv] ?? 1) - (lvR[info[b.key].lv] ?? 1)) || (a.sex < b.sex ? -1 : a.sex > b.sex ? 1 : 0) || (Math.random() - 0.5));
  const cls = Array.from({length:N}, () => []);
  order.forEach(s => { let best = 0, bc = Infinity; cls.forEach((c, i) => { const v = bpCost(c, s, info, ctx) + Math.random(); if (v < bc){ bc = v; best = i; } }); cls[best].push(s); });
  /* 같은 성별끼리 바꿔서 더 고르게 */
  for (let it = 0; it < 6; it++){
    let better = false;
    for (let i = 0; i < N; i++) for (let j = i + 1; j < N; j++){
      for (let a = 0; a < cls[i].length; a++) for (let b = 0; b < cls[j].length; b++){
        const x = cls[i][a], y = cls[j][b]; if (x.sex !== y.sex) continue;
        const ci = cls[i].filter(o => o !== x), cj = cls[j].filter(o => o !== y);
        const before = bpCost(ci, x, info, ctx) + bpCost(cj, y, info, ctx);
        const after = bpCost(ci, y, info, ctx) + bpCost(cj, x, info, ctx);
        if (after + 0.01 < before){ cls[i][a] = y; cls[j][b] = x; better = true; }
      }
    }
    if (!better) break;
  }
  const res = {}; cls.forEach((c, i) => c.forEach(s => { res[s.key] = i; }));
  return res;
}
function bpConflicts(res){
  return (bpDoc().sep || []).filter(([a, b]) => res[a] !== undefined && res[a] === res[b]);
}
function renderBanpy(){
  if (S.page !== 'banpy' || S.space !== 'grade') return;
  const box = $('#bp-body'); if (!box) return;
  const ae = document.activeElement; if (ae && box.contains(ae) && ae.matches('input[type=text], input[type=number]')) return;
  const d = bpDoc(), all = bpStudents(), N = bpN(), tags = d.tags || BP_TAGS0, st = d.st || {};
  const can = S.canWrite, dis = can ? '' : 'disabled';
  const byKey = {}; all.forEach(s => { byKey[s.key] = s; });
  const nm = s => s ? `${clsLabel(s.cur + '반')} ${s.name || (s.no + '번')}` : '(없는 학생)';
  if (!all.length){ box.innerHTML = '<p class="empty">반편성을 하려면 먼저 "명부" 탭에 반마다 학생 명부를 넣어 주세요. 성별 칸이 있으면 남녀를 고르게 나눠요.</p>'; return; }
  const res = d.res || {};
  const hasRes = Object.keys(res).length && all.some(s => res[s.key] !== undefined);
  const set = `<div class="bp-set row">
      <label class="f" for="bp-n">새 반 수 <input type="number" id="bp-n" min="2" max="20" value="${N}" ${dis} style="width:70px"></label>
      <label class="f" for="bp-tags">고르게 나눌 표시 <span class="hint">쉼표로 나눠요</span><input type="text" id="bp-tags" value="${esc(tags.join(', '))}" ${dis} style="min-width:240px"></label>
      <span class="grow"></span>
      <button type="button" class="btn primary" data-bp="run" ${dis}>${hasRes ? '다시 나누기' : '반 나누기'}</button>
    </div>
    <p class="hint" style="margin:4px 0 0">성별·지금 반·수준(상중하)·표시한 학생이 반마다 고르게 퍼지고, 떨어뜨릴 학생은 같은 반이 되지 않게 나눠요. 나눈 뒤에 학생을 눌러 직접 옮길 수도 있어요.</p>`;
  const cnt = all.length, m = all.filter(s => s.sex === '남').length, f = all.filter(s => s.sex === '여').length;
  const stuRows = all.map(s => `<tr><td>${esc(clsLabel(s.cur + '반'))}</td><td class="mono">${esc(s.no ?? '')}</td><td>${esc(s.name)}</td><td>${esc(s.sex)}</td>
      <td><select data-bplv="${esc(s.key)}" ${dis} aria-label="${esc(s.name)} 수준"><option value=""></option>${['상', '중', '하'].map(x => `<option ${(st[s.key] || {}).lv === x ? 'selected' : ''}>${x}</option>`).join('')}</select></td>
      ${tags.map(t => `<td class="c"><input type="checkbox" data-bptag="${esc(s.key)}" value="${esc(t)}" ${((st[s.key] || {}).t || []).includes(t) ? 'checked' : ''} ${dis} aria-label="${esc(s.name)} ${esc(t)}"></td>`).join('')}</tr>`).join('');
  const stuTbl = `<details class="bp-sec" ${hasRes ? '' : 'open'}><summary><b>학생 표시하기</b> <span class="hint">${cnt}명 (남 ${m} · 여 ${f}) · 전출한 학생은 빠져요</span></summary>
    <div class="tablewrap bp-stu"><table class="sv-tbl"><thead><tr><th>지금 반</th><th>번호</th><th>이름</th><th>성별</th><th>수준</th>${tags.map(t => `<th>${esc(t)}</th>`).join('')}</tr></thead><tbody>${stuRows}</tbody></table></div></details>`;
  const opt = all.map(s => `<option value="${esc(s.key)}">${esc(nm(s))}</option>`).join('');
  const seps = (d.sep || []).map(([a, b], i) => `<li>${esc(nm(byKey[a]))} ↔ ${esc(nm(byKey[b]))}${can ? IC_X(`data-bpsepdel="${i}"`, false) : ''}</li>`).join('');
  const sepBox = `<details class="bp-sec" ${hasRes ? '' : 'open'}><summary><b>떨어뜨릴 학생</b> <span class="hint">${(d.sep || []).length}쌍</span></summary>
    <div class="row" style="gap:6px;flex-wrap:wrap"><select id="bp-sa" ${dis} aria-label="학생 1"><option value="">학생 고르기</option>${opt}</select><span>↔</span><select id="bp-sb" ${dis} aria-label="학생 2"><option value="">학생 고르기</option>${opt}</select><button type="button" class="btn small" data-bp="sep" ${dis}>추가</button></div>
    <ul class="bp-seps">${seps || '<li class="hint">아직 없어요.</li>'}</ul></details>`;
  let out = '';
  if (hasRes){
    const cls = Array.from({length:N}, () => []);
    all.forEach(s => { const i = res[s.key]; if (i !== undefined && i < N) cls[i].push(s); else (cls.un = cls.un || []).push(s); });
    const bad = bpConflicts(res);
    const col = (c, i) => {
      const mm = c.filter(s => s.sex === '남').length, ff = c.filter(s => s.sex === '여').length;
      const tg = tags.map(t => [t, c.filter(s => ((st[s.key] || {}).t || []).includes(t)).length]).filter(x => x[1]);
      const lv = ['상', '중', '하'].map(x => [x, c.filter(s => (st[s.key] || {}).lv === x).length]).filter(x => x[1]);
      const cur = {}; c.forEach(s => { cur[s.cur] = (cur[s.cur] || 0) + 1; });
      const sorted = c.slice().sort((a, b) => (a.sex < b.sex ? -1 : a.sex > b.sex ? 1 : 0) || a.name.localeCompare(b.name, 'ko'));
      return `<div class="bp-col ${BP.pick && BP.pick !== true ? 'target' : ''}" data-bpcol="${i}"><div class="bp-ch"><input type="text" class="bp-nm" data-bpname="${i}" value="${esc(bpName(i))}" ${dis} aria-label="새 반 이름"><b>${c.length}명</b></div>
        <p class="hint bp-meta">남 ${mm} · 여 ${ff}${lv.length ? ' · ' + lv.map(x => x.join(' ')).join(' ') : ''}${tg.length ? '<br>' + tg.map(x => esc(x[0]) + ' ' + x[1]).join(' · ') : ''}<br>지금 반: ${Object.keys(cur).sort((a, b) => a - b).map(k => `${k}반 ${cur[k]}`).join(' · ')}</p>
        <ul>${sorted.map(s => { const t = (st[s.key] || {}).t || [], lvv = (st[s.key] || {}).lv; const isBad = bad.some(p => p.includes(s.key)); return `<li><button type="button" class="bp-s ${s.sex === '남' ? 'm' : s.sex === '여' ? 'f' : ''} ${BP.pick === s.key ? 'on' : ''} ${isBad ? 'bad' : ''}" data-bps="${esc(s.key)}" ${dis}><span>${esc(s.name)}</span><small>${s.cur}반${lvv ? ' · ' + lvv : ''}${t.length ? ' · ' + esc(t.join('·')) : ''}</small></button></li>`; }).join('')}</ul></div>`;
    };
    out = `<div class="bp-res-h row"><h3 style="margin:0">나눈 결과</h3><span class="hint grow">${BP.pick ? '옮길 반을 누르거나, 바꿀 학생을 누르세요. (Esc로 취소)' : '학생을 누르면 다른 반으로 옮기거나 서로 바꿀 수 있어요.'}</span>
      <button type="button" class="btn small" data-bp="copy">결과 표 복사</button>${can ? '<button type="button" class="btn small danger" data-bp="clear">결과 지우기</button>' : ''}</div>
      ${bad.length ? `<p class="ls-warn">떨어뜨릴 학생이 같은 반이에요: ${bad.map(([a, b]) => esc(nm(byKey[a])) + ' ↔ ' + esc(nm(byKey[b]))).join(', ')}</p>` : ''}
      ${cls.un && cls.un.length ? `<p class="ls-warn">아직 반이 없는 학생 ${cls.un.length}명: ${cls.un.map(s => esc(nm(s))).join(', ')} · "다시 나누기"를 누르거나 학생을 눌러 반을 정해 주세요.</p>` : ''}
      <div class="bp-cols">${cls.map(col).join('')}</div>`;
  }
  const keepOpen = $$('details.bp-sec', box).map(x => x.open), keepTop = ($('.bp-stu', box) || {}).scrollTop || 0;
  box.innerHTML = set + stuTbl + sepBox + out + `<p class="privacy">반편성 표시(수준·특수 등)는 학년 공간 선생님 모두가 볼 수 있어요. 꼭 필요한 표시만 넣고, 반편성이 끝나면 "결과 지우기"로 정리해 주세요.</p>`;
  if (keepOpen.length) $$('details.bp-sec', box).forEach((x, i) => { if (keepOpen[i] !== undefined) x.open = keepOpen[i]; });
  if (keepTop && $('.bp-stu', box)) $('.bp-stu', box).scrollTop = keepTop;
}
function wireBanpy(){
  const box = $('#bp-body');
  box.addEventListener('change', e => {
    if (!S.canWrite) return;
    const t = e.target;
    if (t.id === 'bp-n'){ const n = Math.max(2, Math.min(20, +t.value || 2)); bpSave(d => { d.n = n; }); renderBanpy(); return; }
    if (t.id === 'bp-tags'){ const tags = [...new Set(t.value.split(/[,\n]+/).map(x => x.trim()).filter(Boolean))].slice(0, 8); bpSave(d => { d.tags = tags.length ? tags : BP_TAGS0; }); renderBanpy(); return; }
    if (t.dataset.bplv !== undefined){ const k = t.dataset.bplv; bpSave(d => { d.st = d.st || {}; d.st[k] = Object.assign({}, d.st[k] || {}); if (t.value) d.st[k].lv = t.value; else delete d.st[k].lv; }); return; }
    if (t.dataset.bptag !== undefined){ const k = t.dataset.bptag; bpSave(d => { d.st = d.st || {}; const o = d.st[k] = Object.assign({}, d.st[k] || {}); const s = new Set(o.t || []); t.checked ? s.add(t.value) : s.delete(t.value); o.t = [...s]; }); return; }
    if (t.dataset.bpname !== undefined){ const i = +t.dataset.bpname, v = t.value.trim(); bpSave(d => { const a = (d.names || []).slice(); a[i] = v; d.names = a; }); t.blur(); return; }
  });
  box.addEventListener('focusout', () => setTimeout(() => { const ae = document.activeElement; if (!(ae && box.contains(ae) && ae.matches('input[type=text], input[type=number]'))) renderBanpy(); }, 0));
  box.addEventListener('keydown', e => { if (e.key === 'Enter' && e.target.matches('input[type=text], input[type=number]')){ e.preventDefault(); e.target.blur(); } });
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && BP.pick && S.page === 'banpy'){ BP.pick = null; renderBanpy(); } });
  box.addEventListener('click', e => {
    const sd = e.target.closest('[data-bpsepdel]');
    if (sd){ const i = +sd.dataset.bpsepdel; bpSave(d => { d.sep = (d.sep || []).filter((_, j) => j !== i); }); renderBanpy(); return; }
    const b = e.target.closest('[data-bp]');
    if (b){
      const act = b.dataset.bp;
      if (act === 'copy'){
        const all = bpStudents(), res = bpDoc().res || {}, N = bpN();
        const rows = [['새 반', '번호', '이름', '성별', '지금 반']];
        for (let i = 0; i < N; i++) all.filter(s => res[s.key] === i).sort((a, b) => a.name.localeCompare(b.name, 'ko')).forEach((s, j) => rows.push([bpName(i), j + 1, s.name, s.sex, clsLabel(s.cur + '반')]));
        copyTable(rows, '반편성 결과를 복사했어요. 새 반 번호는 이름 가나다순이에요.'); return;
      }
      if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
      if (act === 'run'){
        if (Object.keys(bpDoc().res || {}).length && !twoStep(b, '직접 옮긴 것도 새로 나눠요. 할까요?')) return;
        const res = bpRun(); BP.pick = null; bpSave(d => { d.res = res; }); renderBanpy();
        const bad = bpConflicts(res).length;
        toast(bad ? `나눴어요. 떨어뜨릴 학생 ${bad}쌍은 맞추지 못했어요. 직접 옮겨 주세요.` : '나눴어요. 반마다 숫자를 확인하고, 필요하면 학생을 눌러 옮겨 주세요.'); return;
      }
      if (act === 'clear'){ if (!twoStep(b, '결과를 지울까요?')) return; bpSave(d => { d.res = {}; }); renderBanpy(); return; }
      if (act === 'sep'){
        const a = $('#bp-sa').value, c = $('#bp-sb').value;
        if (!a || !c || a === c){ toast('서로 다른 학생 둘을 골라 주세요.'); return; }
        bpSave(d => { const s = d.sep || []; if (!s.some(p => p.includes(a) && p.includes(c))) s.push([a, c]); d.sep = s; }); renderBanpy(); return;
      }
    }
    if (!S.canWrite) return;
    const sb = e.target.closest('[data-bps]');
    if (sb){
      const k = sb.dataset.bps;
      if (!BP.pick){ BP.pick = k; renderBanpy(); return; }
      if (BP.pick === k){ BP.pick = null; renderBanpy(); return; }
      const a = BP.pick; BP.pick = null;
      bpSave(d => { const r = Object.assign({}, d.res || {}); const t = r[a]; r[a] = r[k]; r[k] = t; d.res = r; });
      renderBanpy(); toast('두 학생의 반을 바꿨어요.'); return;
    }
    const col = e.target.closest('[data-bpcol]');
    if (col && BP.pick && !e.target.closest('input')){
      const a = BP.pick, i = +col.dataset.bpcol; BP.pick = null;
      bpSave(d => { const r = Object.assign({}, d.res || {}); r[a] = i; d.res = r; });
      renderBanpy(); toast(`${bpName(i)}(으)로 옮겼어요.`);
    }
  });
}

/* ---------- 2. 전입·전출 ---------- */
function moveLog(){
  const out = [];
  for (let n = 1; n <= ROS_MAXC(); n++) ((((S.rosG || {})['c' + n] || {}).students) || []).forEach(s => {
    if (s.inDate) out.push({d:s.inDate, t:'in', n, s});
    if (s.outDate) out.push({d:s.outDate, t:'out', n, s});
  });
  return out.sort((a, b) => a.d < b.d ? 1 : a.d > b.d ? -1 : 0);
}
function moveSummaryHtml(){
  const rows = []; const T = {m:0, f:0, all:0, i:0, o:0};
  for (let n = 1; n <= ROS_MAXC(); n++){
    const all = ((((S.rosG || {})['c' + n] || {}).students) || []).filter(s => s.name || s.no != null);
    const act = all.filter(s => !s.outDate);
    const r = {m:act.filter(s => s.sex === '남').length, f:act.filter(s => s.sex === '여').length, all:act.length, i:all.filter(s => s.inDate).length, o:all.filter(s => s.outDate).length};
    Object.keys(T).forEach(k => { T[k] += r[k]; });
    rows.push([clsLabel(n + '반'), r.m, r.f, r.all, r.i, r.o]);
  }
  rows.push(['합계', T.m, T.f, T.all, T.i, T.o]);
  return rows;
}

ROS.g = makeRoster('g'); ROS.m = makeRoster('m');
wireSurvey(); wireBanpy();

/* ---------- classroom tools ---------- */
const T = {tool:'morn', total:300, remain:300, running:false, iv:null, end:0, pool:null, hist:[], seats:null};
const lsGet = (k, d) => { try { const v = localStorage.getItem(k); return v ? JSON.parse(v) : d; } catch (e){ return d; } };
const lsSet = (k, v) => { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e){} };
function showTool(name){
  const jdm = isJD();
  ['morn', 'note'].forEach(t => { const bt = document.querySelector(`[data-tool="${t}"]`); if (bt) bt.hidden = jdm; });
  if (jdm && (name === 'morn' || name === 'note')) name = 'timer';
  T.tool = name;
  $$('#tool-tabs button').forEach(b => b.setAttribute('aria-pressed', b.dataset.tool === name));
  ['morn', 'note', 'timer', 'pick', 'order', 'dice', 'seat', 'score'].forEach(t => { $('#tool-' + t).hidden = t !== name; });
  if (name === 'note') renderNoteTool();
  if (name === 'dice') diceInfo();
  if (name === 'morn') renderMorning(true);
  if (name === 'pick' || name === 'order') renderOut();
  if (name === 'pick') pickInfo();
  if (name === 'seat') loadSeatRules();
  if (name === 'score') renderTeams();
}
function rosterForTools(){
  const r = S.profile.roster || [];
  if (r.length) return r.map(x => ({no:x.no, name:x.name || `${x.no}번`, sex:x.sex}));
  return Array.from({length:24}, (_, i) => ({no:i + 1, name:`${i + 1}번`}));
}
const shuffle = a => { const x = a.slice(); for (let i = x.length - 1; i > 0; i--){ const j = Math.floor(Math.random() * (i + 1)); [x[i], x[j]] = [x[j], x[i]]; } return x; };
function timerDraw(){
  const s = Math.max(0, Math.ceil(T.remain));
  if (!$('#timer-face .tf-in')) $('#timer-face').textContent = `${pad(Math.floor(s / 60))}:${pad(s % 60)}`;
  $('#timer-go').textContent = T.running ? '잠깐 멈춤' : (T.remain < T.total && T.remain > 0 ? '이어서' : '시작');
  /* 이름 없이 시작하면 이름 칸을 숨기고 숫자만 (처음으로·맞추기 하면 다시 보여요) */
  const lb = $('#timer-label'); if (lb) lb.classList.toggle('ghost', !lb.value.trim() && (T.running || T.remain < T.total));
}
function timerSet(sec){ clearInterval(T.iv); T.running = false; T.total = T.remain = sec; $('#timer-face').classList.remove('ring'); $('#timer-done').textContent = ''; timerDraw(); }
/* 끝 소리: 시작 버튼을 누를 때 소리 장치를 깨워 두고, 끝나면 그걸로 울려요 (브라우저가 저절로 나는 소리를 막아서) */
let tAC = null;
function tAudio(){ try { tAC = tAC || new (window.AudioContext || window.webkitAudioContext)(); if (tAC.state === 'suspended') tAC.resume(); } catch (e){ tAC = null; } return tAC; }
const TSND = (() => { try { return localStorage.getItem('gyomu.timerSnd') || 'chime'; } catch (e){ return 'chime'; } })();
const T_VOL = 0.7; /* 끝 소리 크기 (1 = 처음 크기) */
function tone(ac, f, t, dur, vol, type){
  const o = ac.createOscillator(), g = ac.createGain(); o.type = type || 'sine'; o.frequency.value = f; o.connect(g); g.connect(ac.destination);
  const t0 = ac.currentTime + t; g.gain.setValueAtTime(.0001, t0); g.gain.exponentialRampToValueAtTime(vol * T_VOL, t0 + .02); g.gain.exponentialRampToValueAtTime(.0001, t0 + dur);
  o.start(t0); o.stop(t0 + dur + .05);
}
function beep(kind){
  kind = kind || ($('#timer-snd') ? $('#timer-snd').value : 'chime'); if (kind === 'off') return;
  const ac = tAudio(); if (!ac) return;
  if (kind === 'beep') [0, .35, .7].forEach(t => tone(ac, 880, t, .28, .3, 'square'));
  else if (kind === 'bell') [0, 1.2].forEach(t => { tone(ac, 1318, t, 1.1, .35); tone(ac, 1976, t, .8, .12); tone(ac, 659, t, 1.1, .15); });
  else [0, 1.6].forEach(r => [[784, 0], [659, .38], [523, .76]].forEach(([f, t]) => tone(ac, f, r + t, .7, .32, 'triangle')));
}
$('#timer-go').onclick = () => {
  if (T.running){ clearInterval(T.iv); T.running = false; timerDraw(); return; }
  if (T.remain <= 0) T.remain = T.total;
  $('#timer-face').classList.remove('ring'); $('#timer-done').textContent = ''; tAudio();
  T.running = true; T.end = Date.now() + T.remain * 1000;
  T.iv = setInterval(() => {
    T.remain = (T.end - Date.now()) / 1000;
    if (T.remain <= 0){ T.remain = 0; clearInterval(T.iv); T.running = false; $('#timer-face').classList.add('ring'); const lb = $('#timer-label').value.trim(); $('#timer-done').textContent = lb ? `${lb} 시간 끝!` : '시간 끝!'; beep(); }
    timerDraw();
  }, 200);
  timerDraw();
};
$('#timer-reset').onclick = () => timerSet(T.total);
$('#timer-snd').value = TSND;
$('#timer-snd').onchange = () => { try { localStorage.setItem('gyomu.timerSnd', $('#timer-snd').value); } catch (e){} beep(); };
$('#timer-try').onclick = () => beep();
try { $('#timer-label').value = localStorage.getItem('gyomu.timerLabel') || ''; } catch (e){}
$('#timer-label').addEventListener('input', () => { try { localStorage.setItem('gyomu.timerLabel', $('#timer-label').value); } catch (e){} });
$('#timer-label').addEventListener('keydown', e => { if (e.key === 'Enter' && !e.isComposing){ e.preventDefault(); $('#timer-label').blur(); } });
/* 큰 숫자를 눌러 바로 고쳐요: 7 → 7분, 2:30 → 2분 30초, 1분 30초도 돼요 */
function tParse(v){
  v = String(v || '').trim().replace(/\s+/g, ''); if (!v) return null;
  let m = v.match(/^(\d{1,3}):(\d{1,2})$/); if (m) return +m[1] * 60 + +m[2];
  m = v.match(/^(?:(\d{1,3})분)?(?:(\d{1,3})초)?$/); if (m && (m[1] || m[2])) return (+m[1] || 0) * 60 + (+m[2] || 0);
  m = v.match(/^\d{1,3}$/); if (m) return +v * 60;
  return null;
}
function tEdit(){
  const f = $('#timer-face'); if (f.querySelector('.tf-in')) return;
  const was = T.running; if (was){ clearInterval(T.iv); T.running = false; }
  const s = Math.max(0, Math.ceil(T.remain)), cur = `${pad(Math.floor(s / 60))}:${pad(s % 60)}`;
  f.classList.remove('ring'); f.innerHTML = `<input class="tf-in" type="text" inputmode="numeric" value="${cur}" aria-label="타이머 시간 (분 또는 분:초)">`;
  const inp = f.querySelector('input'); inp.focus(); inp.select();
  let done = false;
  const fin = ok => {
    if (done) return; done = true;
    const sec = ok ? tParse(inp.value) : null;
    f.textContent = '';
    if (ok && sec == null) toast('예: 7 (7분), 2:30 (2분 30초)처럼 적어 주세요.');
    if (sec != null && sec > 0 && sec <= 180 * 60){ timerSet(sec); if (was) $('#timer-go').click(); }
    else { timerDraw(); if (was) $('#timer-go').click(); }
  };
  inp.addEventListener('keydown', e => { if (e.isComposing) return; if (e.key === 'Enter'){ e.preventDefault(); fin(true); } else if (e.key === 'Escape'){ e.preventDefault(); fin(false); } });
  inp.addEventListener('blur', () => fin(true));
}
$('#timer-face').addEventListener('click', e => { if (!e.target.closest('.tf-in')) tEdit(); });
$('#timer-face').addEventListener('keydown', e => { if ((e.key === 'Enter' || e.key === ' ') && e.target === $('#timer-face')){ e.preventDefault(); tEdit(); } });
const sxOf = id => (($(`#${id} [aria-pressed="true"]`) || {}).dataset || {}).sx || 'all';
['pick-sx', 'order-sx'].forEach(id => $('#' + id).addEventListener('click', e => { const b = e.target.closest('[data-sx]'); if (!b) return; $$(`#${id} button`).forEach(x => x.setAttribute('aria-pressed', x === b)); if (id === 'pick-sx'){ T.pool = null; pickInfo(); } }));
/* 오늘 빼는 학생: 결석으로 적힌 학생은 저절로, 나머지는 눌러서 (오늘만 기억) */
const TOUT = (() => { try { const v = JSON.parse(localStorage.getItem('gyomu.toolOut') || 'null'); if (v && v.day === ymd(today())) return {day:v.day, off:new Set(v.off || []), on:new Set(v.on || [])}; } catch (e){} return {day:ymd(today()), off:new Set(), on:new Set()}; })();
function toutSave(){ try { localStorage.setItem('gyomu.toolOut', JSON.stringify({day:TOUT.day, off:[...TOUT.off], on:[...TOUT.on]})); } catch (e){} }
function absentToday(){ const k = ymd(today()), out = new Set(); try { const ix = attIndex(); rosterForTools().forEach(r => { const a = ix[r.no + '|' + k]; if (a && a.kind === '결석') out.add(r.no); }); } catch (e){} return out; }
function isOut(no){ if (TOUT.day !== ymd(today())){ TOUT.day = ymd(today()); TOUT.off.clear(); TOUT.on.clear(); } return TOUT.off.has(no) || (absentToday().has(no) && !TOUT.on.has(no)); }
function renderOut(){
  const ab = absentToday(), all = rosterForTools(), outN = all.filter(r => isOut(r.no)).length;
  ['pick', 'order'].forEach(k => {
    const box = $(`#${k}-out`); if (!box) return;
    $('summary', box).textContent = outN ? `오늘 빼는 학생 ${outN}명 (${all.filter(r => isOut(r.no)).map(r => r.name).join(', ')})` : '오늘 빼는 학생 고르기 (결석·안 하는 학생)';
    $('.out-chips', box).innerHTML = all.map(r => `<button type="button" class="chip out-chip ${isOut(r.no) ? 'off' : ''}" data-out="${r.no}" aria-pressed="${isOut(r.no)}">${esc(r.name)}${ab.has(r.no) ? ' <small>결석</small>' : ''}</button>`).join('');
  });
}
document.addEventListener('click', e => {
  const b = e.target.closest && e.target.closest('[data-out]'); if (!b) return;
  const no = +b.dataset.out, now = isOut(no), ab = absentToday().has(no);
  if (now){ TOUT.off.delete(no); if (ab) TOUT.on.add(no); } else { TOUT.on.delete(no); if (!ab) TOUT.off.add(no); }
  toutSave();
  if (T.pool){ T.pool = T.pool.filter(x => !isOut(x.no)); if (now){ const r = rosterForTools().find(x => x.no === no); if (r && !T.pool.some(x => x.no === no) && !(T.hist || []).some(h => h.no === r.no)) T.pool.push(r); } }
  renderOut(); pickInfo();
});
/* 뽑기 결과: 이름으로 / 번호로 */
let PSHOW = (() => { try { return localStorage.getItem('gyomu.pickShow') === 'no' ? 'no' : 'name'; } catch (e){ return 'name'; } })();
const pLab = x => PSHOW === 'no' ? `${x.no}번` : (x.name || `${x.no}번`);
function pickShowSync(){ $$('#pick-show [data-ps]').forEach(b => b.setAttribute('aria-pressed', String(b.dataset.ps === PSHOW))); }
pickShowSync();
$('#pick-show').addEventListener('click', e => {
  const b = e.target.closest('[data-ps]'); if (!b) return; PSHOW = b.dataset.ps; try { localStorage.setItem('gyomu.pickShow', PSHOW); } catch (er){}
  pickShowSync(); if (T.last && T.last.length) $('#pick-face').innerHTML = T.last.map(x => `<span>${esc(pLab(x))}</span>`).join(''); pickInfo();
});
function poolFor(sx){ const all = rosterForTools().filter(r => !isOut(r.no)); if (sx === 'all') return all; return all.filter(r => r.sex === sx); }
function pickInfo(){
  const sx = sxOf('pick-sx'), all = poolFor(sx);
  if (!T.pool) T.pool = all.slice();
  T.pool = T.pool.filter(x => !isOut(x.no));
  const noSex = sx !== 'all' && !rosterForTools().some(r => r.sex);
  $('#pick-info').textContent = noSex ? '명부에 성별이 없어요. 학생명부 탭에서 성별을 넣으면 여자만·남자만 뽑을 수 있어요.' : (S.profile.roster || []).length ? `남은 학생 ${T.pool.length}명 / ${all.length}명${sx !== 'all' ? ` (${sx}자만)` : ''}` : `명단이 없어서 1~24번으로 뽑아요. 학생명부 탭에서 바꿀 수 있어요.`;
  T.hist = (T.hist || []).filter(h => h && typeof h === 'object');
  $('#pick-hist').innerHTML = T.hist.length ? `<span class="pk-t">이미 뽑힌 학생</span>${T.hist.map(h => `<span class="pk">${esc(pLab(h))}</span>`).join('')}` : '';
}
$('#pick-go').onclick = () => {
  const norep = $('#pick-norep').checked, sx = sxOf('pick-sx');
  const want = Math.max(1, Math.min(30, parseInt($('#pick-n').value, 10) || 1));
  if (!T.pool || !T.pool.length) T.pool = poolFor(sx);
  const src = norep ? T.pool : poolFor(sx);
  if (!src.length){ toast(sx !== 'all' ? `${sx}자 학생이 없어요. 명부에 성별을 넣어 주세요.` : '뽑을 학생이 없어요.'); return; }
  const n = Math.min(want, src.length);
  const face = $('#pick-face'); face.classList.toggle('many', n > 1); face.style.setProperty('--n', n);
  let k = 0;
  const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  const show = list => { face.innerHTML = list.map(x => `<span>${esc(pLab(x))}</span>`).join(''); };
  const finish = () => {
    const got = shuffle(src).slice(0, n);
    show(got);
    if (norep) T.pool = T.pool.filter(x => !got.some(g => g.no === x.no));
    T.last = got; T.hist = got.map(g => ({no:g.no, name:g.name})).concat(T.hist).slice(0, 40); pickInfo();
    if (want > n) toast(`남은 학생이 ${n}명뿐이라 ${n}명만 뽑았어요.`);
  };
  if (reduce){ finish(); return; }
  const iv = setInterval(() => { show(shuffle(src).slice(0, n)); if (++k > 12){ clearInterval(iv); finish(); } }, 60);
};
$('#pick-reset').onclick = () => { T.pool = null; T.hist = []; T.last = null; $('#pick-face').textContent = '?'; $('#pick-face').classList.remove('many'); pickInfo(); };
/* 주사위 */
const DICE = {left:null, hist:[]};
const PIPS = {1:[5], 2:[1, 9], 3:[1, 5, 9], 4:[1, 3, 7, 9], 5:[1, 3, 5, 7, 9], 6:[1, 3, 4, 6, 7, 9]};
function dieHtml(v, max){ return max <= 6 ? `<div class="die pips" aria-label="${v}">${PIPS[v].map(i => { const c = (i - 1) % 3, r = Math.floor((i - 1) / 3); return `<i style="left:${14 + c * 27}%;top:${14 + r * 27}%"></i>`; }).join('')}</div>` : `<div class="die num">${v}</div>`; }
const diceRep = () => ($('#dice-rep [aria-pressed="true"]') || {dataset:{rep:'1'}}).dataset.rep === '1';
const diceMax = () => Math.max(2, Math.min(40, parseInt($('#dice-max').value, 10) || 6));
function diceInfo(){
  const max = diceMax();
  if (!diceRep()){ if (!DICE.left || DICE.max !== max) { DICE.left = Array.from({length:max}, (_, i) => i + 1); DICE.max = max; } $('#dice-info').textContent = DICE.left.length ? `남은 숫자 ${DICE.left.join(', ')}` : '숫자를 다 썼어요. "다시 처음부터"를 누르세요.'; }
  else $('#dice-info').textContent = `1부터 ${max}까지 나와요. 같은 숫자가 또 나올 수 있어요.`;
  $('#dice-hist').innerHTML = DICE.hist.map(h => `<span class="chip">${h}</span>`).join('');
  if (!$('#dice-row').innerHTML) $('#dice-row').innerHTML = dieHtml(Math.min(6, max), max);
}
$('#dice-rep').addEventListener('click', e => { const b = e.target.closest('[data-rep]'); if (!b) return; $$('#dice-rep button').forEach(x => x.setAttribute('aria-pressed', x === b)); DICE.left = null; diceInfo(); });
['#dice-max', '#dice-n'].forEach(id => $(id).addEventListener('change', () => { DICE.left = null; $('#dice-row').innerHTML = ''; diceInfo(); }));
$('#dice-go').onclick = () => {
  const max = diceMax(), rep = diceRep();
  let n = Math.max(1, Math.min(12, parseInt($('#dice-n').value, 10) || 1));
  if (!rep){ diceInfo(); if (!DICE.left.length){ toast('숫자를 다 썼어요. "다시 처음부터"를 누르세요.'); return; } n = Math.min(n, DICE.left.length); }
  const roll = () => rep ? Array.from({length:n}, () => 1 + Math.floor(Math.random() * max)) : shuffle(DICE.left).slice(0, n);
  const row = $('#dice-row'); let k = 0;
  const finish = () => {
    const got = roll(); row.innerHTML = got.map(v => dieHtml(v, max)).join(''); row.classList.remove('rolling');
    if (!rep) DICE.left = DICE.left.filter(v => !got.includes(v));
    DICE.hist = [got.join(' · ')].concat(DICE.hist).slice(0, 30); diceInfo();
  };
  if (window.matchMedia('(prefers-reduced-motion: reduce)').matches){ finish(); return; }
  row.classList.add('rolling');
  const iv = setInterval(() => { row.innerHTML = Array.from({length:n}, () => dieHtml(1 + Math.floor(Math.random() * Math.min(max, max)), max)).join(''); if (++k > 10){ clearInterval(iv); finish(); } }, 70);
};
$('#dice-reset').onclick = () => { DICE.left = null; DICE.hist = []; $('#dice-row').innerHTML = ''; diceInfo(); };
/* 순서 정하기 */
function renderOrder(){
  const list = T.order || [], n = T.shown || 0;
  $('#order-list').innerHTML = list.slice(0, n).map((r, i) => `<li class="${i === n - 1 && n < list.length + 1 && T.oneByOne ? 'new' : ''}"><b>${i + 1}</b>${esc(r.name)}</li>`).join('');
  $('#order-next').hidden = !(T.oneByOne && n < list.length);
  $('#order-next').textContent = `다음 (${n}/${list.length})`;
}
$('#order-go').onclick = () => {
  const sx = sxOf('order-sx'); const src = poolFor(sx);
  if (!src.length){ toast(sx !== 'all' ? `${sx}자 학생이 없어요. 명부에 성별을 넣어 주세요.` : '학생이 없어요.'); return; }
  T.order = shuffle(src); T.oneByOne = $('#order-one').checked;
  T.shown = T.oneByOne ? 1 : T.order.length; renderOrder();
};
$('#order-next').onclick = () => { T.shown = Math.min((T.order || []).length, (T.shown || 0) + 1); renderOrder(); };

/* 자리 바꾸기 */
const SEATDOC = () => `data/users/${S.uid}/seat`;
const nums = t => (t || '').match(/\d{1,3}/g) || [];
const pairsOf = t => (t || '').split('\n').map(l => nums(l).map(Number)).filter(p => p.length >= 2).map(p => [p[0], p[1]]);
function seatRules(){ return {together:pairsOf($('#sr-together').value), apart:pairsOf($('#sr-apart').value), front:nums($('#sr-front').value).map(Number)}; }
function seatState(){ return {cols:$('#seat-cols').value, pairs:$('#seat-pairs').checked, mix:$('#seat-mix').checked, together:$('#sr-together').value, apart:$('#sr-apart').value, front:$('#sr-front').value, last:(T.seats || []).map(r => r ? r.no : null)}; }
function applySeatState(st){
  if (!st) return;
  if (st.cols) $('#seat-cols').value = st.cols;
  $('#seat-pairs').checked = st.pairs !== false; $('#seat-mix').checked = !!st.mix;
  $('#sr-together').value = st.together || ''; $('#sr-apart').value = st.apart || ''; $('#sr-front').value = st.front || '';
  if (Array.isArray(st.last) && st.last.length){
    const by = {}; rosterForTools().forEach(r => { by[r.no] = r; });
    const list = st.last.map(n => n == null ? null : by[n] || null);
    if (list.filter(Boolean).length) T.seats = list;
  }
}
async function loadSeatRules(){
  if (T.seatLoaded){ renderSeats(T.seats || rosterForTools()); return; }
  T.seatLoaded = true;
  let st = lsGet('seat-state', null);
  if (S.db && S.uid){ try { const snap = await S.db.doc(SEATDOC()).get(); if (snap.exists) st = snap.data(); } catch (e) {} }
  applySeatState(st);
  renderSeats(T.seats || rosterForTools());
}
function saveSeatState(){
  const st = seatState(); lsSet('seat-state', st);
  if (S.db && S.uid) queueSet(SEATDOC(), () => st, false);
}
function seatGeom(n){
  const C = Math.max(2, Math.min(10, parseInt($('#seat-cols').value, 10) || 6));
  return {C, R:Math.ceil(n / C)};
}
function seatScore(arr, C, rules, opt){
  const pos = {}; arr.forEach((r, i) => { if (r) pos[r.no] = i; });
  const rc = i => [Math.floor(i / C), i % C];
  const desk = i => { const [r, c] = rc(i); return r * 100 + Math.floor(c / 2); };
  const adj = (i, j) => { const [a, b] = rc(i), [c, d] = rc(j); return (a === c && Math.abs(b - d) === 1) || (b === d && Math.abs(a - c) === 1); };
  const mates = (i, j) => opt.pairs ? desk(i) === desk(j) && i !== j : (rc(i)[0] === rc(j)[0] && Math.abs(i - j) === 1);
  let hard = 0, soft = 0; const bad = new Set();
  rules.together.forEach(([x, y]) => { if (pos[x] == null || pos[y] == null) return; if (!mates(pos[x], pos[y])){ hard++; bad.add(x); bad.add(y); } });
  rules.apart.forEach(([x, y]) => { if (pos[x] == null || pos[y] == null) return; if (adj(pos[x], pos[y]) || mates(pos[x], pos[y])){ hard++; bad.add(x); bad.add(y); } });
  const frontRows = Math.max(1, Math.ceil(rules.front.filter(n => pos[n] != null).length / C));
  rules.front.forEach(n => { if (pos[n] == null) return; if (rc(pos[n])[0] >= frontRows){ hard++; bad.add(n); } });
  if (opt.mix) for (let i = 0; i < arr.length; i++){ const j = opt.pairs ? (i % 2 === 0 ? i + 1 : -1) : i + 1; if (j < 0 || j >= arr.length || rc(i)[0] !== rc(j)[0]) continue; const a = arr[i], b = arr[j]; if (a && b && a.sex && b.sex && a.sex === b.sex) soft++; }
  return {score:hard * 100 + soft, hard, bad};
}
function arrangeSeats(){
  const list = rosterForTools(), rules = seatRules(), opt = {pairs:$('#seat-pairs').checked, mix:$('#seat-mix').checked};
  const {C, R} = seatGeom(list.length);
  const slots = R * C;
  let best = null;
  for (let restart = 0; restart < 12; restart++){
    const arr = shuffle(list.concat(Array(slots - list.length).fill(null)));
    let cur = seatScore(arr, C, rules, opt);
    for (let k = 0; k < 2500 && cur.score > 0; k++){
      const i = Math.floor(Math.random() * slots), j = Math.floor(Math.random() * slots); if (i === j) continue;
      [arr[i], arr[j]] = [arr[j], arr[i]];
      const nx = seatScore(arr, C, rules, opt);
      if (nx.score <= cur.score) cur = nx; else [arr[i], arr[j]] = [arr[j], arr[i]];
    }
    if (!best || cur.score < best.res.score) best = {arr:arr.slice(), res:cur};
    if (best.res.score === 0) break;
  }
  return best;
}
function renderSeats(list, res){
  const n = list.length, {C} = seatGeom(n);
  const pairs = $('#seat-pairs').checked;
  T.seats = list;
  const flip = $('#tool-seat').classList.contains('flip');
  const cells = list.map((r, i) => ({r, i}));
  const shown = flip ? cells.slice().reverse() : cells;
  $('#seats').style.setProperty('--cols', C);
  const bad = (res && res.bad) || new Set();
  $('#seats').innerHTML = shown.map(({r, i}, k) => {
    const c = k % C;
    const pr = pairs && c % 2 === 0 && c < C - 1 ? '' : (pairs && c % 2 === 1 && c < C - 1 ? 'pr' : '');
    if (!r) return `<div class="seat empty ${pr}" aria-hidden="true"></div>`;
    return `<div class="seat ${r.sex === '여' ? 'f' : r.sex === '남' ? 'm' : ''} ${pr} ${bad.has(r.no) ? 'bad' : ''}"><span class="no">${r.no}</span>${esc(r.name)}</div>`;
  }).join('');
}
$('#seat-go').onclick = () => {
  const best = arrangeSeats();
  renderSeats(best.arr, best.res);
  $('#seat-msg').textContent = best.res.hard ? `조건 ${best.res.hard}개를 지키지 못했어요. 빨간 테두리 학생을 확인해 주세요. 한 줄 자리 수를 바꾸거나 조건을 줄이면 지키기 쉬워져요.` : (seatRules().together.length + seatRules().apart.length + seatRules().front.length ? '조건을 모두 지켰어요.' : '');
  saveSeatState();
};
['#seat-cols', '#seat-pairs', '#seat-mix'].forEach(id => $(id).addEventListener('change', () => { renderSeats(T.seats && T.seats.length ? T.seats.filter(Boolean).concat() : rosterForTools()); saveSeatState(); }));
['#sr-together', '#sr-apart', '#sr-front'].forEach(id => $(id).addEventListener('change', saveSeatState));
$('#seat-rules-btn').onclick = () => { const p = $('#seat-rules'); p.hidden = !p.hidden; $('#seat-rules-btn').setAttribute('aria-expanded', !p.hidden); };
$('#seat-flip').onclick = () => { const on = $('#tool-seat').classList.toggle('flip'); $('#seat-flip').setAttribute('aria-pressed', on); $('#seat-flip').textContent = on ? '학생 쪽에서 보기' : '교사 쪽에서 보기'; renderSeats(T.seats || rosterForTools()); };
$('#seat-print').onclick = () => {
  const flip = $('#tool-seat').classList.contains('flip');
  const C = seatGeom((T.seats || []).length).C;
  const board = '<div style="border:1px solid #000;text-align:center;padding:6px;margin:8mm auto;width:50%;font-weight:700">교탁 · 칠판</div>';
  const grid = `<div style="display:grid;grid-template-columns:repeat(${C},1fr);gap:6px">${$('#seats').innerHTML}</div>`;
  printDoc(`<div class="pdoc"><h1 style="font-size:18pt">${esc((S.settings.gradeName || '') + ' ' + (S.profile.myClass || ''))} 자리 배치도</h1>${flip ? grid + board : board + grid}</div>`);
};

function teamsState(){
  const n = Math.max(2, Math.min(8, parseInt($('#score-n').value, 10) || 4));
  let st = lsGet('score-teams', []);
  while (st.length < n) st.push({name:`${st.length + 1}모둠`, pts:0});
  return st.slice(0, n);
}
function renderTeams(){
  const st = teamsState(); const max = Math.max(...st.map(t => t.pts));
  $('#teams').innerHTML = st.map((t, i) => `<div class="team ${max > 0 && t.pts === max ? 'lead' : ''}">
    <input type="text" id="team-name-${i}" data-team="${i}" value="${esc(t.name)}" aria-label="${i + 1}번째 모둠 이름">
    <div class="pts">${t.pts}</div>
    <div class="row"><button type="button" class="btn" data-pts="${i}" data-d="-1" aria-label="1점 빼기">−1</button><button type="button" class="btn primary" data-pts="${i}" data-d="1" aria-label="1점 더하기">+1</button></div></div>`).join('');
}
$('#teams').addEventListener('click', e => {
  const b = e.target.closest('[data-pts]'); if (!b) return;
  const st = teamsState(); st[+b.dataset.pts].pts += +b.dataset.d; lsSet('score-teams', st); renderTeams();
});
$('#teams').addEventListener('change', e => {
  const inp = e.target.closest('[data-team]'); if (!inp) return;
  const st = teamsState(); st[+inp.dataset.team].name = inp.value.trim() || `${+inp.dataset.team + 1}모둠`; lsSet('score-teams', st);
});
$('#score-n').addEventListener('change', renderTeams);
$('#score-reset').onclick = () => { const st = teamsState().map(t => Object.assign(t, {pts:0})); lsSet('score-teams', st); renderTeams(); };
/* 교실 도구는 사용 안내처럼 새 창으로 열어요 (구글 웹 앱에서). 새 창을 못 열면 지금처럼 이 화면 위에 열어요. */
const TOOLS_ONLY = { on:false };
function openToolsHere(t){ $('#tools').hidden = false; showTool(t || T.tool); timerDraw(); }
$('#open-tools').onclick = () => {
  const w = window.__gasWho || {}, base = (w.appUrl && /\/(exec|dev)$/.test(w.appUrl)) ? w.appUrl : '';
  if (window.gasRun && base && !TOOLS_ONLY.on){
    /* 구글 계정이 여러 개 로그인돼 있어도 지금 계정으로 열리게 authuser를 붙여요 */
    const win = window.open(base + '?tools=' + encodeURIComponent(T.tool || 'morn') + (w.email ? '&authuser=' + encodeURIComponent(w.email) : ''), '_blank'); /* 누를 때마다 새 창 (아침 안내 창은 그대로 두고 타이머 등을 하나 더) */
    if (win){ try { win.focus(); } catch (e){} return; }
  }
  openToolsHere();
};
/* 새 창으로 열린 교실 도구: 도구만 꽉 차게, 닫기는 창 닫기 */
setTimeout(() => { try { if (window.google && google.script && google.script.url) google.script.url.getLocation(l => {
  const t = ((l && l.parameter) || {}).tools; if (!t) return;
  TOOLS_ONLY.on = true; document.body.classList.add('tools-only'); $('#tools-home').hidden = false; document.title = '교실 도구 · ' + document.title;
  openToolsHere(['morn', 'note', 'timer', 'pick', 'order', 'dice', 'seat', 'score'].includes(t) ? t : 'morn');
}); } catch (e){} }, 0);
/* 새 창 교실 도구(아침 안내 등)에서 교무수첩 첫 화면을 새 창으로 열어요 */
$('#tools-home').onclick = () => {
  const w = window.__gasWho || {}, base = (w.appUrl && /\/(exec|dev)$/.test(w.appUrl)) ? w.appUrl : '';
  if (base && window.open(base + (w.email ? '?authuser=' + encodeURIComponent(w.email) : ''), '_blank')) return;
  $('#tools').hidden = true; document.body.classList.remove('tools-only'); TOOLS_ONLY.on = false; $('#tools-home').hidden = true;
};
$('#tools-close').onclick = async () => { if (TOOLS_ONLY.on){ try { window.top.close(); } catch (e){} try { window.close(); } catch (e){} } $('#tools').hidden = true; try { if (document.fullscreenElement) await document.exitFullscreen(); } catch (e) {} };
$('#tools-full').onclick = () => { const on = $('#tools').classList.toggle('focus'); $('#tools-full').textContent = on ? '도구 줄 보이기' : '전체 화면'; };

document.addEventListener('keydown', e => { if (e.key === 'Escape'){ if (!$('#big').hidden) $('#big-close').click(); else if (!$('#tools').hidden && $$('.overlay').every(o => o.hidden)) $('#tools-close').click(); else closeDlgs(); } });
$$('.overlay').forEach(o => o.addEventListener('click', e => { if (e.target === o) closeDlgs(); }));
/* 떠 있는 작은 창(명부 칸 정리 등)은 바깥을 누르거나 Esc를 누르면 닫혀요 */
document.addEventListener('click', e => { if (!e.target.isConnected) return; $$('details.ros-cols[open]').forEach(d => { if (!d.contains(e.target)) d.open = false; }); });
document.addEventListener('keydown', e => { if (e.key === 'Escape') $$('details.ros-cols[open]').forEach(d => { d.open = false; const sm = d.querySelector('summary'); if (sm) sm.focus(); }); });
/* 요즘 앱처럼: 오른쪽 위 ×로 닫기, 글칸에서 Ctrl+Enter면 저장하고 닫기 */
$$('.overlay > .dlg').forEach(d => { if (d.querySelector(':scope > .dlg-x')) return; const x = document.createElement('button'); x.type = 'button'; x.className = 'dlg-x'; x.setAttribute('data-close', ''); x.setAttribute('aria-label', '닫기'); x.textContent = '×'; d.prepend(x); });
document.addEventListener('keydown', e => { if (e.key !== 'Enter' || !(e.ctrlKey || e.metaKey)) return; const f = e.target.closest && e.target.closest('form.dlg'); if (f){ e.preventDefault(); f.requestSubmit(); } });
window.addEventListener('hashchange', () => applyRoute(routeOf(location.hash)));

window.__parse = parseLine; window.__cat = inferCat; window.__att = inferAtt;
$('#note-done-btn').onclick = () => { S.notesDoneOpen = !S.notesDoneOpen; renderNotesDone(); };

$('#me-class').onclick = () => { if (!S.uid || S.arc) return; S.clsAsk = !S.clsAsk || (!S.profile.myClass && !isJD()); renderHeader(); if (S.clsAsk) $('#cls-ask-sel').focus(); };
$('#cls-ask-form').addEventListener('submit', e => {
  e.preventDefault(); const t = $('#cls-ask-txt').value.trim(); if (!t){ $('#cls-ask-txt').focus(); return; }
  setMyClass(clsCanon(t)); $('#cls-ask-txt').value = '';
});
$('#cls-ask-sel').addEventListener('change', () => setMyClass($('#cls-ask-sel').value));
function setMyClass(v){
  if (!S.uid || !v) return;
  S.profile.myClass = v; S.profile.role = ''; S.clsAsk = false; saveProfile(); if (S.space === 'me') applyRoute(S.route);
  if ($('#r-class')) $('#r-class').value = v;
  let pulled = 0;
  try { const n = clsNo(v); const st = n ? gradeClass(n).students : []; if (n && !(S.profile.roster || []).length && st.length){ rosterGradeToMine(n); pulled = st.length; } } catch (e){}
  rosterAutoSync('grade'); renderHeader(); renderTasks(); renderToday(); if (S.space === 'me') renderMe();
  const L = clsLabel(v);
  if (pulled) toast(`${L} 선생님으로 정하고, 학년 명부에서 우리 반 학생 ${pulled}명을 가져왔어요.`);
  else if (!clsNo(v)) toast(`${L} 선생님으로 정했어요. 학년 설정의 "반 이름"에 ${L}을 넣어 두면 학년 명부·학년 일정과도 이어져요.`);
  else toast(`${L} 선생님으로 정했어요. 제목의 반 이름을 누르면 바꿀 수 있어요.`);
}

/* ---------- 위쪽 탭 이름 바꾸기 (오른쪽 클릭 · 두 번 클릭) ---------- */
function pgName(space, r, n){ const m = space === 'me' ? (S.profile.pageNames || {}) : (S.settings.pageNames || {}); return m[r] || n; }
function startRename(a){
  const key = a.dataset.ren; if (!key || S.arc) return;
  const isMe = S.space === 'me';
  if (isMe ? !S.uid : !S.canWrite){ toast(isMe ? '로그인한 상태에서만 바꿀 수 있어요.' : '학년 공간을 고칠 권한이 없어요.'); return; }
  const def = key.startsWith('t:') || key.startsWith('m:') ? '' : ((isMe ? curMP() : GPAGES).find(x => x[0] === key) || [])[1] || '';
  S.renaming = true;
  const old = a.textContent;
  a.innerHTML = `<input class="ren-in" value="${esc(old)}" maxlength="20" aria-label="탭 이름" style="width:${Math.max(4, old.length + 2)}em">`;
  const inp = a.querySelector('input'); inp.focus(); inp.select();
  let done = false;
  const finish = async ok => {
    if (done) return; done = true; S.renaming = false;
    const v = inp.value.trim();
    if (ok && v !== old){
      try {
        if (key.startsWith('t:')){ if (v) await S.db.doc('tabs/' + key.slice(2)).update({name:v}); }
        else if (key.startsWith('m:')){ if (v) await S.db.doc(`${PROFILE()}/tabs/` + key.slice(2)).update({name:v}); }
        else if (isMe){ const m = Object.assign({}, S.profile.pageNames || {}); if (!v || v === def) delete m[key]; else m[key] = v; S.profile.pageNames = m; saveProfile(); }
        else { const m = Object.assign({}, S.settings.pageNames || {}); if (!v || v === def) delete m[key]; else m[key] = v; S.settings.pageNames = m; await S.db.doc('grade/settings').set(Object.assign({}, S.settings, {pageNames:m})); }
        toast(v ? `탭 이름을 "${v}"(으)로 바꿨어요.` : '원래 이름으로 돌렸어요.');
      } catch (er){ wErr(er, !isMe); }
    }
    renderStrip(); renderPageHead(); if (isMe) renderMe(); else renderTabPage();
  };
  inp.addEventListener('keydown', e => { if (e.key === 'Enter'){ e.preventDefault(); finish(true); } else if (e.key === 'Escape'){ e.preventDefault(); finish(false); } e.stopPropagation(); });
  inp.addEventListener('blur', () => finish(true));
  inp.addEventListener('click', e => { e.preventDefault(); e.stopPropagation(); });
}
$('#sheetbar').addEventListener('contextmenu', e => { const a = e.target.closest('a.stab[data-ren]'); if (!a || S.renaming) return; e.preventDefault(); startRename(a); });
$('#sheetbar').addEventListener('dblclick', e => { const a = e.target.closest('a.stab[data-ren]'); if (!a || S.renaming) return; e.preventDefault(); startRename(a); });

/* 학생 칸: 학급일지 탭에서는 메모·입력칸 오른쪽 위로 올려요 */
function placeStuCol(){
  const col = $('#stu-col'), dock = $('#stu-dock'), row = $('#me-row2'), board = $('#j-dayview');
  if (!col || !dock) return;
  const want = S.space === 'me' && S.meTab === 'day' && window.innerWidth > 740;
  const main = $('#me-main');
  if (!placeStuCol.home) placeStuCol.home = {p:main.parentElement, n:main.nextSibling};
  if (want && col.parentElement !== dock){ dock.appendChild(col); row.appendChild(main); }
  else if (!want && col.parentElement !== board){ board.appendChild(col); placeStuCol.home.p.insertBefore(main, placeStuCol.home.n); }
  /* 넓은 화면: 업무 메모는 메모 칸 아래로, 이 날 기록은 적기 칸 아래로 */
  const dm = $('#dmemo-box'), jl = $('#jlog-box'), dcol = $('#j-dayview > .db-col');
  if (dcol && dm.parentElement !== dcol) dcol.appendChild(dm);
  if (want){ if (jl.parentElement !== $('#mr-log')) $('#mr-log').appendChild(jl); }
  else if (dcol && jl.parentElement !== dcol) dcol.appendChild(jl);
  dock.hidden = !want; row.classList.toggle('docked', want); board.classList.toggle('solo', want);
}
window.addEventListener('resize', () => { clearTimeout(placeStuCol.t); placeStuCol.t = setTimeout(placeStuCol, 150); });

/* ---------- 교실 도구 · 알림장 (내일 시간표 + 안전 문구) ---------- */
const NOTEP = () => `data/users/${S.uid}/noticebank`;
const NT_CATS = [
  ['rec', '이달 추천'], ['school', '학교 안전'], ['friend', '친구·학폭예방'], ['traffic', '교통'], ['life', '생활·가정'],
  ['health', '건강·감염병'], ['season', '계절·날씨'], ['media', '매체·사이버'], ['stranger', '낯선 사람'], ['vacation', '방학'], ['mine', '내 문구']
];
const NT_TAG = {school:'[안전교육]', friend:'[학폭예방]', traffic:'[교통안전]', life:'[생활안전]', health:'[건강]', season:'[안전교육]', media:'[매체안전]', stranger:'[안전교육]', vacation:'[방학안전]', mine:'[안전교육]'};
/* 기본으로 들어 있는 문구 (s: 어울리는 달) */
const NT_BANK = [
  ['school', '복도와 계단에서는 걸어서 다녀요.'],
  ['school', '계단은 오른쪽으로, 난간을 잡고 한 칸씩 다녀요.'],
  ['school', '교실에서 의자를 뒤로 젖히거나 의자로 장난치지 않아요.'],
  ['school', '문을 여닫을 때는 뒤에 친구가 있는지 먼저 살펴요.'],
  ['school', '책상이나 사물함 위에 올라가지 않아요.'],
  ['school', '가위·칼 같은 도구는 날을 내 쪽으로 해서 건네요.'],
  ['school', '운동장에서 모래를 뿌리거나 돌을 던지지 않아요.'],
  ['school', '체육 시간 전에는 준비 운동을 꼭 해요.'],
  ['school', '흥분했을 때일수록 한 번 멈추고 천천히 움직여요.'],
  ['school', '바닥에 떨어진 뾰족한 물건을 보면 선생님께 알려요.'],
  ['school', '화재 경보가 울리면 선생님을 따라 차분히 대피해요.'],
  ['school', '수업 시간에 방해되는 물건은 가방에 넣어 둬요.'],
  ['friend', '친구가 "하지 마"라고 하면 바로 멈춰요.'],
  ['friend', '나에게는 장난이어도 친구에게는 폭력일 수 있어요.'],
  ['friend', '친구의 이름이나 생김새로 놀리지 않아요.'],
  ['friend', '고운 말을 쓰고, 기분 나쁜 말은 한 번 더 생각해요.'],
  ['friend', '친구 물건은 허락받고 빌려요.'],
  ['friend', '"쟤랑 놀지 마" 같은 말로 친구를 따돌리지 않아요.'],
  ['friend', '친구의 사진은 허락 없이 찍거나 올리지 않아요.'],
  ['friend', '실수한 친구에게 비난 대신 격려를 건네요.'],
  ['friend', '친구끼리 돈이나 물건을 사 달라고 하지 않아요.'],
  ['friend', '친구를 껴안거나 잡아당기는 장난을 하지 않아요.'],
  ['friend', '친구를 갑자기 놀래키거나 몸에 손대지 않아요.'],
  ['friend', '힘든 일이 있으면 혼자 참지 말고 선생님·가족께 말해요.'],
  ['traffic', '횡단보도는 초록불이 켜져도 좌우를 살피고 건너요.'],
  ['traffic', '길을 건널 때는 휴대폰을 보지 않아요.'],
  ['traffic', '골목길에서는 일단 멈추고 차와 자전거를 살펴요.'],
  ['traffic', '자전거·킥보드를 탈 때는 헬멧을 꼭 써요.'],
  ['traffic', '횡단보도에서는 자전거에서 내려 끌고 건너요.'],
  ['traffic', '차에 타면 뒷자리에서도 안전띠를 매요.'],
  ['traffic', '도로 근처에서는 공놀이를 하지 않아요.'],
  ['traffic', '전기차는 소리가 작으니 뒤에서 오는 차도 살펴요.'],
  ['traffic', '비 오는 날에는 앞이 보이게 우산을 들고 걸어요.'],
  ['traffic', '학교가 끝나면 한곳에 머무르지 말고 바로 집에 가요.'],
  ['life', '창문 밖으로 몸을 내밀거나 물건을 던지지 않아요.'],
  ['life', '엘리베이터와 에스컬레이터에서는 장난치지 않아요.'],
  ['life', '젖은 손으로 콘센트나 전기 제품을 만지지 않아요.'],
  ['life', '가스레인지나 다리미는 어른과 함께 사용해요.'],
  ['life', '뜨거운 음식과 음료는 식혀서 조심히 먹어요.'],
  ['life', '꼬치 음식은 돌아다니지 말고 앉아서 먹어요.'],
  ['life', '구슬·동전 같은 작은 물건을 입에 넣지 않아요.'],
  ['life', '약은 어른이 주시는 만큼만 먹어요.'],
  ['life', '어디서든 안전 표지판을 읽고 지켜요.'],
  ['life', '집에 혼자 있을 때는 누가 와도 문을 열어 주지 않아요.'],
  ['health', '밥 먹기 전, 화장실 다녀온 뒤에는 비누로 손을 씻어요.'],
  ['health', '기침할 때는 옷소매로 입과 코를 가려요.'],
  ['health', '열이 나거나 아프면 무리하지 말고 쉬어요.'],
  ['health', '물을 자주 마시고 충분히 자요.'],
  ['health', '아침에 이를 닦고 와요.'],
  ['health', '감기 기운이 있으면 마스크를 써요.'],
  ['health', '눈이 가려워도 손으로 비비지 않아요.'],
  ['health', '음식은 냄새를 맡아 보고 이상하면 먹지 않아요.'],
  ['season', '더운 날에는 그늘에서 쉬고 물을 많이 마셔요.', [6, 7, 8]],
  ['season', '폭염 때는 한낮 바깥 활동을 줄여요.', [6, 7, 8]],
  ['season', '비 오는 날에는 미끄러운 바닥을 조심해요.', [6, 7, 8, 9]],
  ['season', '모기가 많은 곳에서는 긴 옷을 입고 기피제를 뿌려요.', [6, 7, 8, 9]],
  ['season', '아침저녁으로 쌀쌀하니 겉옷을 챙겨요.', [3, 4, 9, 10, 11]],
  ['season', '미세먼지가 나쁜 날에는 마스크를 쓰고 바깥 놀이를 줄여요.', [3, 4, 5, 11, 12, 1, 2]],
  ['season', '날씨가 추우니 따뜻하게 입고 다녀요.', [11, 12, 1, 2]],
  ['season', '공기가 건조하니 불조심해요.', [11, 12, 1, 2, 3]],
  ['season', '목도리가 차 문이나 엘리베이터에 끼지 않게 조심해요.', [11, 12, 1, 2]],
  ['season', '얼음이 언 길에서는 주머니에서 손을 빼고 천천히 걸어요.', [12, 1, 2]],
  ['season', '핫팩은 맨살에 바로 붙이지 않아요.', [11, 12, 1, 2]],
  ['season', '고드름 아래로는 지나가지 않아요.', [12, 1, 2]],
  ['media', '나이에 맞는 영상과 게임만 봐요.', null],
  ['media', '영상에서 본 위험한 장난을 따라 하지 않아요.'],
  ['media', '모르는 사람이 보낸 메시지에는 답하지 말고 가족께 알려요.'],
  ['media', '내 이름·학교·사는 곳을 인터넷에 올리지 않아요.'],
  ['media', '친구끼리 단체 채팅방에서 나쁜 말을 하지 않아요.'],
  ['media', '친구를 놀리는 글이나 사진을 퍼뜨리지 않아요.'],
  ['media', 'AI 서비스는 나이 기준을 지키고 어른과 함께 써요.'],
  ['media', '게임 아이템을 사려고 돈을 쓰거나 빌리지 않아요.'],
  ['stranger', '낯선 사람이 같이 가자고 하면 "싫어요" 하고 그 자리를 떠나요.'],
  ['stranger', '아는 사람이라도 가족 허락 없이 따라가지 않아요.'],
  ['stranger', '모르는 어른이 도와 달라고 하면 다른 어른께 부탁하라고 말해요.'],
  ['stranger', '모르는 차에는 가까이 가지 않고, 타지 않아요.'],
  ['stranger', '길을 잃으면 그 자리에서 멈추고 경찰이나 직원에게 도움을 청해요.'],
  ['stranger', '가족 전화번호를 외워 두어요.'],
  ['stranger', '아동안전지킴이집이 어디 있는지 알아 둬요.'],
  ['vacation', '물놀이할 때는 구명조끼를 입고 깊은 곳에 가지 않아요.', [7, 8]],
  ['vacation', '친구가 물에 빠지면 직접 들어가지 말고 어른을 불러요.', [7, 8]],
  ['vacation', '음식은 냉장고에 보관하고, 상한 것 같으면 먹지 않아요.', [7, 8]],
  ['vacation', '외출할 때는 누구와 어디에 가는지 가족께 말해요.', [7, 8, 12, 1, 2]],
  ['vacation', '가족 허락 없이 친구 집에 가거나 친구를 데려오지 않아요.', [7, 8, 12, 1, 2]],
  ['vacation', '방학에도 일찍 자고 일찍 일어나요.', [7, 8, 12, 1, 2]],
  ['vacation', '눈썰매·스케이트를 탈 때는 보호 장비를 해요.', [12, 1, 2]],
  ['vacation', '전기장판·난로를 켜 둔 채 외출하지 않아요.', [12, 1, 2]],
  ['school', '쉬는 시간에는 교실에서 뛰지 않고 걸어 다녀요.'],
  ['school', '실과·과학 실험 때는 선생님 설명을 듣고 순서대로 해요.'],
  ['school', '창틀에 기대거나 걸터앉지 않아요.'],
  ['school', '청소 도구는 장난감이 아니니 휘두르지 않아요.'],
  ['school', '급식실에서는 줄을 서서 차례를 지켜요.'],
  ['school', '뜨거운 국은 두 손으로 천천히 들고 가요.'],
  ['school', '놀이 기구는 차례를 지키고 한 명씩 타요.'],
  ['school', '다친 친구를 보면 바로 선생님께 알려요.'],
  ['school', '우유갑·쓰레기는 바닥에 두지 말고 바로 치워요.'],
  ['school', '실내화를 신고 운동장에 나가지 않아요.'],
  ['friend', '친구가 혼자 있으면 먼저 같이 놀자고 말해요.'],
  ['friend', '친구의 비밀을 다른 사람에게 퍼뜨리지 않아요.'],
  ['friend', '친구 말을 끝까지 듣고 내 생각을 말해요.'],
  ['friend', '다툼이 생기면 손 대신 말로 이야기해요.'],
  ['friend', '친구가 괴롭힘을 당하면 모르는 척하지 말고 알려요.'],
  ['friend', '내가 잘못했을 때는 먼저 "미안해" 하고 사과해요.'],
  ['friend', '친구에게 별명을 붙여 부르지 않아요.'],
  ['friend', '놀이에 끼워 주지 않는 것도 상처가 될 수 있어요.'],
  ['friend', '친구의 몸과 마음의 경계를 존중해요.'],
  ['friend', '친구의 좋은 점을 찾아 칭찬해 줘요.'],
  ['traffic', '버스에서 내릴 때는 뒤에서 오는 오토바이를 살펴요.'],
  ['traffic', '정차한 차 사이로 갑자기 뛰어나가지 않아요.'],
  ['traffic', '주차장에서는 차 뒤쪽을 지나가지 않아요.'],
  ['traffic', '어두운 날에는 밝은 옷을 입어 눈에 잘 띄게 해요.'],
  ['traffic', '킥보드는 혼자 타지 말고 어른과 함께, 정해진 곳에서만 타요.'],
  ['traffic', '신호등이 깜빡일 때는 다음 신호를 기다려요.'],
  ['traffic', '이어폰을 끼고 길을 걷지 않아요.'],
  ['traffic', '학교 앞 어린이보호구역에서도 차를 조심해요.'],
  ['traffic', '버스나 차가 완전히 멈춘 뒤에 타고 내려요.'],
  ['traffic', '자전거는 보도에서 천천히, 사람을 먼저 보내요.'],
  ['life', '문틈에 손가락이 끼지 않게 조심해요.'],
  ['life', '라이터·성냥은 장난으로도 만지지 않아요.'],
  ['life', '높은 곳의 물건은 의자 대신 어른께 부탁해요.'],
  ['life', '목욕탕·화장실 바닥이 젖어 있으면 천천히 걸어요.'],
  ['life', '불이 나면 "불이야!" 외치고 몸을 낮춰 밖으로 나가요.'],
  ['life', '119·112 번호를 알고, 장난 전화는 하지 않아요.'],
  ['life', '모르는 약이나 세제는 맛보거나 냄새 맡지 않아요.'],
  ['life', '반려동물이 아닌 동물에게는 함부로 손대지 않아요.'],
  ['life', '놀이터에서는 미끄럼틀을 거꾸로 올라가지 않아요.'],
  ['life', '집에 오면 가족에게 도착했다고 알려요.'],
  ['health', '하루 세 끼를 골고루 먹어요.'],
  ['health', '단 음식과 탄산음료는 조금만 먹어요.'],
  ['health', '자기 전에는 휴대폰을 멀리 두고 일찍 자요.'],
  ['health', '바른 자세로 앉아 허리를 펴요.'],
  ['health', '30분 정도 화면을 보면 먼 곳을 보며 눈을 쉬어요.'],
  ['health', '컵·수저는 친구와 같이 쓰지 않아요.'],
  ['health', '다쳤을 때는 숨기지 말고 바로 보건실에 가요.'],
  ['health', '알레르기가 있는 음식은 미리 알리고 먹지 않아요.'],
  ['health', '바깥 놀이 후에는 손과 얼굴을 씻어요.'],
  ['health', '속상한 마음도 누군가에게 말하면 가벼워져요.'],
  ['season', '봄철에는 꽃가루가 많으니 외출 후 손과 얼굴을 씻어요.', [3, 4, 5]],
  ['season', '황사가 심한 날에는 창문을 닫고 마스크를 써요.', [3, 4, 5]],
  ['season', '천둥·번개가 치면 건물 안으로 들어가요.', [6, 7, 8, 9]],
  ['season', '태풍이 올 때는 바깥에 나가지 않아요.', [7, 8, 9]],
  ['season', '장마철에는 하천이나 계곡 근처에 가지 않아요.', [6, 7, 8]],
  ['season', '가을 산에서는 벌집과 뱀을 조심해요.', [9, 10]],
  ['season', '해가 짧아졌으니 어두워지기 전에 집에 가요.', [10, 11, 12, 1]],
  ['season', '눈싸움할 때는 돌이 들어간 눈을 던지지 않아요.', [12, 1, 2]],
  ['season', '언 손은 뜨거운 물 대신 미지근한 물로 녹여요.', [12, 1, 2]],
  ['season', '난방기 가까이에 옷이나 종이를 두지 않아요.', [11, 12, 1, 2]],
  ['media', '게임과 영상은 하루 정해 둔 시간만큼만 해요.'],
  ['media', '모르는 링크나 광고는 누르지 않아요.'],
  ['media', '비밀번호는 친구에게도 알려 주지 않아요.'],
  ['media', '인터넷에서 본 내용은 사실인지 한 번 더 확인해요.'],
  ['media', '친구 얼굴이 나온 사진은 허락받고 보내요.'],
  ['media', '온라인에서 만난 사람을 직접 만나지 않아요.'],
  ['media', '무서운 영상을 봤으면 가족에게 이야기해요.'],
  ['media', '채팅에서도 얼굴 보고 하듯 바른 말을 써요.'],
  ['media', '가족 휴대폰으로 결제하거나 앱을 깔지 않아요.'],
  ['media', '걸으면서 휴대폰을 보지 않아요.'],
  ['stranger', '모르는 사람이 주는 음식이나 선물은 받지 않아요.'],
  ['stranger', '"엄마가 데려오래" 하는 사람을 따라가지 말고 가족에게 확인해요.'],
  ['stranger', '혼자 있을 때 택배·손님이 오면 문을 열지 않아요.'],
  ['stranger', '모르는 사람이 이름이나 사는 곳을 물으면 말하지 않아요.'],
  ['stranger', '누가 몸을 함부로 만지면 "싫어요" 하고 바로 알려요.'],
  ['stranger', '엘리베이터에 모르는 어른과 단둘이 타지 않아요.'],
  ['stranger', '놀이터·공원에서는 혼자보다 친구와 함께 놀아요.'],
  ['stranger', '위험하다고 느끼면 큰 소리로 도움을 청해요.'],
  ['stranger', '길을 묻는 어른을 따라 차 가까이 가지 않아요.'],
  ['stranger', '비밀로 하자는 어른의 말은 꼭 가족에게 알려요.'],
  ['vacation', '방학 숙제와 하루 계획을 세워 규칙적으로 생활해요.', [7, 8, 12, 1, 2]],
  ['vacation', '혼자 집에 있을 때는 불을 쓰는 요리를 하지 않아요.', [7, 8, 12, 1, 2]],
  ['vacation', '여행 중 사람이 많은 곳에서는 가족 손을 잡고 다녀요.', [7, 8, 12, 1, 2]],
  ['vacation', '바다·계곡에서는 정해진 곳에서만 물놀이해요.', [7, 8]],
  ['vacation', '물놀이 전에는 준비 운동을 하고 천천히 들어가요.', [7, 8]],
  ['vacation', '햇볕이 강한 날에는 모자를 쓰고 선크림을 발라요.', [6, 7, 8]],
  ['vacation', '얼음이 언 저수지나 강 위에는 올라가지 않아요.', [12, 1, 2]],
  ['vacation', '썰매장·스키장에서는 다른 사람과 거리를 두고 타요.', [12, 1, 2]],
  ['vacation', '방학에도 게임·영상 시간을 정해서 지켜요.', [7, 8, 12, 1, 2]],
  ['vacation', '개학 날짜를 확인하고 준비물을 미리 챙겨요.', [8, 2]]
];
const NT_REC = {1:['vacation', 'season'], 2:['vacation', 'season', 'school'], 3:['school', 'friend', 'traffic'], 4:['traffic', 'friend', 'media'], 5:['traffic', 'life', 'health'],
  6:['season', 'health', 'life'], 7:['vacation', 'season', 'health'], 8:['vacation', 'season'], 9:['school', 'friend', 'health'], 10:['friend', 'life', 'traffic'],
  11:['season', 'school', 'friend'], 12:['vacation', 'season', 'stranger']};
const NT = {cat:'rec', tag:'auto', pick:null, draft:{}, bank:{items:[], used:{}}, loaded:false, sub:null, view:null};
/* 알림장 쓰는 날: 기본은 오늘, 화살표로 다음 등교일 알림장을 미리 써 둬요 (내용은 그 다음 등교일 준비) */
const ntWriteDay = () => NT.view || ymd(today());
function ntLoad(){
  if (NT.sub || !S.uid || !S.db) return;
  NT.sub = S.db.doc(NOTEP()).onSnapshot(snap => {
    if (busy(NOTEP())) return;
    const localDrafts = (NT.bank && NT.bank.drafts) || {};
    NT.bank = snap.exists ? JSON.parse(JSON.stringify(snap.data())) : {items:[], used:{}};
    NT.bank.drafts = Object.assign({}, NT.bank.drafts || {});
    Object.keys(NT.draftTs || {}).forEach(x => { if (Date.now() - NT.draftTs[x] < 15000 && localDrafts[x] != null) NT.bank.drafts[x] = localDrafts[x]; });
    if (NT.pickFor && Date.now() - (NT.pickTs || 0) < 15000) NT.bank.picks = Object.assign({}, NT.bank.picks, {[NT.pickFor]:NT.pick ? NT.pick.t : ''});
    else if (NT.pickFor && NT.bank.picks && NT.bank.picks[NT.pickFor] != null && (!NT.pick || NT.bank.picks[NT.pickFor] !== NT.pick.t)) NT.pickFor = null;
    if (!Array.isArray(NT.bank.items)) NT.bank.items = []; if (!NT.bank.used) NT.bank.used = {}; if (!NT.bank.drafts) NT.bank.drafts = {};
    const k = ntTarget(), saved = NT.bank.drafts[k];
    if (saved != null && document.activeElement !== $('#nt-text') && !(NT.draftTs && Date.now() - (NT.draftTs[k] || 0) < 15000)) NT.draft[k] = saved;
    NT.loaded = true; if (T.tool === 'note' && !$('#tools').hidden) renderNoteTool();
  }, () => {});
}
const ntSave = () => queueSet(NOTEP(), () => ({items:NT.bank.items, used:NT.bank.used, drafts:NT.bank.drafts || {}, picks:NT.bank.picks || {}, sbUrl:NT.bank.sbUrl || '', updatedAt:Date.now()}), false);
/* 쓰던 알림장은 날짜별로 저장해 두어요 (최근 3주) */
let ntDraftTimer;
function ntKeepDraft(k, v){
  if (!S.uid) return;
  NT.draftTs = NT.draftTs || {}; NT.draftTs[k] = Date.now();
  const d = Object.assign({}, NT.bank.drafts || {}); d[k] = v;
  const lim = ymd(addDays(today(), -21)); Object.keys(d).forEach(x => { if (x < lim) delete d[x]; });
  NT.bank.drafts = d;
  clearTimeout(ntDraftTimer); ntDraftTimer = setTimeout(ntSave, 800);
}
function ntAll(){
  const mine = (NT.bank.items || []).map(x => ({c:'mine', t:x.t, sub:x.c || ''}));
  return NT_BANK.map(([c, t, s]) => ({c, t, s})).concat(mine);
}
function ntList(cat){
  const m = today().getMonth() + 1;
  const fits = x => !x.s || x.s.includes(m);
  const all = ntAll();
  if (cat === 'rec'){ const cs = NT_REC[m] || []; return all.filter(x => (cs.includes(x.c) || x.c === 'mine') && fits(x)); }
  if (cat === 'mine') return all.filter(x => x.c === 'mine');
  return all.filter(x => x.c === cat).sort((a, b) => (fits(b) ? 1 : 0) - (fits(a) ? 1 : 0));
}
function ntFresh(list){
  const used = NT.bank.used || {}, lim = ymd(addDays(today(), -45));
  const fresh = list.filter(x => !(used[x.t] && used[x.t] >= lim));
  return fresh.length ? fresh : list;
}
function ntTarget(){ return nextSchoolDay(ntWriteDay()); }
function ntAbbr(s){ s = String(s || '').trim(); if (!s) return ''; const m = {'창체':'창', '자율':'자', '동아리':'동', '학교자율':'학', '융':'학', '진로':'진'}; return m[s] || s[0]; }
async function ntCompose(force){
  const k = ntTarget();
  if (!force && !NT.loaded) for (let i = 0; i < 30 && !NT.loaded; i++) await new Promise(r => setTimeout(r, 100));
  if (!force && NT.draft[k] == null && NT.bank.drafts && NT.bank.drafts[k] != null) NT.draft[k] = NT.bank.drafts[k];
  if (!force && NT.draft[k] != null) return NT.draft[k];
  const sj = subjFor(k);
  let plan = [];
  try { const sn = await S.db.doc(DAYPATH(k)).get(); plan = (sn.exists && sn.data().plan) || []; } catch (e){}
  const subs = (sj.s || []).map((x, i) => (plan[i] && plan[i].s) || x).filter(Boolean);
  const lines = [];
  if (subs.length) lines.push(subs.map(ntAbbr).join(''));
  schoolEvents(k).filter(Boolean).slice(0, 2).forEach(t => lines.push(t));
  if (NT.pick) lines.push(ntTagFor(NT.pick) + NT.pick.t);
  NT.draft[k] = lines.map((l, i) => `${i + 1}.${l}`).join('\n');
  ntKeepDraft(k, NT.draft[k]);
  return NT.draft[k];
}
function ntTagFor(x){ if (NT.tag === 'none') return ''; if (NT.tag !== 'auto') return NT.tag; return NT_TAG[x.c] || '[안전교육]'; }
function ntRandom(){
  const list = ntFresh(ntList(NT.cat === 'mine' && !ntList('mine').length ? 'rec' : NT.cat));
  NT.pick = list[Math.floor(Math.random() * list.length)] || null;
  ntRememberPick();
}
/* 그날 고른 안전 문구는 저장해 두고, 다시 열어도 바뀌지 않게 해요 */
function ntRememberPick(){
  if (!S.uid) return;
  const k = ntTarget(); NT.pickFor = k; NT.pickTs = Date.now();
  const p = Object.assign({}, NT.bank.picks || {}); p[k] = NT.pick ? NT.pick.t : '';
  const lim = ymd(addDays(today(), -21)); Object.keys(p).forEach(x => { if (x < lim) delete p[x]; });
  NT.bank.picks = p; clearTimeout(ntDraftTimer); ntDraftTimer = setTimeout(ntSave, 800);
}
function ntRestorePick(k){
  const all = ntAll(), saved = (NT.bank.picks || {})[k];
  if (saved != null) return saved ? (all.find(x => x.t === saved) || {c:'mine', t:saved}) : null;
  const d = (NT.bank.drafts || {})[k];
  if (d) return all.filter(x => d.includes(x.t)).sort((a, b) => b.t.length - a.t.length)[0] || null;
  return undefined;
}
function ntApplyPick(){
  const k = ntTarget(); const cur = $('#nt-text').value;
  const lines = cur.split('\n').filter(l => l.trim());
  const bare = l => l.replace(/^\d+\.\s*/, ''); const isSafe = l => /^\d+\.\s*\[[^\]]*\]/.test(l) || (NT.lastPickLine && bare(l) === bare(NT.lastPickLine));
  const kept = lines.filter(l => !isSafe(l)).map(l => l.replace(/^\d+\.\s*/, ''));
  if (NT.pick) kept.push(ntTagFor(NT.pick) + NT.pick.t);
  NT.draft[k] = kept.map((l, i) => `${i + 1}.${l}`).join('\n');
  NT.lastPickLine = NT.pick ? `${kept.length}.${ntTagFor(NT.pick) + NT.pick.t}` : null;
  $('#nt-text').value = NT.draft[k];
  ntKeepDraft(k, NT.draft[k]);
}
async function renderNoteTool(){
  ntLoad();
  if (NT.view && NT.view < ymd(addDays(today(), -20))) NT.view = null;
  const k = ntTarget(), d = fromYmd(k), w0 = ntWriteDay(), t0 = fromYmd(w0), isT = w0 === ymd(today());
  /* 알림장 날짜는 쓰는 날, 내용은 그 다음 등교일 준비 */
  NT.title = `${t0.getMonth() + 1}월 ${t0.getDate()}일 ${WD[t0.getDay()]}요일 알림장`;
  $('#nt-for').innerHTML = `${esc(NT.title)} <small style="font-weight:400;color:var(--muted)">· ${d.getMonth() + 1}/${d.getDate()}(${WD[d.getDay()]}) 준비</small>${isT ? '' : `<span class="ahead-tag">${w0 > ymd(today()) ? '미리 쓰는 중' : '지난 알림장'}</span>`}`;
  $('#nt-today').setAttribute('aria-pressed', isT);
  if (!S.uid){ $('#nt-text').value = ''; $('#nt-text').placeholder = '로그인한 상태로 열어야 쓸 수 있어요.'; return; }
  if (!NT.loaded) for (let i = 0; i < 80 && !NT.loaded; i++) await new Promise(r => setTimeout(r, 100));
  if (!NT.loaded){ $('#nt-text').placeholder = '쓰던 알림장을 불러오는 중이에요…'; return; }
  if (NT.pickFor !== k){ const r = ntRestorePick(k); if (r === undefined){ NT.pick = null; ntRandom(); } else { NT.pick = r; NT.pickFor = k; } }
  if (document.activeElement !== $('#nt-text')){ $('#nt-text').value = await ntCompose(false); NT.lastPickLine = NT.pick ? $('#nt-text').value.split('\n').slice(-1)[0] : null; }
  $('#nt-cats').innerHTML = NT_CATS.map(([c, n]) => `<button type="button" class="stab" data-ntc="${c}" ${NT.cat === c ? 'aria-current="page"' : ''}>${n}${c === 'mine' ? ` <small>${(NT.bank.items || []).length}</small>` : ''}</button>`).join('');
  $('#nt-tag').value = NT.tag;
  if (document.activeElement !== $('#nt-sb-url')) $('#nt-sb-url').value = NT.bank.sbUrl || '';
  const list = ntList(NT.cat), used = NT.bank.used || {};
  $('#nt-list').innerHTML = list.length ? list.map(x => `<li class="${NT.pick && NT.pick.t === x.t ? 'on' : ''}"><button type="button" class="nt-p" data-ntp="${esc(x.t)}"><span class="t">${esc(x.t)}</span>${used[x.t] ? `<span class="u">${fmtMD(used[x.t])} 씀</span>` : ''}</button>${x.c === 'mine' ? `<button type="button" class="x" data-ntdel="${esc(x.t)}" aria-label="내 문구에서 빼기">×</button>` : ''}</li>`).join('')
    : `<li class="hint">${NT.cat === 'mine' ? '아래 "내 문구 넣기"에 지난 알림장 안전 문구를 붙여 넣어 두면 여기서 골라 쓸 수 있어요.' : '이 분류에는 문구가 없어요.'}</li>`;
}
async function ntCopy(){
  const v = $('#nt-text').value;
  try { await navigator.clipboard.writeText(v); toast('알림장을 복사했어요. 학교종이에 붙여 넣으면 돼요.'); }
  catch (e){ $('#nt-text').select(); toast('글을 골라 두었어요. Ctrl+C로 복사해 주세요.'); }
  if (NT.pick && S.uid){ NT.bank.used = Object.assign({}, NT.bank.used, {[NT.pick.t]:ymd(today())}); const ks = Object.keys(NT.bank.used); if (ks.length > 400) ks.sort((a, b) => NT.bank.used[a] < NT.bank.used[b] ? -1 : 1).slice(0, ks.length - 400).forEach(x => delete NT.bank.used[x]); ntSave(); }
}
$('#nt-copy').onclick = ntCopy;
$('#nt-send').onclick = async () => {
  const u = NT.bank.sbUrl || '';
  if (!/^https:[/][/]([a-z0-9-]+\.)*schoolbell-e\.com[/]/i.test(u)){ $('#nt-sb').open = true; $('#nt-sb-url').focus(); toast('먼저 아래 "학교종이 알림장 주소"를 한 번만 넣어 주세요.'); return; }
  let w = null; try { w = window.open(u, '_blank'); if (w) w.opener = null; } catch (e){}
  await ntCopy();
  if (!w) toast('복사했어요. 학교종이를 열어 알림장 "작성하기"에 붙여 넣어 주세요.');
  else toast('복사했어요. 열린 학교종이에서 "작성하기"를 누르고 Ctrl+V 하세요.');
};
$('#nt-sb-form').addEventListener('submit', e => {
  e.preventDefault(); const u = $('#nt-sb-url').value.trim();
  if (!/^https:[/][/]([a-z0-9-]+\.)*schoolbell-e\.com[/]/i.test(u)){ toast('학교종이(schoolbell-e.com) 주소를 넣어 주세요.'); return; }
  NT.bank.sbUrl = u; ntSave(); $('#nt-sb').open = false; toast('학교종이 알림장 주소를 저장했어요.');
});
$('#big-body').addEventListener('input', () => {
  if (S.bigMode !== 'note') return;
  const v = $('#big-body').innerText.replace(/\n{3,}/g, '\n\n').replace(/\s+$/, '');
  const k = ntTarget(); NT.draft[k] = v; $('#nt-text').value = v; ntKeepDraft(k, v);
});
/* 크게 보기: 교실 도구(새 창·전체 화면) 위에서도 보이게 도구 화면 안에 띄워요 */
function bigHost(){ const b = $('#big'), t = $('#tools'); const want = t && !t.hidden ? t : document.body; if (b.parentElement !== want) want.appendChild(b); }
$('#nt-big').onclick = async () => {
  $('#big-title').textContent = NT.title || $('#nt-for').textContent;
  $('#big-body').textContent = $('#nt-text').value || '아직 알림장이 비어 있어요.';
  $('#big-imgs').innerHTML = '';
  bigHost(); $('#big').hidden = false;
  S.bigMode = 'note'; $('#big-hint').textContent = '글을 눌러 고쳐 쓰면 알림장에 바로 저장돼요';
};
$('#nt-redo').onclick = async () => { $('#nt-text').value = await ntCompose(true); NT.lastPickLine = NT.pick ? $('#nt-text').value.split('\n').slice(-1)[0] : null; toast('다음 등교일 시간표로 다시 만들었어요.'); };
function ntGo(v){ if (document.activeElement === $('#nt-text')) $('#nt-text').blur(); NT.view = v && v !== ymd(today()) ? v : null; NT.pickFor = null; renderNoteTool(); }
$('#nt-prev').onclick = () => ntGo(prevSchoolDay(ntWriteDay()));
$('#nt-next').onclick = () => ntGo(nextSchoolDay(ntWriteDay()));
$('#nt-today').onclick = () => ntGo(null);
$('#nt-dice').onclick = () => { ntRandom(); ntApplyPick(); renderNoteTool(); };
$('#nt-tag').addEventListener('change', e => { NT.tag = e.target.value; ntApplyPick(); });
/* 줄 중간에서 엔터를 치면 새 줄에 번호를 붙이고, 아래 줄 번호(안전 문구 포함)를 하나씩 밀어요 */
function ntRenumber(ta){
  const pos = ta.selectionStart, v = ta.value;
  const before = v.slice(0, pos), after = v.slice(pos);
  const lines = before.split('\n'), cur = lines[lines.length - 1], prev = lines[lines.length - 2];
  let ins = '';
  if (prev != null && /^\d+\./.test(prev) && cur === '' && !/^\d+\./.test(after)) ins = '0.';
  const all = (before + ins + after).split('\n');
  let n = 0; const caretLine = lines.length - 1;
  const out = all.map(l => { const m = l.match(/^(\d+)\.(.*)$/); if (!m) return l; n++; return n + '.' + m[2]; });
  const lenBefore = out.slice(0, caretLine).join('\n').length + (caretLine ? 1 : 0);
  const caretLineNew = out[caretLine], caretCol = cur.length;
  const oldPrefix = (cur.match(/^\d+\./) || [''])[0], newPrefix = ((caretLineNew || '').match(/^\d+\./) || [''])[0];
  const col = ins ? newPrefix.length : (oldPrefix && caretCol >= oldPrefix.length ? caretCol + (newPrefix.length - oldPrefix.length) : caretCol);
  ta.value = out.join('\n');
  ta.selectionStart = ta.selectionEnd = lenBefore + Math.max(0, col);
}
$('#nt-text').addEventListener('input', e => { if (e.inputType === 'insertLineBreak' || e.inputType === 'insertParagraph' || e.inputType === 'insertText' && e.data === '\n') ntRenumber(e.target); });
$('#nt-text').addEventListener('input', e => { const k = ntTarget(); NT.draft[k] = e.target.value; ntKeepDraft(k, e.target.value); });
$('#nt-cats').addEventListener('click', e => { const b = e.target.closest('[data-ntc]'); if (!b) return; NT.cat = b.dataset.ntc; renderNoteTool(); });
$('#nt-list').addEventListener('click', e => {
  const del = e.target.closest('[data-ntdel]');
  if (del){ NT.bank.items = (NT.bank.items || []).filter(x => x.t !== del.dataset.ntdel); ntSave(); renderNoteTool(); return; }
  const b = e.target.closest('[data-ntp]'); if (!b) return;
  NT.pick = ntAll().find(x => x.t === b.dataset.ntp) || null; ntRememberPick(); ntApplyPick(); renderNoteTool();
});
$('#nt-import').addEventListener('submit', e => {
  e.preventDefault(); if (!S.uid){ toast('로그인한 상태에서만 넣을 수 있어요.'); return; }
  const have = new Set((NT.bank.items || []).map(x => x.t).concat(NT_BANK.map(x => x[1])));
  let n = 0;
  $('#nt-paste').value.split('\n').forEach(l => {
    let t = l.trim().replace(/^[A-Z]?\d+\s*[|.)\t]\s*/, '').replace(/^\d+월\s*\d+일\s*[|\t]\s*/, '').replace(/^\[[^\]]*\]\s*/, '').trim();
    if (t.length < 4 || t.length > 120 || have.has(t)) return;
    have.add(t); NT.bank.items.push({t, c:'', at:Date.now()}); n++;
  });
  if (NT.bank.items.length > 800) NT.bank.items = NT.bank.items.slice(-800);
  $('#nt-paste').value = ''; ntSave(); NT.cat = 'mine'; renderNoteTool();
  toast(n ? `내 문구 ${n}개를 넣었어요.` : '새로 넣을 문구가 없어요. 이미 있거나 너무 짧아요.');
});

/* ---------- 특별 수업 일정 (반별 교시 배정 · 겹침 확인 · 빈 시간 찾기) ---------- */
const LS = {mon:null, view:'week', prog:'all', cls:'all', jd:{}, rows:[], editId:null, jdCls:'1반'};
const LS_PER = 6;
const lsClasses = () => Array.from({length:Math.max(1, Math.min(20, +S.settings.classCount || 4))}, (_, i) => (i + 1) + '반');
const lsOverlap = (a, b) => (a || []).some(x => (b || []).includes(x));
function lsJd(cls, k){ const wd = fromYmd(k).getDay(); const row = ((LS.jd[cls] || {})[wd]) || []; return row; }
function lsConflicts(k, pers, cls, ignoreId, prog, extra){
  const out = [];
  if (!k || !pers || !pers.length || !cls) return out;
  const d = fromYmd(k), wd = d.getDay();
  if (wd === 0 || wd === 6 || HOLIDAYS[k]) out.push(HOLIDAYS[k] || '주말');
  const jd = lsJd(cls, k);
  pers.forEach(p => { if (jd[p - 1]) out.push(`${p}교시 ${jd[p - 1]}`); });
  (S.lessons || []).concat(extra || []).forEach(l => {
    if (l.id && l.id === ignoreId) return;
    if (l.date !== k || !lsOverlap(l.pers, pers)) return;
    if (l.cls === cls) out.push(l.prog || '다른 수업');
  });
  return [...new Set(out)];
}
const lsPerLabel = p => (p || []).length > 1 ? `${p[0]}~${p[p.length - 1]}교시` : `${(p || [])[0] || '?'}교시`;
function lsYear(m, d){
  const t = today(), y = t.getFullYear();
  const cands = [y - 1, y, y + 1].map(yy => new Date(yy, m - 1, d));
  cands.sort((a, b) => Math.abs(a - t - 60 * 864e5) - Math.abs(b - t - 60 * 864e5));
  return ymd(cands[0]);
}
/* 붙여 넣은 표·글에서 날짜·교시·반을 찾아요 */
function lsParse(text){
  const names = lsClasses().map(c => ({c, keys:[clsLabel(c), clsLabel(c).replace(/반$/, '')].filter((x, i, a) => x && x.length > 1 && a.indexOf(x) === i)}));
  const out = [];
  text.split(/\n/).forEach(line => {
    if (!line.trim()) return;
    const toks = [];
    line.replace(/(\d{1,2})\s*[.\/월]\s*(\d{1,2})\s*[.일]?/g, (m, a, b, i) => { if (+a >= 1 && +a <= 12 && +b >= 1 && +b <= 31) toks.push({t:'d', i, v:lsYear(+a, +b)}); return m; });
    line.replace(/(\d)\s*(?:[~∼～-]\s*(\d)\s*)?교시/g, (m, a, b, i) => { const s = +a, e = b ? +b : s; const v = []; for (let p = s; p <= e && p <= 8; p++) v.push(p); toks.push({t:'p', i, v}); return m; });
    names.forEach(({c, keys}) => keys.forEach(kw => { let i = line.indexOf(kw); while (i >= 0){ toks.push({t:'c', i, v:c}); i = line.indexOf(kw, i + kw.length); } }));
    line.replace(/(?:^|[^\d])(\d{1,2})\s*반/g, (m, a, i) => { if (+a >= 1 && +a <= 20) toks.push({t:'c', i, v:(+a) + '반'}); return m; });
    line.replace(/\b\d\s*-\s*(\d{1,2})\b(?!\s*교시)/g, (m, a, i) => { if (+a <= 20) toks.push({t:'c', i, v:(+a) + '반'}); return m; });
    const cs = toks.filter(x => x.t === 'c'), ds = toks.filter(x => x.t === 'd'), ps = toks.filter(x => x.t === 'p');
    if (!ds.length && !cs.length) return;
    const near = (arr, i) => arr.reduce((b, x) => !b || Math.abs(x.i - i) < Math.abs(b.i - i) ? x : b, null);
    const seen = new Set();
    (cs.length ? cs : [{v:'', i:(ds[0] || {}).i || 0}]).forEach(c => {
      const d = near(ds, c.i), p = near(ps, c.i);
      const row = {date:d ? d.v : '', pers:p ? p.v : [], cls:c.v};
      const key = row.date + row.pers.join() + row.cls;
      if (seen.has(key)) return; seen.add(key); out.push(row);
    });
  });
  return out;
}
/* 빈 시간 찾기: 반 순서대로, 기간 안에서 겹치지 않는 가장 이른 자리를 골라요 */
function lsAuto(o){
  const res = [], taken = [];
  let cur = o.from;
  const days = []; for (let d = fromYmd(o.from); ymd(d) <= o.to; d = addDays(d, 1)) days.push(ymd(d));
  const ok = (k, pers, cls) => {
    const wd = fromYmd(k).getDay();
    if (!o.wds.includes(wd)) return false;
    if (!pers.every(p => o.pers.includes(p))) return false;
    if (lsConflicts(k, pers, cls, null, o.prog, taken).length) return false;
    if (o.oneAtATime && (S.lessons || []).concat(taken).some(l => l.prog === o.prog && l.date === k && lsOverlap(l.pers, pers))) return false;
    if (o.onePerDay && taken.some(l => l.date === k && l.cls !== cls)) return false;
    return true;
  };
  for (let r = 0; r < o.times; r++){
    for (const cls of o.order){
      let found = null;
      for (const k of days){
        if (o.keepOrder && k < cur) continue;
        for (let p = 1; p + o.len - 1 <= LS_PER; p++){
          const pers = Array.from({length:o.len}, (_, i) => p + i);
          if (ok(k, pers, cls)){ found = {date:k, pers, cls}; break; }
        }
        if (found) break;
      }
      if (found){ taken.push(Object.assign({prog:o.prog}, found)); res.push(Object.assign({ok:true}, found)); if (o.keepOrder) cur = found.date; }
      else res.push({date:'', pers:[], cls, ok:false});
    }
  }
  return res;
}
function lsWeekStart(){ if (!LS.mon) LS.mon = mondayOf(ymd(today())); return LS.mon; }
function renderLessons(){
  if (S.page !== 'lessons' || S.space !== 'grade') return;
  const mon = lsWeekStart(), days = [0, 1, 2, 3, 4].map(i => ymd(addDays(fromYmd(mon), i)));
  const all = (S.lessons || []).slice().sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : (a.pers[0] || 0) - (b.pers[0] || 0));
  const progs = [...new Set(all.map(l => l.prog).filter(Boolean))];
  if (LS.prog !== 'all' && !progs.includes(LS.prog)) LS.prog = 'all';
  $('#ls-prog').innerHTML = `<option value="all">모든 수업</option>` + progs.map(p => `<option ${LS.prog === p ? 'selected' : ''}>${esc(p)}</option>`).join('');
  $('#ls-cls').innerHTML = `<option value="all">모든 반</option>` + lsClasses().map(c => `<option value="${c}" ${LS.cls === c ? 'selected' : ''}>${esc(clsLabel(c))}</option>`).join('');
  $$('#ls-view button').forEach(b => b.setAttribute('aria-pressed', b.dataset.v === LS.view));
  const pick = l => (LS.prog === 'all' || l.prog === LS.prog) && (LS.cls === 'all' || l.cls === LS.cls);
  const s = fromYmd(mon), e = addDays(s, 4);
  if (!LS.month){ const t = today(); LS.month = new Date(t.getFullYear(), t.getMonth(), 1); }
  $('#ls-label').textContent = LS.view === 'month' ? `${LS.month.getFullYear()}. ${LS.month.getMonth() + 1}월` : `${s.getMonth() + 1}.${s.getDate()} ~ ${e.getMonth() + 1}.${e.getDate()}`;
  $('#ls-today').textContent = LS.view === 'month' ? '이번 달' : '이번 주';
  $('#ls-weeknav').hidden = LS.view === 'list';
  $('#ls-week').hidden = LS.view !== 'week'; $('#ls-month').hidden = LS.view !== 'month'; $('#ls-list').hidden = LS.view !== 'list';
  if (LS.view === 'month'){
    const m = LS.month, first = fromYmd(mondayOf(ymd(m)));
    let h = '<table class="ls-mt"><thead><tr>' + ['월', '화', '수', '목', '금'].map(w => `<th>${w}</th>`).join('') + '</tr></thead><tbody>';
    for (let w = 0; w < 6; w++){
      const mon = addDays(first, w * 7);
      if (w > 0 && mon.getMonth() !== m.getMonth() && mon > m) break;
      h += '<tr>' + [0, 1, 2, 3, 4].map(i => {
        const d = addDays(mon, i), k = ymd(d), out = d.getMonth() !== m.getMonth();
        const ls = all.filter(l => l.date === k && pick(l));
        return `<td class="${out ? 'out' : ''} ${k === ymd(today()) ? 'today' : ''}"><div class="ls-md"><b>${d.getDate()}</b>${HOLIDAYS[k] ? ` <small class="hol">${esc(HOLIDAYS[k])}</small>` : ''}</div>${ls.map(l => { const bad = lsConflicts(l.date, l.pers, l.cls, l.id).length; return `<button type="button" class="ls-chip sm ${bad ? 'bad' : ''}" data-ls="${l.id}" title="${esc(l.prog + (l.teacher ? ' · ' + l.teacher : '') + (l.place ? ' · ' + l.place : ''))}"><span class="p">${lsPerLabel(l.pers)}</span> ${esc(clsLabel(l.cls))}<small>(${esc(l.prog)})</small></button>`; }).join('')}</td>`;
      }).join('') + '</tr>';
    }
    $('#ls-month').innerHTML = `<div class="tablewrap">${h}</tbody></table></div>`;
  }
  if (LS.view === 'week'){
    const evRow = days.map(k => { const t = (S.events || []).filter(x => x.date === k && (!x.who || x.who === '전체')).map(x => x.title).concat(schoolEvents(k)); return `<td class="ls-ev">${HOLIDAYS[k] ? `<b>${esc(HOLIDAYS[k])}</b> ` : ''}${t.slice(0, 3).map(esc).join('<br>')}</td>`; }).join('');
    let h = `<table class="ls-tt"><thead><tr><th></th>${days.map(k => { const d = fromYmd(k); return `<th class="${k === ymd(today()) ? 'today' : ''}">${d.getMonth() + 1}월 ${d.getDate()}일 <small>${WD[d.getDay()]}</small></th>`; }).join('')}</tr></thead><tbody><tr><th class="ls-evh">학사일정</th>${evRow}</tr>`;
    for (let p = 1; p <= LS_PER; p++){
      h += `<tr><th>${p}</th>` + days.map(k => {
        const ls = all.filter(l => l.date === k && (l.pers || []).includes(p) && pick(l));
        const jd = LS.cls !== 'all' ? (lsJd(LS.cls, k)[p - 1] || '') : '';
        const fr = LS.free && LS.cls === 'all' && !HOLIDAYS[k] ? lsFreeCls(k, p) : null;
        return `<td>${jd ? `<span class="ls-jd">${esc(jd)}</span>` : ''}${fr ? `<button type="button" class="ls-free" data-lsfree="${k}|${p}" title="눌러서 이 시간에 일정 넣기">${fr.length ? `빈 반 ${fr.map(c => c.replace(/반$/, '')).join('·')}` : '빈 반 없음'}</button>` : ''}${ls.map(l => { const bad = lsConflicts(l.date, l.pers, l.cls, l.id).length; return `<button type="button" class="ls-chip ${bad ? 'bad' : ''}" data-ls="${l.id}" title="${esc(l.prog + ' · ' + clsLabel(l.cls) + ' ' + lsPerLabel(l.pers) + (l.teacher ? ' · ' + l.teacher : '') + (l.place ? ' · ' + l.place : ''))}">${esc(clsLabel(l.cls))}<small>(${esc(l.prog)})</small></button>`; }).join('')}</td>`;
      }).join('') + '</tr>';
    }
    $('#ls-week').innerHTML = `<div class="tablewrap">${h}</tbody></table></div>`;
  } else {
    const list = all.filter(pick);
    const groups = {}; list.forEach(l => { (groups[l.prog || '이름 없음'] = groups[l.prog || '이름 없음'] || []).push(l); });
    $('#ls-list').innerHTML = Object.keys(groups).length ? Object.entries(groups).map(([g, ls]) => `<section class="ls-g"><h3>${esc(g)} <small>${ls.length}번</small></h3><div class="tablewrap"><table class="ls-lt"><thead><tr><th>날짜</th><th>교시</th><th>반</th><th>담당·장소</th><th></th></tr></thead><tbody>${ls.map(l => { const bad = lsConflicts(l.date, l.pers, l.cls, l.id); return `<tr class="${bad.length ? 'bad' : ''}"><td>${fmtMD(l.date)}</td><td>${lsPerLabel(l.pers)}</td><td>${esc(clsLabel(l.cls))}</td><td>${esc([l.teacher, l.place].filter(Boolean).join(' · '))}${bad.length ? ` <span class="ls-warn">겹침: ${esc(bad.join(', '))}</span>` : ''}</td><td>${S.canWrite ? `${IC_E(`data-ls="${l.id}"`)}` : ''}</td></tr>`; }).join('')}</tbody></table></div></section>`).join('')
      : '<p class="empty">아직 넣은 특별 수업이 없어요. "+ 일정 넣기"에서 모집 표를 그대로 붙여 넣거나, "빈 시간 찾아 정하기"로 반별 시간을 정해 보세요.</p>';
  }
}
/* 미리 보기 표 (붙여 넣기 · 빈 시간 찾기 공용) */
function lsRowsHtml(){
  const opts = c => lsClasses().map(x => `<option value="${x}" ${x === c ? 'selected' : ''}>${esc(clsLabel(x))}</option>`).join('');
  const per = p => [1, 2, 3, 4, 5, 6].map(x => `<label class="ls-pc"><input type="checkbox" data-lsp="${x}" ${(p || []).includes(x) ? 'checked' : ''}>${x}</label>`).join('');
  const prog = $('#lsf-prog').value.trim();
  return LS.rows.length ? `<table class="ls-pv"><thead><tr><th></th><th>날짜</th><th>교시</th><th>반</th><th>확인</th></tr></thead><tbody>${LS.rows.map((r, i) => {
    const bad = r.date && r.pers.length && r.cls ? lsConflicts(r.date, r.pers, r.cls, null, prog, LS.rows.filter((x, j) => j !== i && x.on)) : ['날짜·교시·반을 채워 주세요'];
    return `<tr data-lsr="${i}" class="${bad.length ? 'bad' : ''}"><td><input type="checkbox" data-lsf="on" ${r.on ? 'checked' : ''} aria-label="넣기"></td><td><input type="date" data-lsf="date" value="${r.date}"></td><td class="ls-pcs">${per(r.pers)}</td><td><select data-lsf="cls"><option value="">반</option>${opts(r.cls)}</select></td><td>${bad.length ? `<span class="ls-warn">${esc(bad.join(', '))}</span>` : '<span class="ls-ok">비어 있어요</span>'}</td></tr>`;
  }).join('')}</tbody></table>` : '<p class="hint" style="margin:0">아직 고른 시간이 없어요.</p>';
}
function lsRenderRows(){ $('#lsf-rows').innerHTML = lsRowsHtml(); $('#lsf-n').textContent = LS.rows.filter(r => r.on).length; $('#lsf-bulk').hidden = false; }
$('#lsb-date-go').onclick = () => { const v = $('#lsb-date').value; if (!v){ toast('맞출 날짜를 골라 주세요.'); return; } LS.rows.forEach(r => { if (r.on) r.date = v; }); lsRenderRows(); };
$('#lsb-per-go').onclick = () => { const ps = $$('#lsb-pers input:checked').map(x => +x.value); if (!ps.length){ toast('맞출 교시를 골라 주세요.'); return; } LS.rows.forEach(r => { if (r.on) r.pers = ps.slice(); }); lsRenderRows(); };
$('#lsb-all').onclick = () => {
  const v = $('#lsb-date').value || ymd(today()), ps = $$('#lsb-pers input:checked').map(x => +x.value);
  const have = new Set(LS.rows.map(r => r.cls));
  lsClasses().forEach(c => { if (!have.has(c)) LS.rows.push({on:true, date:v, pers:ps.slice(), cls:c}); });
  lsRenderRows();
};
function lsOpenAdd(){
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  LS.rows = []; $('#lsf-paste').value = ''; $('#lsf-prog').value = LS.prog !== 'all' ? LS.prog : ''; $('#lsf-teacher').value = ''; $('#lsf-place').value = '';
  $('#lsf-progs').innerHTML = [...new Set((S.lessons || []).map(l => l.prog).filter(Boolean))].map(p => `<option value="${esc(p)}">`).join('');
  const t = ymd(today()); $('#lsa-from').value = t; $('#lsa-to').value = ymd(addDays(today(), 28));
  lsRenderRows(); lsTab('paste'); closeDlgs(); openDlg('#dlg-ls');
}
function lsTab(t){ $$('#lsf-tabs button').forEach(b => b.setAttribute('aria-pressed', b.dataset.t === t)); $('#lsf-pastebox').hidden = t !== 'paste'; $('#lsf-autobox').hidden = t !== 'auto'; }
$('#ls-add').onclick = () => { lsOpenAdd(); };
$('#ls-auto').onclick = () => { lsOpenAdd(); lsTab('auto'); };
$('#lsf-tabs').addEventListener('click', e => { const b = e.target.closest('button[data-t]'); if (b) lsTab(b.dataset.t); });
$('#lsf-parse').onclick = () => {
  const rows = lsParse($('#lsf-paste').value);
  if (!rows.length){ toast('날짜·교시·반을 찾지 못했어요. "11/18 2교시 1반"처럼 한 줄에 하나씩 적어도 돼요.'); return; }
  LS.rows = LS.rows.concat(rows.map(r => Object.assign({on:true}, r))); lsRenderRows();
};
$('#lsf-one').onclick = () => { LS.rows.push({on:true, date:ymd(today()), pers:[], cls:''}); lsRenderRows(); };
$('#lsf-find').onclick = () => {
  const prog = $('#lsf-prog').value.trim() || '특별 수업';
  const order = lsClasses().slice(); if ($('#lsa-rev').checked) order.reverse();
  const o = {prog, from:$('#lsa-from').value, to:$('#lsa-to').value, times:Math.max(1, Math.min(10, +$('#lsa-times').value || 1)), len:Math.max(1, Math.min(3, +$('#lsa-len').value || 1)),
    wds:$$('#lsa-wds input:checked').map(x => +x.value), pers:$$('#lsa-pers input:checked').map(x => +x.value), order, oneAtATime:$('#lsa-one').checked, onePerDay:$('#lsa-day').checked, keepOrder:$('#lsa-keep').checked};
  if (!o.from || !o.to || o.to < o.from){ toast('기간을 확인해 주세요.'); return; }
  if (!o.wds.length || !o.pers.length){ toast('요일과 교시를 하나 이상 골라 주세요.'); return; }
  const res = lsAuto(o);
  LS.rows = res.map(r => ({on:r.ok, date:r.date, pers:r.pers, cls:r.cls}));
  lsRenderRows();
  const miss = res.filter(r => !r.ok).length;
  toast(miss ? `${res.length - miss}개는 정했고, ${miss}개는 기간 안에서 빈 시간을 못 찾았어요. 기간·요일·교시를 넓혀 보세요.` : `${res.length}개 모두 겹치지 않게 정했어요. 확인하고 저장해 주세요.`);
};
$('#lsf-rows').addEventListener('change', e => {
  const tr = e.target.closest('[data-lsr]'); if (!tr) return; const r = LS.rows[+tr.dataset.lsr];
  const f = e.target.dataset.lsf, p = e.target.dataset.lsp;
  if (f === 'on') r.on = e.target.checked; else if (f === 'date') r.date = e.target.value; else if (f === 'cls') r.cls = e.target.value;
  else if (p){ const n = +p; r.pers = e.target.checked ? [...new Set(r.pers.concat(n))].sort((a, b) => a - b) : r.pers.filter(x => x !== n); }
  lsRenderRows();
});
$('#lsf-save').onclick = async () => {
  const prog = $('#lsf-prog').value.trim(); if (!prog){ toast('수업 이름을 적어 주세요.'); $('#lsf-prog').focus(); return; }
  const rows = LS.rows.filter(r => r.on && r.date && r.pers.length && r.cls);
  if (!rows.length){ toast('넣을 시간이 없어요.'); return; }
  const bad = rows.filter((r, i) => lsConflicts(r.date, r.pers, r.cls, null, prog, rows.filter((x, j) => j !== i)).length);
  const b = $('#lsf-save');
  if (bad.length && !twoStep(b, `${bad.length}개가 겹쳐요. 그래도 저장`)) return;
  b.disabled = true;
  try {
    for (const r of rows) await S.db.collection('lessons').add({prog, date:r.date, pers:r.pers, cls:r.cls, teacher:$('#lsf-teacher').value.trim(), place:$('#lsf-place').value.trim(), createdBy:S.uid, createdAt:Date.now()});
    LS.prog = prog; LS.mon = mondayOf(rows[0].date); { const d0 = fromYmd(rows[0].date); LS.month = new Date(d0.getFullYear(), d0.getMonth(), 1); } closeDlgs(); toast(`${prog} ${rows.length}개를 넣었어요.`); renderLessons(); renderCal();
  } catch (er){ wErr(er, true); }
  b.disabled = false;
};
/* 한 칸 고치기 */
function lsOpenEdit(id){
  const l = (S.lessons || []).find(x => x.id === id); if (!l) return;
  LS.editId = id;
  $('#lse-title').textContent = `${l.prog} · ${clsLabel(l.cls)}`;
  $('#lse-date').value = l.date; $('#lse-prog').value = l.prog || ''; $('#lse-teacher').value = l.teacher || ''; $('#lse-place').value = l.place || '';
  $('#lse-cls').innerHTML = lsClasses().map(x => `<option value="${x}" ${x === l.cls ? 'selected' : ''}>${esc(clsLabel(x))}</option>`).join('');
  $$('#lse-pers input').forEach(x => { x.checked = (l.pers || []).includes(+x.value); });
  $$('#dlg-lse input, #dlg-lse select').forEach(x => { x.disabled = !S.canWrite; }); $('#lse-save').hidden = $('#lse-del').hidden = !S.canWrite;
  lseCheck(); closeDlgs(); openDlg('#dlg-lse');
}
function lseCheck(){
  const pers = $$('#lse-pers input:checked').map(x => +x.value);
  const bad = lsConflicts($('#lse-date').value, pers, $('#lse-cls').value, LS.editId);
  $('#lse-warn').innerHTML = bad.length ? `<span class="ls-warn">겹침: ${esc(bad.join(', '))}</span>` : '<span class="ls-ok">겹치는 수업이 없어요.</span>';
}
$('#dlg-lse').addEventListener('change', lseCheck);
$('#lse-save').onclick = async () => {
  const pers = $$('#lse-pers input:checked').map(x => +x.value);
  if (!$('#lse-date').value || !pers.length){ toast('날짜와 교시를 골라 주세요.'); return; }
  try { await S.db.doc('lessons/' + LS.editId).update({date:$('#lse-date').value, pers, cls:$('#lse-cls').value, prog:$('#lse-prog').value.trim(), teacher:$('#lse-teacher').value.trim(), place:$('#lse-place').value.trim(), updatedAt:Date.now()}); closeDlgs(); toast('고쳤어요.'); }
  catch (er){ wErr(er, true); }
};
$('#lse-del').onclick = async () => { const b = $('#lse-del'); if (!twoStep(b, '지울까요?')) return; try { await S.db.doc('lessons/' + LS.editId).delete(); closeDlgs(); toast('지웠어요.'); } catch (er){ wErr(er, true); } };
$('#pg-lessons-body').addEventListener('click', e => { const b = e.target.closest('[data-ls]'); if (b) lsOpenEdit(b.dataset.ls); });
/* 4. 특별수업 주간표: 반마다 빈 시간 보기 (전담·다른 수업과 안 겹치는 반) */
function lsFreeCls(k, p){ return lsClasses().filter(c => !lsConflicts(k, [p], c, null, '', []).length); }
$('#pg-lessons-body').addEventListener('click', e => {
  const f = e.target.closest('[data-lsfree]'); if (!f) return;
  e.stopPropagation();
  if (!S.canWrite){ toast('학년 공간을 고칠 권한이 없어요.'); return; }
  const [k, p] = f.dataset.lsfree.split('|'); const cs = lsFreeCls(k, +p);
  lsOpenAdd(); LS.rows = cs.map(c => ({on:true, date:k, pers:[+p], cls:c})); lsRenderRows();
  toast(`${fromYmd(k).getMonth() + 1}/${fromYmd(k).getDate()} ${p}교시가 빈 ${cs.length}개 반을 넣어 뒀어요. 필요 없는 반은 체크를 풀고 저장하세요.`);
}, true);
$('#ls-free').addEventListener('change', e => { LS.free = e.target.checked; try { localStorage.setItem('gyomu.lsFree', LS.free ? '1' : ''); } catch (x){} renderLessons(); });
try { LS.free = localStorage.getItem('gyomu.lsFree') === '1'; $('#ls-free').checked = LS.free; } catch (x){}

$('#ls-prev').onclick = () => { if (LS.view === 'month') LS.month = new Date(LS.month.getFullYear(), LS.month.getMonth() - 1, 1); else LS.mon = ymd(addDays(fromYmd(lsWeekStart()), -7)); renderLessons(); };
$('#ls-next').onclick = () => { if (LS.view === 'month') LS.month = new Date(LS.month.getFullYear(), LS.month.getMonth() + 1, 1); else LS.mon = ymd(addDays(fromYmd(lsWeekStart()), 7)); renderLessons(); };
$('#ls-today').onclick = () => { const t = today(); LS.mon = mondayOf(ymd(t)); LS.month = new Date(t.getFullYear(), t.getMonth(), 1); renderLessons(); };
$('#ls-view').addEventListener('click', e => { const b = e.target.closest('button[data-v]'); if (!b) return; LS.view = b.dataset.v; renderLessons(); });
$('#ls-prog').addEventListener('change', e => { LS.prog = e.target.value; renderLessons(); });
$('#ls-cls').addEventListener('change', e => { LS.cls = e.target.value; renderLessons(); });
/* 전담 시간표 */
function lsJdRender(){
  const c = LS.jdCls, m = LS.jd[c] || {};
  $('#jd-cls').innerHTML = lsClasses().map(x => `<button type="button" class="stab" data-jdc="${x}" ${x === c ? 'aria-current="page"' : ''}>${esc(clsLabel(x))}</button>`).join('');
  let h = '<table class="ls-jdt"><thead><tr><th></th>' + ['월', '화', '수', '목', '금'].map(w => `<th>${w}</th>`).join('') + '</tr></thead><tbody>';
  for (let p = 1; p <= LS_PER; p++) h += `<tr><th>${p}</th>` + [1, 2, 3, 4, 5].map(wd => `<td><input type="text" data-jd="${wd}-${p}" value="${esc(((m[wd] || [])[p - 1]) || '')}" placeholder="" aria-label="${'월화수목금'[wd - 1]} ${p}교시 전담"></td>`).join('') + '</tr>';
  $('#jd-grid').innerHTML = h + '</tbody></table>';
}
/* 담임 연간 시간표(나의 공간)에서 요일·교시마다 가장 자주 나온 과목을 뽑아요 */
function lsMyWeekly(){
  const cnt = {};
  const add = (wd, p, sub) => { sub = String(sub || '').trim(); if (!sub) return; const k = wd + '-' + p; (cnt[k] = cnt[k] || {}); cnt[k][sub] = (cnt[k][sub] || 0) + 1; };
  ((S.ttplan && S.ttplan.terms) || []).forEach(t => (t.weeks || []).forEach(w => (w.days || []).forEach((d, i) => { if (d && !d.off) (d.s || []).forEach((x, p) => add(i + 1, p + 1, x)); })));
  const base = S.profile.timetable || {};
  [1, 2, 3, 4, 5].forEach(wd => (base[wd] || []).forEach((x, p) => add(wd, p + 1, x)));
  const out = {};
  Object.entries(cnt).forEach(([k, m]) => { const [wd, p] = k.split('-').map(Number); const top = Object.entries(m).sort((a, b) => b[1] - a[1])[0]; (out[wd] = out[wd] || ['', '', '', '', '', ''])[p - 1] = top ? top[0] : ''; });
  return out;
}
const JD_GUESS = /^(영어?|과학?|체육?|음악?|미술?|도덕?|실과?|원어민|코딩|정보)$/;
function lsJdMine(){
  const mine = clsCanon(S.profile.myClass || ''), wk = lsMyWeekly();
  const subs = [...new Set(Object.values(wk).flat().filter(Boolean))];
  $('#jd-mine').hidden = !(S.uid && mine && subs.length);
  if ($('#jd-mine').hidden) return;
  const saved = S.settings.jdSubjects || [];
  $('#jd-subs').innerHTML = subs.map(x => `<label class="ls-pc"><input type="checkbox" value="${esc(x)}" ${(saved.length ? saved.includes(x) : JD_GUESS.test(x)) ? 'checked' : ''}>${esc(x)}</label>`).join('');
}
$('#jd-take').onclick = () => {
  const mine = clsCanon(S.profile.myClass || ''); const pick = $$('#jd-subs input:checked').map(x => x.value);
  if (!pick.length){ toast('전담 과목을 하나 이상 골라 주세요.'); return; }
  const wk = lsMyWeekly(), m = {};
  [1, 2, 3, 4, 5].forEach(wd => { m[wd] = ((wk[wd]) || ['', '', '', '', '', '']).map(x => pick.includes(x) ? x : ''); });
  LS.jd = Object.assign({}, LS.jd, {[mine]:m}); LS.jdCls = mine; lsJdRender();
  if (S.canWrite) S.db.doc('grade/settings').update({jdSubjects:pick}).catch(() => {});
  toast(`${clsLabel(mine)} 전담 시간을 채웠어요. 확인하고 저장해 주세요.`);
};
$('#ls-jd').onclick = () => { LS.jdCls = LS.cls !== 'all' ? LS.cls : (clsCanon(S.profile.myClass || '') || lsClasses()[0]); lsJdRender(); lsJdMine(); $$('#jd-grid input').forEach(x => { x.disabled = !S.canWrite; }); closeDlgs(); openDlg('#dlg-jd'); };
$('#jd-cls').addEventListener('click', e => { const b = e.target.closest('[data-jdc]'); if (!b) return; lsJdCollect(); LS.jdCls = b.dataset.jdc; lsJdRender(); });
function lsJdCollect(){
  const c = LS.jdCls, m = {};
  $$('#jd-grid input').forEach(x => { const [wd, p] = x.dataset.jd.split('-').map(Number); (m[wd] = m[wd] || ['', '', '', '', '', ''])[p - 1] = x.value.trim(); });
  LS.jd = Object.assign({}, LS.jd, {[c]:m});
}
$('#jd-save').onclick = async () => {
  lsJdCollect();
  try { await S.db.doc('grade/jdtt').set({map:LS.jd, updatedBy:S.uid, updatedAt:Date.now()}); closeDlgs(); toast('전담 시간표를 저장했어요. 이제 이 시간과 겹치면 알려 드려요.'); renderLessons(); }
  catch (er){ wErr(er, true); }
};
$('#jd-paste').addEventListener('paste', e => {
  const t = (e.clipboardData || window.clipboardData).getData('text'); if (!t || !/\t/.test(t)) return;
  e.preventDefault();
  const rows = t.replace(/\r/g, '').split('\n').filter(x => x.trim()).map(r => r.split('\t'));
  const body = rows.filter(r => r.length >= 5).slice(-LS_PER);
  const m = {}; body.forEach((r, i) => { const cells = r.length >= 6 ? r.slice(-5) : r.slice(0, 5); cells.forEach((v, j) => { (m[j + 1] = m[j + 1] || ['', '', '', '', '', ''])[i] = v.trim(); }); });
  LS.jd = Object.assign({}, LS.jd, {[LS.jdCls]:m}); lsJdRender(); toast('붙여 넣었어요. 전담이 아닌 과목은 지우고 저장해 주세요.');
});
/* 달력·나의 공간에 보이기 */
function lsOn(k, cls){ return (S.lessons || []).filter(l => l.date === k && (!cls || l.cls === cls)).sort((a, b) => (a.pers[0] || 0) - (b.pers[0] || 0)); }

/* ---------- 새 학년도 · 지난 학년도 보관함 ---------- */
const ARC_KEYS = {
  settings:() => 'grade/settings', events:() => 'events', lessons:() => 'lessons', jdtt:() => 'grade/jdtt', surveys:() => 'surveys', surveyv:() => 'surveyv', banpy:() => 'grade/banpy', tasks:() => 'tasks', notices:() => 'notices', links:() => 'links', ops:() => 'ops', phrases:() => 'phrases',
  gmemo:() => 'grade/memo', budget:() => 'budget', roster:() => 'roster', tabs:() => 'tabs',
  profile:() => PROFILE(), stunotes:() => STUNOTES(), mphrases:() => PROFILE() + '/phrases', mbudget:() => PROFILE() + '/budget', mops:() => PROFILE() + '/ops', journal:() => PROFILE() + '/journal',
  notes:() => NOTES(), ttplan:() => TTPLAN(), sheet:() => SHEET()
};
const NY_G = [
  ['events', '학년 일정', '새 학년도 첫날보다 앞선 날짜만', true],
  ['tasks', '학년 할 일', '끝낸 것과 기한이 지난 것', true],
  ['notices', '협의·공지', '댓글·투표까지', true],
  ['lessons', '특별 수업 일정', '새 학년도 첫날보다 앞선 것만', true],
  ['surveys', '학년 수요조사', '응답까지', true],
  ['budget', '학년 예산', '', true],
  ['roster', '학년 명부', '', true],
  ['tabs', '새로 만든 탭', '탭과 표 내용까지', false],
  ['links', '수업자료 링크', '', false],
  ['ops', '운영자료', '', false],
  ['phrases', '자주 쓰는 문구 (학년)', '', false],
  ['memo', '학년 참고사항', '', false]
];
const NY_M = [
  ['journal', '학급일지 기록', '상담·출결·행발·할 일 기록', true],
  ['days', '날짜별 학급일지 칸', '그날 계획·메모 칸', true],
  ['students', '우리 반 학생', '명부·학생별 행발 모음·체크리스트·자리', true],
  ['tt', '시간표·수업 계획', '', true],
  ['mbudget', '학급 예산', '', true],
  ['notes', '메모', '', false],
  ['mphrases', '자주 쓰는 문구 (나만)', '', false]
];
const ARCS = () => `data/users/${S.uid}/arcs`;
const ARC_PART = 80000;
const nyYear = () => { const d = today(); return d.getMonth() < 3 ? d.getFullYear() - 1 : d.getFullYear(); };
function arcRel(p){ const pre = `data/users/${S.uid}/`; return S.uid && p.startsWith(pre) ? '~/' + p.slice(pre.length) : p; }
function arcSnapOf(p){
  const docsObj = (S.arc && S.arc.docs) || {};
  const rel = arcRel(p);
  const one = (r, abs) => { const d = docsObj[r]; return {id:abs.split('/').pop(), exists:!!d, data:() => d ? JSON.parse(JSON.stringify(d)) : undefined, metadata:{fromCache:false, hasPendingWrites:false}}; };
  if (p.split('/').length % 2 === 0) return one(rel, p);
  const pre = rel + '/';
  const ds = Object.keys(docsObj).filter(k => k.startsWith(pre) && !k.slice(pre.length).includes('/')).sort().map(k => one(k, p + '/' + k.slice(pre.length)));
  return {docs:ds, size:ds.length, empty:!ds.length, docChanges:() => [], metadata:{fromCache:false, hasPendingWrites:false}};
}
function arcDb(){
  const deny = async () => { throw {code:'read_only', message:'지난 학년도 기록은 볼 수만 있어요.'}; };
  const sub = p => n => { setTimeout(() => { if (S.arc) n(arcSnapOf(p)); }, 0); return () => {}; };
  const doc = p => ({id:p.split('/').pop(), path:p, get:async () => arcSnapOf(p), set:deny, update:deny, delete:deny, acquire:async () => ({acquired:false}), onSnapshot:sub(p), collection:x => col(p + '/' + x)});
  const col = p => { const q = {path:p, doc:id => doc(p + '/' + (id || rid())), add:deny, where:() => q, orderBy:() => q, limit:() => q, get:async () => arcSnapOf(p), onSnapshot:sub(p)}; return q; };
  return {doc, collection:col};
}
function enterArc(label, docsObj, has, cut){
  if (!S.arc){ S.liveDb = S.db; S.arcPrevCW = S.canWrite; }
  S.arc = {label, docs:docsObj, has, cut:cut || ''};
  S.db = arcDb(); S.canWrite = false;
  document.body.classList.add('ro', 'arc');
  $('#arcbar').hidden = false;
  $('#arc-what').textContent = `${label} 보관함을 보는 중` + (has.g && !has.m ? ' (학년 공간만 보관됨)' : !has.g && has.m ? ' (나의 공간만 보관됨)' : '');
  // 그해 마지막 기록이 있는 달로 달력을 옮겨요
  let last = '';
  Object.keys(docsObj).forEach(k => { const d = docsObj[k]; const v = /^events\//.test(k) ? d.date : /^~\/profile\/journal\//.test(k) ? d.date : ''; if (v && v > last && v < (S.arc.cut || '9999')) last = v; });
  if (last){ const d = fromYmd(last); S.month = new Date(d.getFullYear(), d.getMonth(), 1); S.selDate = last; S.jDate = last; }
  Object.keys(S.reg || {}).forEach(k => { if (ARC_KEYS[k]) try { S.reg[k](arcSnapOf(ARC_KEYS[k]())); } catch (e){ console.error(e); } });
  listenRows(); listenDaily(); if (S.uid) listenDay();
  closeDlgs(); renderStrip(); renderAll(); window.scrollTo(0, 0);
}
function exitArc(){
  if (!S.arc) return;
  S.arc = null; S.db = S.liveDb; S.canWrite = S.arcPrevCW;
  document.body.classList.remove('arc'); if (S.canWrite) document.body.classList.remove('ro');
  $('#arcbar').hidden = true;
  const d = today(); S.month = new Date(d.getFullYear(), d.getMonth(), 1); S.selDate = ymd(d); S.jDate = ymd(d);
  Object.keys(S.reg || {}).forEach(k => { if (ARC_KEYS[k] && S.liveSnap[k]) try { S.reg[k](S.liveSnap[k]); } catch (e){ console.error(e); } });
  listenRows(); listenDaily(); if (S.uid) listenDay();
  renderStrip(); renderAll(); window.scrollTo(0, 0);
  toast('지금 학년도로 돌아왔어요.');
}
$('#arc-exit').onclick = exitArc;
document.addEventListener('beforeinput', e => {
  if (!S.arc || !e.target.closest || !e.target.closest('main')) return;
  e.preventDefault(); toast('지난 학년도 기록은 볼 수만 있어요.');
}, true);

/* 보관함 목록 */
async function arcList(){
  const db = S.liveDb && S.arc ? S.liveDb : S.db; if (!db) return [];
  const by = {};
  try { const snap = await db.collection('archive').get(); snap.docs.forEach(d => { const m = d.data(); if (m && m.label) (by[m.label] = by[m.label] || {label:m.label}).g = Object.assign({key:d.id}, m); }); } catch (e){}
  if (S.uid) try { const s = await db.doc(ARCS()).get(); ((s.exists && s.data().list) || []).forEach(m => { if (m && m.label) (by[m.label] = by[m.label] || {label:m.label}).m = m; }); } catch (e){}
  if (window.__GAS_MODE && window.__gasCall) try { ((await window.__gasCall('pastArchives')) || []).forEach(x => { if (x && x.label && !(by[x.label] && by[x.label].g)) (by[x.label] = by[x.label] || {label:x.label}).x = x; }); } catch (e){}
  return Object.values(by).sort((a, b) => ((b.g || b.x || b.m).at || 0) - ((a.g || a.x || a.m).at || 0));
}
async function renderArcList(){
  const box = $('#arc-list'); if (!box) return;
  box.innerHTML = '<p class="hint" style="margin:0">보관함을 찾는 중…</p>';
  const list = await arcList(); ARC.list = list;
  box.innerHTML = list.length ? list.map((a, i) => {
    const m = a.g || a.x || a.m; const when = m.at ? fmtMD(ymd(new Date(m.at))) : '';
    const what = [a.g ? '학년 공간' : a.x ? `${a.x.gname || ''} 학년 공간(예전 동학년)`.trim() : '', a.m ? '나의 공간' : ''].filter(Boolean).join(' · ');
    const cur = S.arc && S.arc.label === a.label;
    return `<div class="arc-it"><b>${esc(a.label)}</b><span class="hint">${what}${when ? ' · ' + when + ' 보관' : ''}</span>${cur ? '<span class="chip">보는 중</span>' : `<button type="button" class="btn small" data-arc-open="${i}">열어 보기</button>`}</div>`;
  }).join('') : '<p class="hint" style="margin:0">아직 보관한 학년도가 없어요.</p>';
}
const ARC = {list:[]};
$('#arc-list').addEventListener('click', async e => {
  const b = e.target.closest('[data-arc-open]'); if (!b) return;
  const a = ARC.list[+b.dataset.arcOpen]; if (!a) return;
  b.disabled = true; b.textContent = '여는 중…';
  try {
    const db = S.arc ? S.liveDb : S.db;
    const docsObj = {}; let cut = '';
    const load = async (base, n) => { let j = ''; for (let i = 0; i < n; i++){ const sn = await db.doc(`${base}/${i}`).get(); if (!sn.exists) throw {code:'missing'}; j += sn.data().d || ''; } return JSON.parse(j); };
    if (a.g){ const o = await load(`archive/${a.g.key}/p`, a.g.parts); Object.assign(docsObj, o.docs || {}); cut = a.g.cut || cut; }
    else if (a.x){ let j = ''; for (let i = 0; i < a.x.parts; i++){ const d = await window.__gasCall('pastArcPart', a.x.sid, `archive/${a.x.key}/p/${i}`); if (!d) throw {code:'missing'}; j += d.d || ''; } const o = JSON.parse(j); Object.assign(docsObj, o.docs || {}); cut = a.x.cut || cut; }
    if (a.m){ const o = await load(`${ARCS()}/${a.m.key}`, a.m.parts); Object.assign(docsObj, o.docs || {}); cut = cut || a.m.cut || ''; }
    enterArc(a.label, docsObj, {g:!!(a.g || a.x), m:!!a.m}, cut);
    toast(`${a.label} 기록을 열었어요. 위 막대에서 지금으로 돌아갈 수 있어요.`);
  } catch (er){ b.disabled = false; b.textContent = '열어 보기'; toast('보관함을 열지 못했어요. 잠시 뒤 다시 눌러 주세요.'); }
});
$('#open-settings').addEventListener('click', () => { renderArcList(); });

/* 새 학년도 시작하기 */
$('#ny-open').onclick = () => {
  if (S.arc){ toast('지금 학년도로 돌아온 뒤에 시작할 수 있어요.'); return; }
  if (!S.db || !S.uid){ toast('로그인한 상태에서만 할 수 있어요.'); return; }
  const y = nyYear();
  $('#ny-label').value = `${y}학년도`; $('#ny-cut').value = `${y + 1}-03-01`;
  const gOk = !!(S.isOwner && S.canWrite);
  const box = (list, on) => list.map(([k, n, h, def]) => `<label for="ny-${k}"><input type="checkbox" id="ny-${k}" data-ny="${k}" ${def && on ? 'checked' : ''} ${on ? '' : 'disabled'}><span>${n}${h ? `<small>${h}</small>` : ''}</span></label>`).join('');
  $('#ny-g-checks').innerHTML = box(NY_G, gOk); $('#ny-g-note').hidden = gOk;
  $('#ny-m-checks').innerHTML = box(NY_M, true);
  $('#ny-prog').textContent = '체크한 것만 비워요. 체크하지 않은 것은 새 학년도에도 그대로 남아요.';
  $('#ny-go').disabled = false; $('#ny-go').textContent = '보관하고 비우기';
  closeDlgs(); openDlg('#dlg-newyear');
};
async function colAll(path){
  const db = S.db;
  if (db.listPaths){ const ps = await db.listPaths(path); const out = []; for (const p of ps){ const sn = await db.doc(p).get(); if (sn.exists) out.push([p, sn.data()]); } return out; }
  const snap = await db.collection(path).get(); return snap.docs.map(d => [path + '/' + d.id, d.data()]);
}
async function delMany(paths, prog){
  let done = 0; const total = paths.length; if (!total) return;
  const db = S.db;
  if (db.bulkDelete){
    try { for (let i = 0; i < paths.length; i += 120){ await db.bulkDelete(paths.slice(i, i + 120)); done = Math.min(total, i + 120); prog(done, total); } return; }
    catch (e){ if (!/bulkDelete|찾을 수 없|not found/i.test(String((e && e.message) || e))) throw e; }
  }
  let k = 0;
  const worker = async () => { while (k < paths.length){ const p = paths[k++]; try { await db.doc(p).delete(); } catch (e){ if (!e || e.code !== 'not_found') throw e; } done++; prog(done, total); } };
  await Promise.all([worker(), worker(), worker(), worker()]);
}
async function arcSave(base, docsObj, prog){
  const json = JSON.stringify({v:1, docs:docsObj});
  const n = Math.max(1, Math.ceil(json.length / ARC_PART));
  for (let i = 0; i < n; i++){ await S.db.doc(`${base}/${i}`).set({d:json.slice(i * ARC_PART, (i + 1) * ARC_PART)}); prog(i + 1, n); }
  return {parts:n, size:json.length};
}
$('#ny-form').addEventListener('submit', async ev => {
  ev.preventDefault();
  const go = $('#ny-go'); if (go.disabled) return;
  const label = $('#ny-label').value.trim().replace(/\s+/g, ' ') || `${nyYear()}학년도`;
  const cut = $('#ny-cut').value || `${nyYear() + 1}-03-01`;
  const cutTs = fromYmd(cut).getTime();
  const pick = new Set($$('#ny-form [data-ny]').filter(x => x.checked && !x.disabled).map(x => x.dataset.ny));
  const gOk = !!(S.isOwner && S.canWrite);
  if (!twoStep(go, '정말 할까요? 한 번 더 눌러요')) return;
  go.disabled = true; $$('#ny-form input').forEach(x => { x.disabled = true; });
  const P = $('#ny-prog'); const say = t => { P.textContent = t; };
  const key = 'y' + (label.match(/\d{4}/) || [''])[0] + '-' + rid();
  try {
    /* 1. 학년 공간 모으기 */
    let gDocs = null;
    if (gOk){
      say('학년 공간 기록을 모으는 중…'); gDocs = {};
      for (const c of ['events', 'tasks', 'notices', 'links', 'ops', 'phrases', 'budget', 'roster', 'tabs', 'daily', 'lessons', 'surveys', 'surveyv']) (await colAll(c)).forEach(([p, d]) => { gDocs[p] = d; });
      for (const p of Object.keys(gDocs).filter(p => /^tabs\/[^/]+$/.test(p))) (await colAll(p + '/rows')).forEach(([q, d]) => { gDocs[q] = d; });
      for (const p of ['grade/settings', 'grade/memo', 'grade/jdtt', 'grade/banpy']){ const sn = await S.db.doc(p).get(); if (sn.exists) gDocs[p] = sn.data(); }
    }
    /* 2. 나의 공간 모으기 */
    say('나의 공간 기록을 모으는 중…');
    const mDocs = {}; const pre = `data/users/${S.uid}`;
    let top = [];
    try { top = await colAll(pre); } catch (e){ top = []; }
    if (!top.length){ for (const p of [PROFILE(), NOTES(), SHEET(), STUNOTES(), TTPLAN(), ROUTINE(), SEATDOC()]){ try { const sn = await S.db.doc(p).get(); if (sn.exists) top.push([p, sn.data()]); } catch (e){} } }
    top.forEach(([p, d]) => { if (!/\/(arcs|gcal)$/.test(p) && !/\/of_[^/]+$/.test(p)) mDocs[arcRel(p)] = d; });
    if (!top.some(([p]) => /\/d-\d{4}-\d{2}-\d{2}$/.test(p))){
      // 날짜 칸 목록을 못 받으면 지난 한 해를 하루씩 찾아봐요
      const ds = []; for (let d = addDays(fromYmd(cut), -400); d < fromYmd(cut); d = addDays(d, 1)) ds.push(ymd(d));
      let i = 0; const w = async () => { while (i < ds.length){ const k = ds[i++]; try { const sn = await S.db.doc(DAYPATH(k)).get(); if (sn.exists) mDocs[arcRel(DAYPATH(k))] = sn.data(); } catch (e){} } };
      await Promise.all([w(), w(), w(), w(), w(), w()]);
    }
    for (const c of ['journal', 'phrases', 'budget', 'ops']) (await colAll(PROFILE() + '/' + c)).forEach(([p, d]) => { mDocs[arcRel(p)] = d; });
    /* 3. 보관함에 넣기 */
    const at = Date.now();
    if (gDocs){
      const r = await arcSave(`archive/${key}/p`, gDocs, (i, n) => say(`학년 공간 보관함에 넣는 중… ${i}/${n}`));
      await S.db.doc(`archive/${key}`).set({label, at, by:S.uid, cut, parts:r.parts, size:r.size, count:Object.keys(gDocs).length});
    }
    const rm = await arcSave(`${ARCS()}/${key}`, mDocs, (i, n) => say(`나의 공간 보관함에 넣는 중… ${i}/${n}`));
    const old = await S.db.doc(ARCS()).get();
    const list = ((old.exists && old.data().list) || []).concat([{key, label, at, cut, parts:rm.parts, size:rm.size, count:Object.keys(mDocs).length}]);
    await S.db.doc(ARCS()).set({list});
    if (GAS && window.__gasCall){ say('구글 드라이브에 시트 백업본도 만드는 중…'); try { await window.__gasCall('backupCopy', label, !!gDocs); } catch (e){} }
    /* 4. 고른 것 비우기 */
    const del = [];
    if (gDocs){
      Object.keys(gDocs).forEach(p => {
        const d = gDocs[p] || {}; const c = p.split('/')[0];
        if (c === 'events' && pick.has('events') && (d.date ? d.date < cut : (d.createdAt || 0) < cutTs)) del.push(p);
        else if (c === 'daily' && pick.has('events') && p.split('/')[1] < cut) del.push(p);
        else if (c === 'tasks' && pick.has('tasks') && !(d.due && d.due >= cut && !d.done)) del.push(p);
        else if (c === 'notices' && pick.has('notices') && (d.createdAt || 0) < cutTs) del.push(p);
        else if (c === 'lessons' && pick.has('lessons') && (d.date || '') < cut) del.push(p);
        else if ((c === 'budget' || c === 'roster' || c === 'links' || c === 'ops' || c === 'phrases' || c === 'tabs') && pick.has(c)) del.push(p);
        else if ((c === 'surveys' || c === 'surveyv') && pick.has('surveys')) del.push(p);
        else if (p === 'grade/banpy' && pick.has('banpy')) del.push(p);
        else if (p === 'grade/memo' && pick.has('memo')) del.push(p);
      });
    }
    Object.keys(mDocs).forEach(r => {
      const d = mDocs[r] || {}; const p = `${pre}/${r.slice(2)}`;
      if (/^~\/profile\/journal\//.test(r) && pick.has('journal') && (d.date ? d.date < cut : (d.createdAt || 0) < cutTs)) del.push(p);
      else if (/^~\/d-(\d{4}-\d{2}-\d{2})$/.test(r) && pick.has('days') && r.slice(4) < cut) del.push(p);
      else if (/^~\/(stunotes|sheet|seat)$/.test(r) && pick.has('students')) del.push(p);
      else if (r === '~/ttplan' && pick.has('tt')) del.push(p);
      else if (/^~\/profile\/budget\//.test(r) && pick.has('mbudget')) del.push(p);
      else if (r === '~/notes' && pick.has('notes')) del.push(p);
      else if (/^~\/profile\/phrases\//.test(r) && pick.has('mphrases')) del.push(p);
    });
    await delMany(del, (i, n) => say(`고른 기록을 비우는 중… ${i}/${n}`));
    if (pick.has('students') || pick.has('tt')){
      if (pick.has('students')){ S.profile.roster = []; S.profile.rosterExtra = []; }
      if (pick.has('tt')) S.profile.timetable = {};
      saveProfile();
    }
    say(`끝났어요. "${label}" 보관함에 ${gDocs ? `학년 공간 ${Object.keys(gDocs).length}개, ` : ''}나의 공간 ${Object.keys(mDocs).length}개 기록을 넣고, ${del.length}개를 비웠어요. 설정의 "새 학년도 · 지난 학년도"에서 열어 볼 수 있어요.`);
    go.textContent = '끝났어요'; toast(`${label} 보관을 마쳤어요.`);
  } catch (e){
    console.error(e);
    say('중간에 멈췄어요. 보관함을 다 넣기 전이면 아무것도 지우지 않았어요. 잠시 뒤 다시 해 주세요. (' + String((e && (e.message || e.code)) || e).slice(0, 80) + ')');
    go.disabled = false; go.textContent = '다시 하기'; $$('#ny-form input').forEach(x => { x.disabled = x.dataset.ny && NY_G.some(g => g[0] === x.dataset.ny) && !gOk; });
  }
});

/* 첫 화면 길 찾기는 모든 상태가 준비된 뒤에 (특별수업 등에서 새로고침할 때 오류 나지 않게) */
(() => {
  let r0 = routeOf(location.hash);
  if (!location.hash || location.hash === '#'){ try { const v = localStorage.getItem('gyomu.lastRoute'); if (v && /^[A-Za-z0-9_-]+$/.test(v)){ r0 = v; history.replaceState(null, '', '#' + v); } } catch (e){} }
  applyRoute(r0);
})();
boot();
})();
