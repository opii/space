// Validates a Serbian (Cyrillic) translation against the English markdown source.
// Usage: node check_sr.mjs <name> [<name> ...]   (name = file stem, e.g. poincare_curves)
//        node check_sr.mjs --all
import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';
const require = createRequire(import.meta.url);
const katex = require('katex');

const DIR = path.dirname(new URL(import.meta.url).pathname);
const ROOT = path.resolve(DIR, '..');
const EN = path.join(ROOT, 'work', 'en');
const SR = path.join(ROOT, 'work', 'sr');

// Same tokenizer as assets/site.js: returns math segments + the markdown with math removed.
export function splitMath(md) {
  const math = [];
  let text = '';
  let i = 0;
  const n = md.length;
  while (i < n) {
    const atLineStart = i === 0 || md[i - 1] === '\n';
    if (atLineStart && (md.startsWith('```', i) || md.startsWith('~~~', i))) {
      const fence = md.slice(i, i + 3);
      let close = md.indexOf('\n' + fence, i + 3);
      let end = close === -1 ? n : md.indexOf('\n', close + 1);
      if (end === -1) end = n;
      text += md.slice(i, end);
      i = end;
      continue;
    }
    const c = md[i];
    if (c === '\\' && md[i + 1] === '$') { text += '\\$'; i += 2; continue; }
    if (c === '`') {
      let j = i;
      while (md[j] === '`') j++;
      const ticks = md.slice(i, j);
      const close = md.indexOf(ticks, j);
      if (close !== -1) { text += md.slice(i, close + ticks.length); i = close + ticks.length; continue; }
      text += ticks; i = j; continue;
    }
    if (c === '$' && md[i + 1] === '$') {
      const close = md.indexOf('$$', i + 2);
      if (close !== -1) {
        math.push({ tex: md.slice(i + 2, close), display: true });
        text += '';
        i = close + 2;
        continue;
      }
    }
    if (c === '$' && i + 1 < n && !/\s/.test(md[i + 1])) {
      let k = i + 1;
      let found = -1;
      while (k < n && md[k] !== '\n') {
        if (md[k] === '\\') { k += 2; continue; }
        if (md[k] === '$') {
          if (!/\s/.test(md[k - 1]) && !/\d/.test(md[k + 1] || '')) found = k;
          break;
        }
        k++;
      }
      if (found !== -1) {
        math.push({ tex: md.slice(i + 1, found), display: false });
        text += '';
        i = found + 1;
        continue;
      }
    }
    text += c;
    i++;
  }
  return { math, text };
}

function structure(md) {
  const lines = md.split('\n');
  let inFence = false;
  const s = { h1: 0, h2: 0, h3: 0, h4: 0, hr: 0, li: 0, ol: 0, table: 0, quote: 0, fence: 0, svg: 0 };
  const fences = [];
  let cur = null;
  for (const l of lines) {
    if (/^(```|~~~)/.test(l)) {
      s.fence++;
      if (!inFence) { cur = [l]; } else { cur.push(l); fences.push(cur.join('\n')); cur = null; }
      inFence = !inFence;
      continue;
    }
    if (inFence) { cur.push(l); continue; }
    let m;
    if ((m = /^(#{1,4})\s/.exec(l))) s['h' + m[1].length]++;
    if (/^---+\s*$/.test(l)) s.hr++;
    if (/^\s*[*-]\s/.test(l) && !/^---/.test(l)) s.li++;
    if (/^\s*\d+\.\s/.test(l)) s.ol++;
    if (/^\s*\|/.test(l)) s.table++;
    if (/^\s*>/.test(l)) s.quote++;
    if (/<svg\b/.test(l)) s.svg++;
  }
  return { s, fences };
}

function svgSkeleton(md) {
  const out = [];
  const re = /<svg\b[\s\S]*?<\/svg>/g;
  let m;
  while ((m = re.exec(md))) {
    // strip text node contents, keep tags + attributes
    out.push(m[0].replace(/>([^<]*)</g, (all, inner) => (inner.trim() ? '>#<' : '><')));
  }
  return out;
}

function multiset(arr) {
  const map = new Map();
  for (const x of arr) map.set(x, (map.get(x) || 0) + 1);
  return map;
}

function latinRuns(text) {
  // remove html tags, urls, inline code, math placeholders
  let t = text
    .replace(/<svg\b[\s\S]*?<\/svg>/g, (svg) => svg.replace(/<[^>]*>/g, ' '))
    .replace(/<[^>]*>/g, ' ')
    .replace(/```[\s\S]*?```/g, ' ')
    .replace(/`[^`]*`/g, ' ')
    .replace(/\]\([^)]*\)/g, ' ')
    .replace(/https?:\S+/g, ' ');
  const runs = [];
  const re = /\b([A-Za-z][A-Za-z'’-]*)(?:[\s,]+[A-Za-z][A-Za-z'’-]*){3,}/g;
  let m;
  while ((m = re.exec(t))) runs.push(m[0].replace(/\s+/g, ' ').slice(0, 90));
  return runs;
}

function check(name) {
  const enPath = path.join(EN, name + '.md');
  const srPath = path.join(SR, name + '.md');
  const errors = [];
  const warnings = [];
  if (!fs.existsSync(srPath)) return { name, errors: ['missing ' + srPath], warnings };
  const en = fs.readFileSync(enPath, 'utf8');
  const sr = fs.readFileSync(srPath, 'utf8');

  const E = splitMath(en), S = splitMath(sr);
  const ek = E.math.map((m) => (m.display ? '$$' : '$') + m.tex);
  const sk = S.math.map((m) => (m.display ? '$$' : '$') + m.tex);
  const em = multiset(ek), sm = multiset(sk);
  for (const [k, v] of em) {
    const w = sm.get(k) || 0;
    if (w < v) errors.push(`math missing/changed in SR (${v - w}x): ${k.slice(0, 120)}`);
  }
  for (const [k, v] of sm) {
    const w = em.get(k) || 0;
    if (v > w) errors.push(`math added/changed in SR (${v - w}x): ${k.slice(0, 120)}`);
  }
  if (!errors.length && ek.join('\n') !== sk.join('\n')) warnings.push('math order differs from EN (ok if due to word order)');

  for (const m of S.math) {
    try { katex.renderToString(m.tex, { displayMode: m.display, throwOnError: true, strict: 'ignore' }); }
    catch (e) { warnings.push(`KaTeX error (same formula as EN): ${String(e.message).slice(0, 120)}`); }
  }

  const es = structure(en), ss = structure(sr);
  for (const k of Object.keys(es.s)) {
    if (es.s[k] !== ss.s[k]) errors.push(`structure: ${k} EN=${es.s[k]} SR=${ss.s[k]}`);
  }
  es.fences.forEach((f, idx) => {
    if (ss.fences[idx] !== f) warnings.push(`code block #${idx + 1} differs from EN (code should normally stay unchanged)`);
  });

  // Citations carry no number in the source ([lesson](x.html), [§](x.html), [RP](x.html#rp-key)): the same line of
  // the two languages must point to the same lessons and Reference Points, or the rendered numbers would differ.
  const targets = (line) => [...line.matchAll(/\]\(([a-z0-9_]+\.html(?:#[a-z0-9-]+)?)\)/g)].map((m) => m[1]).sort().join(' ');
  const el = en.split('\n'), sl = sr.split('\n');
  let differ = 0;
  for (let i = 0; i < Math.min(el.length, sl.length); i++) {
    if (targets(el[i]) !== targets(sl[i]) && differ++ < 3) errors.push(`line ${i + 1}: EN and SR link to different lessons or Reference Points`);
  }
  if (differ > 3) errors.push(`… and ${differ - 3} more line(s) with different link targets`);

  const ea = svgSkeleton(en), sa = svgSkeleton(sr);
  if (ea.length !== sa.length) errors.push(`svg count EN=${ea.length} SR=${sa.length}`);
  else ea.forEach((x, idx) => { if (x !== sa[idx]) warnings.push(`svg #${idx + 1}: tags/attributes differ from EN (geometry should stay the same)`); });

  const runs = latinRuns(S.text);
  if (runs.length) warnings.push(`${runs.length} run(s) of 4+ Latin words (check for untranslated text): ` + runs.slice(0, 6).map((r) => `"${r}"`).join(' | '));

  const cyr = (S.text.match(/[Ѐ-ӿ]/g) || []).length;
  const lat = (S.text.replace(/<svg\b[\s\S]*?<\/svg>/g, '').match(/[A-Za-z]/g) || []).length;
  if (cyr < lat) warnings.push(`more Latin (${lat}) than Cyrillic (${cyr}) letters outside math`);
  return { name, errors, warnings };
}

if (import.meta.url === new URL('file://' + process.argv[1]).href) {
const args = process.argv.slice(2);
const names = args.includes('--all')
  ? fs.readdirSync(EN).filter((f) => f.endsWith('.md')).map((f) => f.replace(/\.md$/, ''))
  : args;
let bad = 0;
for (const name of names) {
  const r = check(name);
  const status = r.errors.length ? 'FAIL' : 'OK  ';
  if (r.errors.length) bad++;
  console.log(`${status} ${name}`);
  for (const e of r.errors) console.log('   ERROR  ' + e);
  for (const w of r.warnings) console.log('   warn   ' + w);
}
process.exit(bad ? 1 : 0);
}
