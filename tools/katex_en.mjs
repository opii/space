import fs from 'node:fs';
import { createRequire } from 'node:module';
import { splitMath } from './check_sr.mjs';
const require = createRequire(import.meta.url);
const katex = require('katex');
const md = fs.readFileSync(process.argv[2], 'utf8');
const { math, text } = splitMath(md);
let bad = 0;
for (const m of math) {
  try { katex.renderToString(m.tex, { displayMode: m.display, throwOnError: true, strict: 'ignore' }); }
  catch (e) { bad++; console.log('ERR', m.tex.slice(0, 80), '::', String(e.message).slice(0, 100)); }
}
console.log('math segments', math.length, 'errors', bad);
// leftover $ in text (an escaped \$ is a literal dollar sign, e.g. currency, and is fine)
const lines = text.split('\n');
lines.forEach((l, i) => { if (l.replace(/\\\$/g, '').includes('$')) console.log('stray $ line', i + 1, l.slice(0, 100)); });
