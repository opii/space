// Headless-Chrome check of every page in both languages.
// First start a local server in the repo root:   python3 -m http.server 47321 --bind 127.0.0.1
// Usage: node tools/render_check.mjs [stem ...]      (default: every page registered in assets/site.js)
// Checks: console errors, KaTeX errors, raw $…$ left in the text, text spilled out of SVG figures,
//         SVG labels outside the viewBox, horizontal overflow on a 390-px phone screen; and the numbers that the
//         renderer computes: no link text left as a bare "§", "lesson", "RP", „лекција…“, „ослон…“ without its
//         number, no {key} of a Reference Point left visible, every ⚓ block with its anchor.
import { chromium } from 'playwright-core';
import fs from 'node:fs';
import path from 'node:path';

const ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), '..');
const BASE = process.env.SITE_URL || 'http://127.0.0.1:47321';
const registry = fs.readFileSync(path.join(ROOT, 'assets', 'site.js'), 'utf8');
const all = [...registry.matchAll(/file: '([^']+)\.html'/g)].map((m) => m[1]);
const wanted = process.argv.slice(2);
const pages = wanted.length ? all.filter((p) => wanted.includes(p)) : all;

const browser = await chromium.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', args: ['--no-sandbox'] });
const desk = await browser.newPage({ viewport: { width: 1440, height: 900 } });
const phone = await browser.newPage({ viewport: { width: 390, height: 844 } });
const problems = [];
for (const pg of [desk, phone]) {
  pg.on('console', (m) => { if (m.type() === 'error') problems.push(`${pg.url()} console: ${m.text()}`); });
  pg.on('pageerror', (e) => problems.push(`${pg.url()} pageerror: ${e.message}`));
}
for (const p of pages) {
  for (const lang of ['en', 'sr']) {
    const url = `${BASE}/${p}.html?lang=${lang}`;
    await desk.goto(url, { waitUntil: 'networkidle' });
    await desk.evaluate(() => document.fonts.ready);
    const r = await desk.evaluate(() => {
      const figures = [...document.querySelectorAll('article svg')].filter((s) => s.viewBox?.baseVal?.width >= 200);
      const outside = figures.flatMap((s) => {
        const vb = s.viewBox.baseVal;
        // getBBox() is in the label's own coordinates; map its corners into the viewBox so that
        // rotated or translated labels are judged where they are actually drawn.
        const toViewBox = s.getScreenCTM().inverse();
        return [...s.querySelectorAll('text')].filter((t) => {
          const bb = t.getBBox();
          const m = toViewBox.multiply(t.getScreenCTM());
          const pts = [[bb.x, bb.y], [bb.x + bb.width, bb.y], [bb.x, bb.y + bb.height], [bb.x + bb.width, bb.y + bb.height]]
            .map(([x, y]) => [m.a * x + m.c * y + m.e, m.b * x + m.d * y + m.f]);
          const xs = pts.map((p) => p[0]), ys = pts.map((p) => p[1]);
          const eps = 0.5;
          return Math.min(...xs) < -eps || Math.min(...ys) < -eps
            || Math.max(...xs) > vb.width + eps || Math.max(...ys) > vb.height + eps;
        }).map((t) => t.textContent);
      });
      // citations: the source has no numbers, the renderer writes them (numberCitation in assets/site.js)
      const BARE = /^(?:§|[Ll]essons?|RPs?|Reference Points?|[Лл]екциј[а-ш]*|[Оо]слон[а-ш]*)(?: · .*)?$/;
      const bareCitations = [...document.querySelectorAll('.prose a')].map((a) => a.textContent.trim()).filter((s) => BARE.test(s));
      const walker = document.createTreeWalker(document.querySelector('.prose'), NodeFilter.SHOW_TEXT, {
        acceptNode: (n) => (n.parentElement.closest('.katex, code, pre, svg') ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT),
      });
      const keysLeft = [];
      for (let n = walker.nextNode(); n; n = walker.nextNode()) {
        const m = /\{[a-z0-9]+(?:-[a-z0-9]+)*\}/.exec(n.nodeValue);
        if (m) keysLeft.push(m[0]);
      }
      const blocksWithoutAnchor = [...document.querySelectorAll('.prose blockquote')]
        .filter((b) => /^\s*⚓\s*(?:Reference Point|Ослонац)\s/.test(b.textContent) && !(b.id || '').startsWith('rp-')).length;
      return {
        bareCitations, keysLeft, blocksWithoutAnchor,
        katexErrors: document.querySelectorAll('.katex-error, .math-error').length,
        rawDollar: [...document.querySelectorAll('.prose p, .prose li, .prose td')].filter((e) => /\$[^\s$]+[^$]*\$/.test(e.textContent)).length,
        spilledSvgText: [...document.querySelectorAll('.figure')].filter((f) => f.querySelector('p')).length,
        labelsOutside: outside,
      };
    });
    await phone.goto(url, { waitUntil: 'networkidle' });
    const overflow = await phone.evaluate(() => document.documentElement.scrollWidth - innerWidth);
    if (r.katexErrors || r.rawDollar || r.spilledSvgText || r.labelsOutside.length || overflow > 0
        || r.bareCitations.length || r.keysLeft.length || r.blocksWithoutAnchor) {
      problems.push(`${p} [${lang}] ${JSON.stringify({ ...r, mobileOverflowPx: overflow })}`);
    }
  }
}
await browser.close();
console.log(problems.length ? 'PROBLEMS:\n' + problems.join('\n') : `all ${pages.length * 2} renders clean (no console/KaTeX errors, no raw $…$, SVG labels inside, no mobile overflow, every citation numbered)`);
process.exit(problems.length ? 1 : 0);
