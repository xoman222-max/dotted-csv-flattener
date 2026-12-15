// Fastest Nested JSON Flattener to Dotted CSV
//
// Reads the single /input/<id>.in file (a JSON array of row objects), flattens
// nested plain objects into dotted column names, and writes /output/<id>.out
// as CSV: header of all column names in JavaScript's default string order,
// one LF-terminated line per row, fields quoted only when they hold a comma,
// a double quote, LF or CR (inner quotes doubled).
//
// Two engines share the column trie and the output builder:
//  - a hand scanner over the decoded text (the usual path): it never builds
//    the object graph, slices numbers and unescaped strings straight out of
//    the input, and copies each array's own text less whitespace (the rules
//    guarantee that text is exactly JSON.stringify(array)).
//  - JSON.parse plus a trie walk, used for the input shapes where the
//    scanner loses: heavily indented arrays, and string-heavy inputs full
//    of escapes. A short sample of the input picks the engine.
//
// Column names are interned in a trie keyed by path segment, so a repeated
// path costs one dictionary lookup per segment and no string concatenation;
// the full dotted name is built only when a trie node is first created. A
// dotted key ("a.b") and the nested path a.b meet in colByName, so both
// spellings fill the same column. Null fields name their column and write an
// empty cell; empty objects name no column.
import { readFileSync, readdirSync, writeFileSync } from 'node:fs';

const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const inName = readdirSync(inputDir).find((f) => f.endsWith('.in'));
const text = readFileSync(inputDir + '/' + inName, 'utf8');

// CSV-escape a decoded string cell (or a header name).
function esc(v) {
  if (v.indexOf('"') >= 0) return '"' + v.replaceAll('"', '""') + '"';
  if (v.indexOf(',') >= 0 || v.indexOf('\n') >= 0 || v.indexOf('\r') >= 0) return '"' + v + '"';
  return v;
}
// CSV-escape an array's JSON text: it can hold no literal LF/CR.
function escArr(v) {
  if (v.indexOf(',') < 0 && v.indexOf('"') < 0) return v;
  return '"' + v.replaceAll('"', '""') + '"';
}

// Shared state filled by either engine.
const names = []; // column id -> dotted name
const colByName = new Map(); // dotted name -> column id
const root = { c: Object.create(null), col: -1, name: '' };
const rowCols = []; // flat column ids, row after row
const rowVals = []; // flat CSV-escaped cells, parallel to rowCols
const rowStarts = [0]; // rowStarts[r]..rowStarts[r+1] is row r's slice
let nRows = 0;

function colId(name) {
  let id = colByName.get(name);
  if (id === undefined) {
    id = names.length;
    names.push(name);
    colByName.set(name, id);
  }
  return id;
}
function childOf(node, k) {
  let child = node.c[k];
  if (child === undefined) {
    child = { c: Object.create(null), col: -1, name: node.name ? node.name + '.' + k : k };
    node.c[k] = child;
  }
  return child;
}

// ---------- scanner engine ----------
function scan(s) {
  let i = 0;

  // Decode a raw JSON string body known to contain backslash escapes.
  function decodeRaw(raw) {
    let out = '', j = 0, k;
    while ((k = raw.indexOf('\\', j)) >= 0) {
      if (k > j) out += raw.slice(j, k);
      const e = raw.charCodeAt(k + 1);
      if (e === 117) { // \uXXXX (a surrogate pair decodes unit by unit)
        let v = 0;
        for (let h = k + 2; h < k + 6; h++) {
          const c = raw.charCodeAt(h);
          v = v * 16 + (c <= 57 ? c - 48 : (c | 32) - 87);
        }
        out += String.fromCharCode(v);
        j = k + 6;
      } else {
        out += e === 110 ? '\n' : e === 114 ? '\r' : e === 116 ? '\t'
          : e === 98 ? '\b' : e === 102 ? '\f' : raw[k + 1];
        j = k + 2;
      }
    }
    if (j < raw.length) out += raw.slice(j);
    return out;
  }

  // Index of the closing quote of the string opening at `start`.
  function stringEnd(start) {
    const end = s.indexOf('"', start + 1);
    if (s.charCodeAt(end - 1) !== 92) return end;
    // A backslash before the quote: escaped quote only if the run is odd.
    let k = end - 1, cnt = 0;
    while (s.charCodeAt(k) === 92) { cnt++; k--; }
    if ((cnt & 1) === 0) return end;
    let j = start + 1;
    for (;;) {
      const c = s.charCodeAt(j);
      if (c === 92) { j += 2; continue; }
      if (c === 34) return j;
      j++;
    }
  }

  function readKey() {
    const start = i;
    const end = stringEnd(start);
    i = end + 1;
    const raw = s.slice(start + 1, end);
    return raw.indexOf('\\') < 0 ? raw : decodeRaw(raw);
  }

  function readStringCell() {
    const start = i;
    const end = stringEnd(start);
    i = end + 1;
    const raw = s.slice(start + 1, end);
    if (raw.indexOf('\\') < 0) {
      // Unescaped: no quote/LF/CR can occur, only a comma forces quoting.
      return raw.indexOf(',') < 0 ? raw : '"' + raw + '"';
    }
    return esc(decodeRaw(raw));
  }

  // s[i] === '['; returns the CSV-escaped JSON.stringify text of the array,
  // which is its own text with the whitespace between tokens removed.
  function readArray() {
    const start = i;
    let depth = 0, hasWs = false, hasComma = false, hasQuote = false;
    let acc = '', segStart = start;
    for (;;) {
      const c = s.charCodeAt(i);
      if (c === 34) { // string inside the array: skip it whole
        hasQuote = true;
        i = stringEnd(i) + 1;
        continue;
      }
      if (c === 91 || c === 123) { depth++; i++; continue; }
      if (c === 93 || c === 125) {
        depth--; i++;
        if (depth === 0) break;
        continue;
      }
      if (c === 44) { hasComma = true; i++; continue; }
      if (c <= 32) { // whitespace between tokens: cut the segment here
        hasWs = true;
        if (segStart < i) acc += s.slice(segStart, i);
        while (s.charCodeAt(i) <= 32) i++;
        segStart = i;
        continue;
      }
      i++;
    }
    let raw;
    if (!hasWs) raw = s.slice(start, i);
    else {
      if (segStart < i) acc += s.slice(segStart, i);
      raw = acc;
    }
    if (!hasComma && !hasQuote) return raw;
    // Comma-only arrays need quoting but no quote-doubling scan.
    if (!hasQuote) return '"' + raw + '"';
    return '"' + raw.replaceAll('"', '""') + '"';
  }

  function readObject(node) {
    i++; // '{'
    while (s.charCodeAt(i) <= 32) i++;
    if (s.charCodeAt(i) === 125) { i++; return; }
    for (;;) {
      const child = childOf(node, readKey());
      while (s.charCodeAt(i) <= 32) i++;
      i++; // ':'
      while (s.charCodeAt(i) <= 32) i++;
      const c = s.charCodeAt(i);
      if (c === 123) {
        readObject(child); // nested plain object: flatten into it
      } else {
        if (child.col < 0) child.col = colId(child.name);
        rowCols.push(child.col);
        if (c === 34) rowVals.push(readStringCell());
        else if (c === 91) rowVals.push(readArray());
        else if (c === 116) { i += 4; rowVals.push('true'); }
        else if (c === 102) { i += 5; rowVals.push('false'); }
        else if (c === 110) { i += 4; rowVals.push(''); } // null: empty cell
        else { // number: the input already writes it as JSON.stringify does
          const st = i;
          let d;
          while ((d = s.charCodeAt(i)) > 32 && d !== 44 && d !== 125 && d !== 93) i++;
          rowVals.push(s.slice(st, i));
        }
      }
      while (s.charCodeAt(i) <= 32) i++;
      const d = s.charCodeAt(i);
      i++;
      if (d === 125) return; // '}'
      while (s.charCodeAt(i) <= 32) i++;
    }
  }

  while (s.charCodeAt(i) <= 32) i++;
  i++; // '['
  while (s.charCodeAt(i) <= 32) i++;
  if (s.charCodeAt(i) === 93) { i++; return; } // empty array: no rows
  for (;;) {
    readObject(root);
    nRows++;
    rowStarts.push(rowCols.length);
    while (s.charCodeAt(i) <= 32) i++;
    const d = s.charCodeAt(i);
    i++;
    if (d === 93) return; // ']'
    while (s.charCodeAt(i) <= 32) i++;
  }
}

// ---------- JSON.parse engine ----------
function parseWalk(s) {
  const data = JSON.parse(s);
  function walk(obj, node) {
    for (const k in obj) {
      const child = childOf(node, k);
      const v = obj[k];
      if (v !== null && typeof v === 'object') {
        if (Array.isArray(v)) {
          if (child.col < 0) child.col = colId(child.name);
          rowCols.push(child.col);
          rowVals.push(escArr(JSON.stringify(v)));
        } else {
          walk(v, child);
        }
      } else {
        if (child.col < 0) child.col = colId(child.name);
        rowCols.push(child.col);
        rowVals.push(v === null ? '' : typeof v === 'string' ? esc(v)
          : typeof v === 'boolean' ? (v ? 'true' : 'false') : '' + v);
      }
    }
  }
  for (let r = 0; r < data.length; r++) {
    walk(data[r], root);
    nRows++;
    rowStarts.push(rowCols.length);
  }
}

// ---------- engine choice from a short sample ----------
// Literal LF/CR/TAB can only be whitespace between tokens (JSON strings
// cannot hold them unescaped), so their density measures indentation.
function useParseEngine(s) {
  if (s.length < 65536) return false;
  const sampleLen = 8192;
  let backslashes = 0, structuralWs = 0, brackets = 0, stringChars = 0;
  let inString = false;
  for (let i = 0; i < sampleLen; i++) {
    const c = s.charCodeAt(i);
    if (inString) {
      stringChars++;
      if (c === 92) { backslashes++; i++; stringChars++; }
      else if (c === 34) inString = false;
    } else if (c === 34) inString = true;
    else if (c === 10 || c === 13 || c === 9) structuralWs++;
    else if (c === 91) brackets++;
  }
  // Heavily indented arrays: JSON.parse skips the whitespace in native code.
  if (structuralWs > sampleLen * 0.02 && brackets > sampleLen * 0.008) return true;
  // String-heavy and full of escapes: native decoding wins, unless the
  // table is wide/sparse (many distinct keys), where the scanner's trie
  // and gap output stay ahead.
  if (backslashes > sampleLen * 0.018 && stringChars > sampleLen * 0.75) {
    return distinctKeys(s.slice(0, sampleLen)) < 120;
  }
  return false;
}
function distinctKeys(sample) {
  const seen = new Set();
  let i = 0;
  while (i < sample.length) {
    const q = sample.indexOf('"', i);
    if (q < 0) break;
    let j = q + 1;
    while (j < sample.length) {
      const c = sample.charCodeAt(j);
      if (c === 92) { j += 2; continue; }
      if (c === 34) break;
      j++;
    }
    let k = j + 1;
    while (k < sample.length && sample.charCodeAt(k) <= 32) k++;
    if (sample.charCodeAt(k) === 58) seen.add(sample.slice(q + 1, j)); // followed by ':'
    i = j + 1;
  }
  return seen.size;
}

// ---------- output ----------
function buildOutput() {
  const sorted = names.slice().sort(); // default order: UTF-16 code units
  const nCols = sorted.length;
  const pos = new Int32Array(nCols); // column id -> header position
  for (let i = 0; i < nCols; i++) pos[colByName.get(sorted[i])] = i;
  const parts = [];
  const head = new Array(nCols);
  for (let i = 0; i < nCols; i++) head[i] = esc(sorted[i]);
  parts.push(head.join(','), '\n');
  const avgEntries = nRows ? rowCols.length / nRows : 0;
  if (nCols > 0 && avgEntries * 8 < nCols) {
    // Sparse table: sort each row's few cells by header position and fill
    // the gaps with prebuilt comma runs instead of joining mostly-empty rows.
    const commas = [''];
    for (let i = 1; i <= nCols; i++) commas.push(commas[i - 1] + ',');
    let big = 1;
    while (big <= rowCols.length) big *= 2;
    let maxEntries = 0;
    for (let r = 0; r < nRows; r++) {
      const e = rowStarts[r + 1] - rowStarts[r];
      if (e > maxEntries) maxEntries = e;
    }
    const buf = new Float64Array(maxEntries);
    for (let r = 0; r < nRows; r++) {
      const a = rowStarts[r], b = rowStarts[r + 1], e = b - a;
      if (e === 0) { parts.push(commas[nCols - 1], '\n'); continue; }
      for (let j = 0; j < e; j++) buf[j] = pos[rowCols[a + j]] * big + (a + j);
      const view = buf.subarray(0, e);
      view.sort(); // numeric order = header position, then entry index
      let line = '', prev = -1;
      for (let j = 0; j < e; j++) {
        const v = view[j];
        const p = Math.floor(v / big);
        line += commas[prev < 0 ? p : p - prev] + rowVals[v - p * big];
        prev = p;
      }
      line += commas[nCols - 1 - prev];
      parts.push(line, '\n');
    }
  } else {
    const cells = new Array(nCols).fill('');
    for (let r = 0; r < nRows; r++) {
      const a = rowStarts[r], b = rowStarts[r + 1];
      for (let j = a; j < b; j++) cells[pos[rowCols[j]]] = rowVals[j];
      parts.push(cells.join(','), '\n');
      for (let j = a; j < b; j++) cells[pos[rowCols[j]]] = '';
    }
  }
  return parts.join('');
}

if (useParseEngine(text)) parseWalk(text);
else scan(text);
writeFileSync(outputDir + '/' + inName.slice(0, -3) + '.out', buildOutput());
