// The real-only rational reflected crossing with k supported in (0, log 2).
// Each sign uses the same compact smooth test and a different residue weight.
import assert from 'node:assert/strict';

const radius = Math.log(2);
const mask = (d, low, high) => Math.max(0, Math.min(d, high) - low);

function bump(d) {
  const u = (d - radius / 2) / (radius / 4);
  return Math.abs(u) < 1 ? Math.exp(1 - 1 / (1 - u * u)) : 0;
}

function integrate(f, low, high, tolerance = 2e-14) {
  if (low >= high) return 0;

  function simpson(a, b, fa, fm, fb) {
    return ((b - a) / 6) * (fa + 4 * fm + fb);
  }

  function refine(a, b, fa, fm, fb, whole, tol, remaining) {
    const m = (a + b) / 2;
    const fl = f((a + m) / 2);
    const fr = f((m + b) / 2);
    const left = simpson(a, m, fa, fl, fm);
    const right = simpson(m, b, fm, fr, fb);
    const error = left + right - whole;
    if (Math.abs(error) <= 15 * tol) return left + right + error / 15;
    assert(remaining > 0, 'quadrature depth exhausted');
    return refine(a, m, fa, fl, fm, left, tol / 2, remaining - 1)
      + refine(m, b, fm, fr, fb, right, tol / 2, remaining - 1);
  }

  const fa = f(low);
  const fm = f((low + high) / 2);
  const fb = f(high);
  return refine(low, high, fa, fm, fb, simpson(low, high, fa, fm, fb), tolerance, 20);
}

function hilbertCell(level, index) {
  let x = 0;
  let y = 0;
  for (let side = 1; side < 2 ** level; side *= 2) {
    const horizontal = (index >> 1) & 1;
    const vertical = (index ^ horizontal) & 1;
    if (vertical === 0) {
      if (horizontal === 1) {
        x = side - 1 - x;
        y = side - 1 - y;
      }
      [x, y] = [y, x];
    }
    x += side * horizontal;
    y += side * vertical;
    index >>= 2;
  }
  return [x, y];
}

function cellMeans(level, weightSign) {
  const side = 2 ** level;
  const width = radius / side;
  const density = (d) => bump(d) * Math.exp(weightSign * d / 4);
  const rightMeans = Array.from({ length: side }, (_, row) =>
    integrate(density, row * width, (row + 1) * width) / width);
  const cells = new Set();
  let previous;
  return Array.from({ length: side * side }, (_, index) => {
    const [x, y] = hilbertCell(level, index);
    if (previous) {
      assert.equal(Math.abs(previous[0] - x) + Math.abs(previous[1] - y), 1);
    }
    assert(!cells.has(y * side + x) && x >= 0 && x < side && y >= 0 && y < side);
    cells.add(y * side + x);
    previous = [x, y];
    if (level > 0) {
      assert.deepEqual([x >> 1, y >> 1], hilbertCell(level - 1, index >> 2));
    }

    const d0 = y * width;
    const d1 = d0 + width;
    const x0 = x * width;
    const x1 = x0 + width;
    const intersecting = integrate(
      (d) => density(d) * mask(d, x0, x1),
      Math.max(d0, x0),
      Math.min(d1, x1),
    );
    const full = width * integrate(density, Math.max(d0, x1), d1);
    return [(intersecting + full) / (width * width), rightMeans[y]];
  });
}

const detailRows = [[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]];

function detailPairing(levelCells) {
  const parentArea = 4 * radius * radius / levelCells.length;
  const totals = [0, 0, 0];
  for (let parent = 0; parent < levelCells.length; parent += 4) {
    detailRows.forEach((signs, channel) => {
      let left = 0;
      let right = 0;
      for (let child = 0; child < 4; child += 1) {
        const [a, b] = levelCells[parent + child];
        left += signs[child] * a / 4;
        right += signs[child] * b / 4;
      }
      totals[channel] += parentArea * left * right;
    });
  }
  return totals;
}

function crossing(weightSign, traceSign) {
  const kWeighted = (d) => bump(d) ** 2 * Math.exp(weightSign * d / 2);
  const leftEnergy = integrate((d) => d * kWeighted(d), 0, radius);
  const rightEnergy = radius * integrate(kWeighted, 0, radius);
  const exact = traceSign * leftEnergy;
  const levels = [];
  let previousPairing;
  for (let level = 0; level <= 8; level += 1) {
    const cells = cellMeans(level, weightSign);
    const area = radius * radius / cells.length;
    let pairing = 0;
    let leftCoarse = 0;
    let rightCoarse = 0;
    for (const [a, b] of cells) {
      pairing += traceSign * area * a * b;
      leftCoarse += area * a * a;
      rightCoarse += area * b * b;
    }
    const channels = level === 0 ? [] : detailPairing(cells).map((value) => traceSign * value);
    if (level > 0) {
      assert(Math.abs(pairing - previousPairing - channels.reduce((a, b) => a + b, 0)) < 3e-11);
    }
    const tail = Math.sqrt(
      Math.max(0, leftEnergy - leftCoarse) * Math.max(0, rightEnergy - rightCoarse),
    );
    assert(Math.abs(exact - pairing) <= tail + 3e-11);
    levels.push({ level, pairing, channels, tail });
    previousPairing = pairing;
  }
  assert(Math.abs(exact - levels.at(-1).pairing) < 1e-5);
  return { exact, levels };
}

// Evenize the original probe, then use the same two log-norm offsets on both arms.
// Only n=3 can contribute a nonzero discrete mass at this displacement.
function binaryOffsetCrossing() {
  const even = (d) => (bump(d) ** 2 + bump(-d) ** 2) / 2;
  const filtered = (d) => (2 * even(d) + even(d - radius) + even(d + radius)) / 4;
  const supportEnd = 7 * radius / 4;
  assert.equal(filtered(0), 0);
  assert.equal(Math.floor(Math.exp(supportEnd)), 3);
  let arithmetic = 0;
  for (let n = 1; n <= 3; n++) {
    const d = Math.log(n);
    arithmetic += d * filtered(d) / Math.sqrt(n);
  }
  const singleIdeal = Math.log(3) * even(Math.log(3 / 2)) / (4 * Math.sqrt(3));
  assert(Math.abs(arithmetic - singleIdeal) < 1e-14);
  // Break at all support edges so narrow components are resolved by quadrature.
  const edges = [0, 1, 3, 5, 7].map((k) => k * radius / 4);
  let continuum = 0;
  let forwardPole = 0;
  let reversePole = 0;
  for (let j = 1; j < edges.length; j++) {
    const lo = edges[j - 1], hi = edges[j];
    continuum += integrate((d) => d * Math.exp(d / 2) * filtered(d), lo, hi);
    forwardPole += integrate((d) => d * Math.exp(-d / 2) * filtered(d), lo, hi);
    reversePole -= integrate((d) => d * Math.exp(-d / 2) * filtered(-d), lo, hi);
  }
  assert(Math.abs(forwardPole + reversePole) < 1e-13);
  return { arithmetic, continuum, renormalized: arithmetic - continuum, forwardPole, reversePole };
}

console.log(JSON.stringify({
  rationalArithmetic: crossing(1, -1),
  forwardPole: crossing(-1, 1),
  binaryOffset: binaryOffsetCrossing(),
}, null, 2));
