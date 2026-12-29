import {
  checkPacking, K, separation, sharedQuadrant, spreadPacking, type Tile,
} from "./geometry";
import { box, circle, line, label, polygon } from "./svg";

const VIEW = 3.7; // width of the drawing in board units
const TURN = Math.PI / 180;
const fmt = (x: number): string => x.toFixed(4);

/** Tile angles only matter modulo a quarter turn. */
const degrees = (theta: number): number => {
  const d = (((theta / TURN) % 90) + 90) % 90;
  return d > 89.95 ? 0 : d;
};

const byId = <T extends Element>(id: string): T => {
  const node = document.getElementById(id);
  if (!node) throw new Error(`missing #${id}`);
  return node as unknown as T;
};

export function setupPlayground(): void {
  const svg = byId<SVGSVGElement>("board");
  const side = byId<HTMLInputElement>("side");
  const angle = byId<HTMLInputElement>("angle");
  const status = byId<HTMLElement>("status");

  let L = 3;
  let tiles: Tile[] = spreadPacking(L);
  let selected = 0;
  let drag: { dx: number; dy: number } | null = null;

  svg.setAttribute("viewBox", `${-VIEW / 2} ${-VIEW / 2} ${VIEW} ${VIEW}`);

  function describe(): void {
    const r = checkPacking(tiles, L);
    const name = (i: number): string => `${i + 1}`;
    const problems = [
      ...r.outside.map((i) => `Tile ${name(i)} leaves the board.`),
      ...r.overlaps.map(([i, j]) => `Tiles ${name(i)} and ${name(j)} overlap.`),
    ];
    const verdict = r.valid ? "Valid packing" : "Not a packing";
    byId("verdict").textContent = verdict;
    byId("problems").textContent = r.valid ? "All five tiles fit without overlap." : problems.join(" ");
    status.dataset.state = r.valid ? "ok" : "bad";

    const gap = L - K;
    byId("bound").textContent =
      Math.abs(gap) < 1e-9
        ? "L = 2 + 1/√2. Exactly one packing exists, up to relabelling."
        : gap > 0
          ? `L is ${fmt(gap)} above the minimum 2 + 1/√2, so there is room to move.`
          : `L is ${fmt(-gap)} below the minimum 2 + 1/√2. No arrangement can work.`;

    const pair = sharedQuadrant(tiles);
    byId("pair").textContent = pair
      ? `Tiles ${name(pair[0])} and ${name(pair[1])} have centres in the same quadrant. ` +
        `Their gap is ${fmt(separation(tiles[pair[0]], tiles[pair[1]]))}` +
        `${separation(tiles[pair[0]], tiles[pair[1]]) < -1e-9 ? " (overlapping)" : ""}.`
      : "";
  }

  function draw(): void {
    const r = checkPacking(tiles, L);
    const bad = new Set([...r.outside, ...r.overlaps.flat()]);
    const pair: number[] = sharedQuadrant(tiles) ?? [];
    const h = L / 2;
    svg.replaceChildren(
      box(0, 0, L, "container"),
      line({ x: -h, y: 0 }, { x: h, y: 0 }, "axis"),
      line({ x: 0, y: -h }, { x: 0, y: h }, "axis"),
    );
    tiles.forEach((t, i) => {
      const cls = ["tile", bad.has(i) ? "bad" : "", i === selected ? "selected" : ""].join(" ");
      const node = polygon(t, cls);
      node.dataset.index = String(i);
      svg.append(node);
    });
    tiles.forEach((t, i) => {
      if (pair.includes(i)) svg.append(circle(t.cx, t.cy, 0.13, "pair-ring"));
      svg.append(label(t.cx, t.cy - 0.055, String(i + 1), "tile-number"));
    });
    side.value = String(L);
    byId("side-value").textContent = fmt(L);
    angle.value = degrees(tiles[selected].theta).toFixed(1);
    byId("angle-value").textContent = `${degrees(tiles[selected].theta).toFixed(1)}°`;
    byId("angle-label").textContent = `Angle of tile ${selected + 1}`;
    describe();
  }

  /** Pointer position in board coordinates. */
  function locate(e: PointerEvent): { x: number; y: number } {
    const m = svg.getScreenCTM();
    if (!m) return { x: 0, y: 0 };
    const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(m.inverse());
    return { x: p.x, y: -p.y };
  }

  const clamp = (x: number): number => Math.min(VIEW / 2, Math.max(-VIEW / 2, x));

  svg.addEventListener("pointerdown", (e) => {
    const index = (e.target as SVGElement).dataset?.index;
    if (index === undefined) return;
    selected = Number(index);
    const p = locate(e);
    drag = { dx: tiles[selected].cx - p.x, dy: tiles[selected].cy - p.y };
    svg.setPointerCapture(e.pointerId);
    draw();
  });
  svg.addEventListener("pointermove", (e) => {
    if (!drag) return;
    const p = locate(e);
    tiles[selected].cx = clamp(p.x + drag.dx);
    tiles[selected].cy = clamp(p.y + drag.dy);
    draw();
  });
  const release = (): void => {
    drag = null;
  };
  svg.addEventListener("pointerup", release);
  svg.addEventListener("pointercancel", release);

  svg.addEventListener("keydown", (e) => {
    const t = tiles[selected];
    const step = e.shiftKey ? 0.001 : 0.02;
    if (/^[1-5]$/.test(e.key)) selected = Number(e.key) - 1;
    else if (e.key === "ArrowLeft") t.cx = clamp(t.cx - step);
    else if (e.key === "ArrowRight") t.cx = clamp(t.cx + step);
    else if (e.key === "ArrowUp") t.cy = clamp(t.cy + step);
    else if (e.key === "ArrowDown") t.cy = clamp(t.cy - step);
    else if (e.key === "[") t.theta += TURN;
    else if (e.key === "]") t.theta -= TURN;
    else return;
    e.preventDefault();
    draw();
  });

  side.addEventListener("input", () => {
    L = Number(side.value);
    draw();
  });
  angle.addEventListener("input", () => {
    tiles[selected].theta = Number(angle.value) * TURN;
    draw();
  });

  byId("preset-optimal").addEventListener("click", () => {
    L = K;
    tiles = spreadPacking(K);
    draw();
  });
  byId("preset-loose").addEventListener("click", () => {
    L = 3;
    tiles = spreadPacking(3);
    draw();
  });
  byId("preset-small").addEventListener("click", () => {
    L = 2.6;
    tiles = spreadPacking(2.6);
    draw();
  });

  draw();
}
