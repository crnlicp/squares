import { vertices, type Point, type Tile } from "./geometry";

const NS = "http://www.w3.org/2000/svg";

type Attrs = Record<string, string | number>;

export function el(name: string, attrs: Attrs = {}, text?: string): SVGElement {
  const node = document.createElementNS(NS, name);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, String(v));
  if (text !== undefined) node.textContent = text;
  return node;
}

/** Drawings use mathematical coordinates with y upwards, so y is negated here. */
export const points = (ps: Point[]): string => ps.map((p) => `${p.x},${-p.y}`).join(" ");

export const polygon = (t: Tile, cls: string): SVGElement =>
  el("polygon", { points: points(vertices(t)), class: cls });

/** Axis-parallel square of the given side. */
export const box = (cx: number, cy: number, side: number, cls: string): SVGElement =>
  el("rect", { x: cx - side / 2, y: -cy - side / 2, width: side, height: side, class: cls });

export const circle = (cx: number, cy: number, r: number, cls: string): SVGElement =>
  el("circle", { cx, cy: -cy, r, class: cls });

export const line = (a: Point, b: Point, cls: string): SVGElement =>
  el("line", { x1: a.x, y1: -a.y, x2: b.x, y2: -b.y, class: cls });

export const label = (x: number, y: number, text: string, cls = "label"): SVGElement =>
  el("text", { x, y: -y, class: cls }, text);
