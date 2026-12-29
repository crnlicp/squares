import { K, span, strictlyInside, type Tile } from "./geometry";
import { box, circle, el, label, line, polygon } from "./svg";

const RAD = Math.PI / 180;
const fmt = (x: number): string => x.toFixed(4);

const get = <T extends Element>(id: string): T =>
  document.getElementById(id) as unknown as T;

function view(id: string, half: number): SVGSVGElement {
  const svg = get<SVGSVGElement>(id);
  svg.setAttribute("viewBox", `${-half} ${-half} ${2 * half} ${2 * half}`);
  return svg;
}

/** Re-renders whenever one of the sliders moves, and once at the start. */
function bind(ids: string[], render: (...values: number[]) => void): void {
  const inputs = ids.map((id) => get<HTMLInputElement>(id));
  const run = (): void => render(...inputs.map((i) => Number(i.value)));
  inputs.forEach((i) => i.addEventListener("input", run));
  run();
}

export function setupSteps(): void {
  // 1. The inscribed square of side 1/u.
  bind(["s1-tilt"], (deg) => {
    const u = span(deg * RAD);
    view("s1", 0.85).replaceChildren(
      box(0, 0, u, "hull"),
      polygon({ cx: 0, cy: 0, theta: deg * RAD }, "tile"),
      box(0, 0, 1 / u, "inner"),
      circle(0, 0, 0.015, "dot"),
      label(0, u / 2 + 0.05, "u"),
      label(0, 1 / u / 2 - 0.13, "1/u"),
    );
    get("s1-tilt-value").textContent = `${deg}°`;
    get("s1-out").textContent = `u = ${fmt(u)},  1/u = ${fmt(1 / u)},  u + 1/u = ${fmt(u + 1 / u)}`;
  });

  // 2. The central disk. The board is as small as the distance bound permits.
  bind(["s2-tilt", "s2-r"], (deg, r) => {
    const u = span(deg * RAD);
    const L = u + 1 / u + Math.SQRT2 * r;
    const c = (L - u) / 2;
    const q = r / Math.SQRT2;
    view("s2", 2.1).replaceChildren(
      box(0, 0, L, "container"),
      circle(0, 0, r, "disk"),
      polygon({ cx: c, cy: c, theta: deg * RAD }, "tile"),
      box(c, c, 1 / u, "inner"),
      line({ x: 0, y: 0 }, { x: q, y: q }, "radius"),
      circle(q, q, 0.04, "contact"),
    );
    get("s2-tilt-value").textContent = `${deg}°`;
    get("s2-r-value").textContent = r.toFixed(2);
    get("s2-out").textContent =
      `u + 1/u + √2 r = ${fmt(L)},  2 + √2 r = ${fmt(2 + Math.SQRT2 * r)}`;
  });

  // 3. The pair at L = K: a corner tile and a tile centred at the origin.
  bind(["s3-tilt"], (deg) => {
    const a = (K - 1) / 2;
    const T: Tile = { cx: 0, cy: 0, theta: deg * RAD };
    const q = Math.SQRT1_2 / 2;
    const inside = strictlyInside({ x: q, y: q }, T);
    view("s3", 1.45).replaceChildren(
      box(0, 0, K, "container"),
      polygon(T, "tile central"),
      circle(0, 0, 0.5, "disk"),
      polygon({ cx: a, cy: a, theta: 0 }, "tile"),
      line({ x: 0, y: 0 }, { x: q, y: q }, "radius"),
      circle(q, q, 0.035, inside ? "contact inside" : "contact"),
    );
    get("s3-tilt-value").textContent = `${deg}°`;
    get("s3-out").textContent = inside
      ? "The vertex is inside T, so the interiors overlap."
      : "The vertex is on the boundary of T: the tiles touch.";
  });

  // 4. The unique packing.
  const a = (K - 1) / 2;
  const q = Math.SQRT1_2 / 2;
  const signs = [[1, 1], [1, -1], [-1, 1], [-1, -1]];
  const four = view("s4", 1.45);
  four.replaceChildren(
    box(0, 0, K, "container"),
    ...signs.map(([x, y]) => polygon({ cx: x * a, cy: y * a, theta: 0 }, "tile")),
    polygon({ cx: 0, cy: 0, theta: Math.PI / 4 }, "tile central"),
    circle(0, 0, 0.5, "disk"),
    ...signs.map(([x, y]) => circle(x * q, y * q, 0.035, "contact")),
  );
  four.prepend(el("title", {}, "Four corner tiles around a central diamond"));
}
