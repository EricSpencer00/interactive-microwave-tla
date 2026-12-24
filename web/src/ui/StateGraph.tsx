import { KeyboardEvent, useEffect, useMemo, useRef, useState } from 'react';
import { MAX_TIME, Model, Vars, eqVars, keyOf } from '../model/state';
import { Step, reachable } from '../checker/explore';
import { Next, Safe } from '../checker/spec';
import { LABELS } from './labels';

// Columns are time. Rows are the other three variables, ordered so that heat
// rises: idle at the bottom, heating above it, unsafe on top.
type Row = Omit<Vars, 'time'>;
const ROWS: Row[] = [
  { radiation: 'ON', door: 'OPEN', power: 'OFF' },
  { radiation: 'ON', door: 'OPEN', power: 'ON' },
  { radiation: 'ON', door: 'CLOSED', power: 'OFF' },
  { radiation: 'ON', door: 'CLOSED', power: 'ON' },
  { radiation: 'OFF', door: 'CLOSED', power: 'ON' },
  { radiation: 'OFF', door: 'CLOSED', power: 'OFF' },
  { radiation: 'OFF', door: 'OPEN', power: 'ON' },
  { radiation: 'OFF', door: 'OPEN', power: 'OFF' },
];
const BANDS = [
  { label: 'UNSAFE', cls: 'is-unsafe', from: 0, rows: 2 },
  { label: 'HEATING', cls: 'is-hot', from: 2, rows: 2 },
  { label: 'IDLE', cls: '', from: 4, rows: 4 },
];

const LEFT = 190;
const DOOR_X = 86;
const POWER_X = 148;
const TOP = 24;
const COL = 62;
const ROW = 47;
const R = 8;
const WIDTH = LEFT + (MAX_TIME + 1) * COL + 6;
const HEIGHT = TOP + ROWS.length * ROW + 26;

const rowOf = (v: Vars) =>
  ROWS.findIndex(r => r.radiation === v.radiation && r.door === v.door && r.power === v.power);
const x = (v: Vars) => LEFT + v.time * COL + COL / 2;
const y = (v: Vars) => TOP + rowOf(v) * ROW + ROW / 2 - 4;

/** An arrow from rim to rim, bowed so that it clears the dots in between. */
function arrow(a: Vars, b: Vars): string {
  const [x1, y1, x2, y2] = [x(a), y(a), x(b), y(b)];
  const [dx, dy] = [x2 - x1, y2 - y1];
  const len = Math.hypot(dx, dy);
  const bow = len > COL * 1.1 ? 20 : 7;
  const [cx, cy] = [(x1 + x2) / 2 + (dy / len) * bow, (y1 + y2) / 2 - (dx / len) * bow];
  const rim = (px: number, py: number, gap: number) => {
    const d = Math.hypot(cx - px, cy - py);
    return `${px + ((cx - px) / d) * gap} ${py + ((cy - py) / d) * gap}`;
  };
  return `M ${rim(x1, y1, R + 1)} Q ${cx} ${cy} ${rim(x2, y2, R + 4)}`;
}

const describe = (v: Vars) =>
  `door ${v.door}, time ${v.time}, radiation ${v.radiation}, power ${v.power}`;

export function StateGraph({
  model,
  steps,
  cursor,
  onPick,
}: {
  model: Model;
  steps: readonly Step[];
  cursor: number;
  onPick: (v: Vars) => void;
}) {
  const v = steps[cursor].state;
  const svg = useRef<SVGSVGElement>(null);
  const [focus, setFocus] = useState<string>();

  const { nodes, edges } = useMemo(() => {
    const nodes = [...reachable(model).values()].map(n => n.state);
    const edges = nodes
      .flatMap(a => Next(a, model).map(n => [a, n.v2] as const))
      .filter(([a, b]) => !eqVars(a, b))
      .map(([a, b]) => arrow(a, b))
      .join(' ');
    return { nodes, edges };
  }, [model]);

  // Actions that lead to the same state share one arrow and one label.
  const exits = new Map<string, { to: Vars; names: string[] }>();
  for (const { name, v2 } of Next(v, model)) {
    const exit = exits.get(keyOf(v2)) ?? { to: v2, names: [] };
    exit.names.push(LABELS[name]);
    exits.set(keyOf(v2), exit);
  }

  const trail = steps
    .slice(1)
    .map((s, i) => [steps[i].state, s.state] as const)
    .filter(([a, b]) => !eqVars(a, b));
  const visited = new Set(steps.slice(0, cursor + 1).map(s => keyOf(s.state)));

  // One tab stop; arrow keys move between dots.
  const tabStop = nodes.some(n => keyOf(n) === focus) ? focus : keyOf(v);
  useEffect(() => setFocus(undefined), [v]);
  const onKeyDown = (e: KeyboardEvent, from: Vars) => {
    if (e.key === 'Enter' || e.key === ' ') {
      e.preventDefault();
      onPick(from);
      return;
    }
    const dir = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (!dir) return;
    e.preventDefault();
    let [time, row] = [from.time + dir[0], rowOf(from) + dir[1]];
    while (time >= 0 && time <= MAX_TIME && ROWS[row]) {
      const k = keyOf({ ...ROWS[row], time });
      const el = svg.current?.querySelector<SVGGElement>(`[data-key="${k}"]`);
      if (el) {
        setFocus(k);
        el.focus();
        return;
      }
      time += dir[0];
      row += dir[1];
    }
  };

  return (
    <section className="mw-card">
      <header className="mw-card-head">
        <h2>State space</h2>
        <span className="mw-note">{nodes.length} reachable states</span>
      </header>
      <div className="mw-graph-scroll">
        <svg ref={svg} viewBox={`0 0 ${WIDTH} ${HEIGHT}`} className="mw-graph" role="group" aria-label="State space">
          <defs>
            <marker id="mw-tip" viewBox="0 0 8 8" refX="6" refY="4" markerWidth="7" markerHeight="7" markerUnits="userSpaceOnUse" orient="auto">
              <path d="M0 0 L8 4 L0 8 z" fill="context-stroke" />
            </marker>
          </defs>

          <text y={TOP - 8} className="mw-row-label">
            <tspan x={DOOR_X}>door</tspan>
            <tspan x={POWER_X}>power</tspan>
          </text>
          {BANDS.map(b => (
            <g key={b.label} className={`mw-band ${b.cls}`}>
              <rect x="0" y={TOP + b.from * ROW} width={WIDTH} height={b.rows * ROW - 4} rx="6" />
              <text x="10" y={TOP + b.from * ROW + 17} className="mw-band-label">{b.label}</text>
            </g>
          ))}
          {ROWS.map((r, i) => (
            <text key={i} y={TOP + i * ROW + ROW / 2} className="mw-row-label">
              <tspan x={DOOR_X}>{r.door}</tspan>
              <tspan x={POWER_X}>{r.power}</tspan>
            </text>
          ))}
          {Array.from({ length: MAX_TIME + 1 }, (_, t) => (
            <text key={t} x={LEFT + t * COL + COL / 2} y={HEIGHT - 6} textAnchor="middle" className="mw-row-label">
              {t}
            </text>
          ))}
          <text x={LEFT - 6} y={HEIGHT - 6} textAnchor="end" className="mw-row-label">time</text>

          <path d={edges} className="mw-edges" />
          {trail.map(([a, b], i) => (
            <path key={i} d={arrow(a, b)} className="mw-trail" />
          ))}
          {[...exits.values()]
            .filter(e => !eqVars(e.to, v))
            .map(e => (
              <path key={keyOf(e.to)} d={arrow(v, e.to)} className="mw-exit" markerEnd="url(#mw-tip)" />
            ))}

          {nodes.map(n => {
            const k = keyOf(n);
            const isCurrent = eqVars(n, v);
            const exit = exits.get(k);
            const cls = [
              'mw-node',
              n.radiation === 'ON' ? 'is-hot' : '',
              Safe(n) ? '' : 'is-unsafe',
              visited.has(k) ? 'is-visited' : '',
              isCurrent ? 'is-current' : '',
            ];
            return (
              <g
                key={k}
                data-key={k}
                className={cls.join(' ')}
                role="button"
                tabIndex={k === tabStop ? 0 : -1}
                aria-label={describe(n) + (exit && !isCurrent ? `, via ${exit.names.join(' or ')}` : '')}
                aria-current={isCurrent || undefined}
                onClick={() => onPick(n)}
                onKeyDown={e => onKeyDown(e, n)}
              >
                <title>{describe(n)}</title>
                <circle cx={x(n)} cy={y(n)} r={20} className="mw-hit" />
                {isCurrent && <circle cx={x(n)} cy={y(n)} r={R + 5} className="mw-ring" />}
                <circle cx={x(n)} cy={y(n)} r={R} className="mw-dot" />
                {exit && (
                  <text x={x(n)} y={y(n) + (rowOf(n) < rowOf(v) ? -14 : 24)} textAnchor="middle" className="mw-exit-label">
                    {isCurrent ? '↺ ' : ''}
                    {exit.names.join(' / ')}
                  </text>
                )}
              </g>
            );
          })}
        </svg>
      </div>
    </section>
  );
}
