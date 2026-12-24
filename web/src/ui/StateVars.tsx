import { Vars } from '../model/state';

const NAMES = ['door', 'time', 'radiation', 'power'] as const;

/** The current state. Values changed by the last step are marked. */
export function StateVars({ v, prev }: { v: Vars; prev?: Vars }) {
  return (
    <dl className="mw-vars">
      {NAMES.map(n => (
        <div key={n} className={prev && prev[n] !== v[n] ? 'is-changed' : ''}>
          <dt>{n}</dt>
          <dd>{v[n]}</dd>
        </div>
      ))}
    </dl>
  );
}
