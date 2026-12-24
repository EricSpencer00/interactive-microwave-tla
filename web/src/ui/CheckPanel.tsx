import { Model } from '../model/state';
import { Result } from '../checker/check';
import { Step } from '../checker/explore';

const OPTIONS: { key: keyof Model; label: string }[] = [
  { key: 'interlock', label: 'Door interlock' },
  { key: 'fairness', label: 'Fair Tick' },
  { key: 'timerLock', label: 'Lock timer while heating' },
];

export function CheckPanel({
  model,
  result,
  onModel,
  onCheck,
  onReplay,
}: {
  model: Model;
  result?: Result;
  onModel: (m: Model) => void;
  onCheck: () => void;
  onReplay: (steps: Step[], loopTo?: number) => void;
}) {
  const property = (name: string, steps?: Step[], loopTo?: number) => (
    <li className={!result ? '' : steps ? 'is-bad' : 'is-good'}>
      <code>{name}</code>
      <span>{!result ? 'Not checked' : steps ? '✗ Fails' : '✓ Holds'}</span>
      {steps && (
        <button className="mw-btn mw-btn-small" onClick={() => onReplay(steps, loopTo)}>
          Replay
        </button>
      )}
    </li>
  );

  return (
    <section className="mw-card">
      <header className="mw-card-head">
        <h2>Model check</h2>
        <button className="mw-btn mw-btn-primary mw-btn-small" onClick={onCheck}>
          Run check
        </button>
      </header>
      <div className="mw-check">
        <fieldset>
          <legend>Spec</legend>
          {OPTIONS.map(o => (
            <label key={o.key}>
              <input
                type="checkbox"
                checked={model[o.key]}
                onChange={e => onModel({ ...model, [o.key]: e.target.checked })}
              />
              {o.label}
            </label>
          ))}
        </fieldset>
        <ul className="mw-results" aria-live="polite">
          {property('Safe', result?.unsafe)}
          {property('HeatLiveness', result?.endless?.steps, result?.endless?.loopTo)}
          <li>
            <span>States checked</span>
            <span>{result ? result.states : '–'}</span>
          </li>
        </ul>
      </div>
    </section>
  );
}
