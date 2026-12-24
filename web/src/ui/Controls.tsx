import { Model, Vars } from '../model/state';
import { actionsOf, blockedBy } from '../checker/spec';
import { LABELS } from './labels';

const ORDER = ['TogglePower', 'IncrementTime', 'Start', 'Cancel', 'OpenDoor', 'CloseDoor', 'Tick'];

export function Controls({
  v,
  model,
  onAct,
}: {
  v: Vars;
  model: Model;
  onAct: (name: string) => void;
}) {
  return (
    <div className="mw-controls">
      {ORDER.map(name => {
        const blocked = blockedBy(actionsOf(model).find(a => a.name === name)!, v);
        return (
          // aria-disabled keeps keyboard focus on a button that disables itself.
          <button
            key={name}
            className="mw-btn mw-action"
            aria-disabled={blocked !== undefined}
            onClick={() => onAct(name)}
          >
            {LABELS[name]}
            <code>{blocked ? `needs ${blocked}` : 'enabled'}</code>
          </button>
        );
      })}
    </div>
  );
}
