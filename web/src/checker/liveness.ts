// Checks HeatLiveness == (radiation = ON) ~> (radiation = OFF).
//
// A counterexample is a lasso: a path to a radiating state, then a cycle that
// never leaves radiation = ON. Under WF_vars(Tick) the cycle must also be fair:
// it takes a Tick, or passes through a state where Tick is disabled.

import { Model, Vars, eqVars } from '../model/state';
import { Step, explore, pathTo, reachable } from './explore';
import { actionsOf } from './spec';
import { NextWithStutter, STUTTER_NAME } from './stutter';

export interface Lasso {
  steps: Step[];
  /** The last state equals steps[loopTo].state, and the behavior repeats from there. */
  loopTo: number;
}

const heating = (v: Vars) => v.radiation === 'ON';

export const findEndlessHeat = (m: Model): Lasso | undefined => {
  const seen = reachable(m);
  const next = (v: Vars) => NextWithStutter(v, m).filter(s => heating(s.v2));
  const tick = actionsOf(m).find(a => a.name === 'Tick')!;

  let best: Lasso | undefined;
  for (const { state } of seen.values()) {
    if (!heating(state)) continue;

    // A cycle through this state, starting with a step that makes it fair.
    const cycles: Step[][] = [];
    if (!m.fairness || !tick.enabled(state)) cycles.push([{ name: STUTTER_NAME, state }]);
    for (const { name, v2 } of next(state)) {
      if (name !== 'Tick' || eqVars(v2, state)) continue;
      const back = pathTo(explore(v2, next), state);
      if (back) cycles.push([{ name, state: v2 }, ...back.slice(1)]);
    }

    const prefix = pathTo(seen, state)!;
    for (const cycle of cycles) {
      if (!best || prefix.length + cycle.length < best.steps.length) {
        best = { steps: [...prefix, ...cycle], loopTo: prefix.length - 1 };
      }
    }
  }
  return best;
};
