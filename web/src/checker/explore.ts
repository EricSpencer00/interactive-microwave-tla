// Breadth-first exploration, so every path found is a shortest one.

import { BASE_MODEL, Init, Model, Vars, keyOf } from '../model/state';
import { Next, Safe } from './spec';

/** One step of a behavior: the action taken and the state it led to. */
export interface Step {
  name: string;
  state: Vars;
}

export type Successors = (v: Vars) => { name: string; v2: Vars }[];

interface Visit extends Step {
  parent?: string;
}

/** Everything reachable from `from`, in BFS order, with parent links. */
export const explore = (from: Vars, next: Successors): Map<string, Visit> => {
  const seen = new Map<string, Visit>([[keyOf(from), { name: 'Init', state: from }]]);
  // A Map iterates over entries added during the loop, so it is the queue too.
  for (const [k, { state }] of seen) {
    for (const { name, v2 } of next(state)) {
      if (!seen.has(keyOf(v2))) seen.set(keyOf(v2), { name, state: v2, parent: k });
    }
  }
  return seen;
};

/** The steps from the root of `seen` to `to`, both included. */
export const pathTo = (seen: Map<string, Visit>, to: Vars): Step[] | undefined => {
  const path: Step[] = [];
  let k: string | undefined = keyOf(to);
  while (k !== undefined) {
    const visit = seen.get(k);
    if (!visit) return undefined;
    path.unshift({ name: visit.name, state: visit.state });
    k = visit.parent;
  }
  return path;
};

export const reachable = (m: Model = BASE_MODEL) => explore(Init, v => Next(v, m));

/** A shortest behavior ending in a state that breaks Safe, if there is one. */
export const findUnsafe = (m: Model): Step[] | undefined => {
  const seen = reachable(m);
  const bad = [...seen.values()].find(({ state }) => !Safe(state));
  return bad && pathTo(seen, bad.state);
};
