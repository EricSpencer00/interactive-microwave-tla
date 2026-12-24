// The simulator: one behavior, a cursor into it, and the clock. Pure, so the
// UI drives it with useReducer.

import { BASE_MODEL, Init, Model, Vars, eqVars } from '../model/state';
import { Result, check } from '../checker/check';
import { Step, pathTo, reachable } from '../checker/explore';
import { Next, actionsOf } from '../checker/spec';
import { STUTTER_NAME } from '../checker/stutter';

export interface Sim {
  model: Model;
  steps: Step[];
  cursor: number;
  /** Set while replaying a behavior that repeats from this step forever. */
  loopTo?: number;
  /** `held` is a pause made by looking around; the next action ends it. */
  clock: 'running' | 'held' | 'paused';
  /** Seconds spent stuttering in the current state. */
  stutters: number;
  /** Set once a state has been picked on the graph. */
  jumped: boolean;
  result?: Result;
}

export type Event =
  | { type: 'act'; name: string }
  | { type: 'second' }
  | { type: 'seek'; to: number }
  | { type: 'jump'; to: Vars }
  | { type: 'model'; model: Model }
  | { type: 'check' }
  | { type: 'replay'; steps: Step[]; loopTo?: number }
  | { type: 'clock'; run: boolean }
  | { type: 'reset'; model?: Model };

export const start = (model: Model = BASE_MODEL): Sim => ({
  model,
  steps: [{ name: 'Init', state: Init }],
  cursor: 0,
  clock: 'running',
  stutters: 0,
  jumped: false,
});

export const current = (s: Sim): Step => s.steps[s.cursor];

const MAX_STEPS = 200;

/** Take an action from the current state, dropping any steps after it. */
const act = (s: Sim, name: string): Sim => {
  const { state } = current(s);
  const action = actionsOf(s.model).find(a => a.name === name);
  if (!action?.enabled(state)) return s;
  const steps = [...s.steps.slice(0, s.cursor + 1), { name, state: action.step(state) }].slice(
    -MAX_STEPS,
  );
  return {
    ...s,
    steps,
    cursor: steps.length - 1,
    loopTo: undefined,
    stutters: 0,
    clock: s.clock === 'held' ? 'running' : s.clock,
  };
};

const second = (s: Sim): Sim => {
  if (s.clock !== 'running') return s;
  const last = s.steps.length - 1;
  if (s.cursor < last || s.loopTo !== undefined) {
    const cursor = s.cursor < last ? s.cursor + 1 : s.loopTo! + 1;
    // A finished replay holds still on its last state.
    const done = cursor === last && s.loopTo === undefined;
    return {
      ...s,
      cursor,
      stutters: s.steps[cursor].name === STUTTER_NAME ? s.stutters + 1 : 0,
      clock: done ? 'held' : 'running',
    };
  }
  if (current(s).state.radiation === 'OFF') return s;
  return s.model.fairness ? act(s, 'Tick') : { ...s, stutters: s.stutters + 1 };
};

/** Is this behavior still allowed under `model`? */
const allows = (model: Model, steps: Step[]): boolean =>
  steps.every(({ name, state }, i) => {
    if (i === 0) return true;
    const from = steps[i - 1].state;
    if (name === STUTTER_NAME) return true;
    const a = actionsOf(model).find(x => x.name === name)!;
    return a.enabled(from) && eqVars(a.step(from), state);
  });

export const reduce = (s: Sim, e: Event): Sim => {
  switch (e.type) {
    case 'act':
      return act(s, e.name);
    case 'second':
      return second(s);
    case 'seek':
      return { ...s, cursor: e.to, stutters: 0, clock: 'held' };
    case 'jump': {
      // A neighbor is one action away; anywhere else gets a fresh shortest path.
      const near = Next(current(s).state, s.model).find(n => eqVars(n.v2, e.to));
      if (near) return { ...act(s, near.name), jumped: true };
      const steps = pathTo(reachable(s.model), e.to);
      if (!steps) return s;
      return {
        ...s,
        steps,
        cursor: steps.length - 1,
        loopTo: undefined,
        stutters: 0,
        clock: 'held',
        jumped: true,
      };
    }
    case 'model': {
      const kept = s.steps.slice(0, s.cursor + 1);
      return allows(e.model, kept)
        ? { ...s, model: e.model, steps: kept, loopTo: undefined, stutters: 0, result: undefined }
        : start(e.model);
    }
    case 'check':
      return { ...s, result: check(s.model) };
    case 'replay':
      return {
        ...s,
        steps: e.steps,
        loopTo: e.loopTo,
        cursor: 0,
        stutters: 0,
        clock: 'running',
      };
    case 'clock':
      return { ...s, clock: e.run ? 'running' : 'paused' };
    case 'reset':
      return start(e.model ?? s.model);
  }
};
