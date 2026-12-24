import { describe, it, expect } from 'vitest';
import { check } from '../check';
import { Safe, actionsOf } from '../spec';
import { STUTTER_NAME } from '../stutter';
import { Init, Model, eqVars } from '../../model/state';

const model = (interlock: boolean, fairness: boolean, timerLock: boolean): Model => ({
  interlock,
  fairness,
  timerLock,
});

// Expected values come from running TLC on moduleText() for each variant.
const cases: [Model, { states: number; safe: boolean; live: boolean }][] = [
  [model(true, true, false), { states: 40, safe: true, live: false }],
  [model(true, false, false), { states: 40, safe: true, live: false }],
  [model(true, true, true), { states: 40, safe: true, live: true }],
  [model(true, false, true), { states: 40, safe: true, live: false }],
  [model(false, true, false), { states: 52, safe: false, live: false }],
  [model(false, false, false), { states: 52, safe: false, live: false }],
  [model(false, true, true), { states: 52, safe: false, live: true }],
  [model(false, false, true), { states: 52, safe: false, live: false }],
];

describe('checker', () => {
  it.each(cases)('%o', (m, want) => {
    const r = check(m);
    expect({ states: r.states, safe: !r.unsafe, live: !r.endless }).toEqual(want);

    for (const steps of [r.unsafe, r.endless?.steps]) {
      if (!steps) continue;
      expect(steps[0].state).toEqual(Init);
      steps.slice(1).forEach(({ name, state }, i) => {
        const from = steps[i].state;
        if (name === STUTTER_NAME) return expect(eqVars(from, state)).toBe(true);
        const a = actionsOf(m).find(x => x.name === name)!;
        expect(a.enabled(from)).toBe(true);
        expect(a.step(from)).toEqual(state);
      });
    }
    if (r.unsafe) expect(Safe(r.unsafe[r.unsafe.length - 1].state)).toBe(false);
    if (r.endless) {
      const { steps, loopTo } = r.endless;
      expect(steps[steps.length - 1].state).toEqual(steps[loopTo].state);
      expect(steps.slice(loopTo).every(s => s.state.radiation === 'ON')).toBe(true);
      // A fair cycle has to tick: Tick is enabled in every heating state.
      if (m.fairness) expect(steps.slice(loopTo + 1).some(s => s.name === 'Tick')).toBe(true);
    }
  });

  it('without fairness, heat never ends because of stuttering', () => {
    expect(check(model(true, false, true)).endless!.steps.map(s => s.name)).toEqual([
      'Init', 'TogglePower', 'IncrementTime', 'Start', STUTTER_NAME,
    ]);
  });

  it('with fairness, heat never ends because of +3s', () => {
    const { steps, loopTo } = check(model(true, true, false)).endless!;
    expect(steps.slice(loopTo + 1).map(s => s.name).sort()).toEqual([
      'IncrementTime', 'Tick', 'Tick', 'Tick',
    ]);
  });
});
