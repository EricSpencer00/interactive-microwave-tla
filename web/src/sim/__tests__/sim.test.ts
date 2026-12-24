import { describe, it, expect } from 'vitest';
import { BASE_MODEL, Init } from '../../model/state';
import { findEndlessHeat } from '../../checker/liveness';
import { findUnsafe } from '../../checker/explore';
import { Event, Sim, current, reduce, start } from '../sim';

const run = (s: Sim, ...events: Event[]) => events.reduce(reduce, s);
const act = (name: string): Event => ({ type: 'act', name });
const second: Event = { type: 'second' };
const heat = [act('TogglePower'), act('IncrementTime'), act('Start')];

describe('simulator', () => {
  it('ignores disabled actions', () => {
    const s = start();
    expect(run(s, act('Start'))).toBe(s);
  });

  it('ticks down to OFF when Tick is fair', () => {
    const s = run(start(), ...heat, second, second, second);
    expect(current(s).state).toEqual({ ...Init, power: 'ON' });
  });

  it('stutters while heating when Tick is not fair', () => {
    const s = run(start({ ...BASE_MODEL, fairness: false }), ...heat, second, second);
    expect(s.stutters).toBe(2);
    expect(current(s).state.time).toBe(3);
  });

  it('acting from an earlier step drops the later ones', () => {
    const s = run(start(), ...heat, { type: 'seek', to: 1 }, act('OpenDoor'));
    expect(s.steps.map(x => x.name)).toEqual(['Init', 'TogglePower', 'OpenDoor']);
  });

  it('looking at a step holds the clock until the next action', () => {
    const held = run(start(), ...heat, { type: 'seek', to: 3 });
    expect(run(held, second)).toBe(held);
    expect(run(held, act('TogglePower')).clock).toBe('running');
  });

  it('an explicit pause survives actions', () => {
    const s = run(start(), { type: 'clock', run: false }, ...heat, second);
    expect(current(s).state.time).toBe(3);
  });

  it('jumps to a state along a shortest path', () => {
    const to = { door: 'CLOSED', time: 2, radiation: 'ON', power: 'ON' } as const;
    const s = run(start(), { type: 'jump', to });
    expect(current(s).state).toEqual(to);
    expect(s.steps).toHaveLength(5);
  });

  it('will not jump to an unreachable state', () => {
    const s = start();
    expect(run(s, { type: 'jump', to: { ...Init, door: 'OPEN', radiation: 'ON', time: 3 } })).toBe(s);
  });

  it('replays a lasso forever', () => {
    const lasso = findEndlessHeat(BASE_MODEL)!;
    let s = run(start(), { type: 'replay', ...lasso });
    for (let i = 0; i < 50; i++) {
      s = run(s, second);
      if (i >= lasso.loopTo) expect(current(s).state.radiation).toBe('ON');
    }
    expect(s.clock).toBe('running');
  });

  it('stops at the end of a safety counterexample', () => {
    const model = { ...BASE_MODEL, interlock: false };
    let s = run(start(model), { type: 'replay', steps: findUnsafe(model)! });
    for (let i = 0; i < 10; i++) s = run(s, second);
    expect(current(s).state).toMatchObject({ door: 'OPEN', radiation: 'ON' });
    expect(s.clock).toBe('held');
  });

  it('resets when a spec change rules out the current behavior', () => {
    const unsafe = run(start({ ...BASE_MODEL, interlock: false }), ...heat, act('OpenDoor'));
    expect(run(unsafe, { type: 'model', model: BASE_MODEL }).steps).toHaveLength(1);
    const fair = run(start(), ...heat);
    const unfair = run(fair, { type: 'model', model: { ...BASE_MODEL, fairness: false } });
    expect(unfair.steps).toEqual(fair.steps);
  });
});
