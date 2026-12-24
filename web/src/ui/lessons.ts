import { BASE_MODEL, Model } from '../model/state';
import { Sim, current } from '../sim/sim';

export interface Lesson {
  title: string;
  idea: string;
  task: string;
  /** Shown once the task is done. */
  outcome: string;
  model: Model;
  done(s: Sim): boolean;
}

export const LESSONS: Lesson[] = [
  {
    title: 'State',
    idea: 'A state gives every variable a value.',
    task: 'Turn the power on.',
    outcome: 'One variable changed. That is a new state.',
    model: BASE_MODEL,
    done: s => current(s).state.power === 'ON',
  },
  {
    title: 'Actions',
    idea: 'An action can run only when its guards are true.',
    task: 'Start heating.',
    outcome: 'Start needed time, power and a closed door.',
    model: BASE_MODEL,
    done: s => current(s).state.radiation === 'ON',
  },
  {
    title: 'State space',
    idea: 'Each dot is a state the microwave can reach.',
    task: 'Click any dot.',
    outcome: 'The trace shows how to get there from Init.',
    model: BASE_MODEL,
    done: s => s.jumped,
  },
  {
    title: 'Safety',
    idea: 'Safe: never heat with the door open.',
    task: 'Turn off the door interlock, then run the check.',
    outcome: 'Safe fails. Replay the shortest way to break it.',
    model: BASE_MODEL,
    done: s => !!s.result?.unsafe,
  },
  {
    title: 'Liveness',
    idea: 'HeatLiveness: heating always ends.',
    task: 'Run the check.',
    outcome: 'Nothing forces Tick to run, so heating can stutter forever.',
    model: { ...BASE_MODEL, fairness: false },
    done: s => !s.model.fairness && !!s.result?.endless,
  },
  {
    title: 'Fairness',
    idea: 'Weak fairness: an action that stays enabled must run.',
    task: 'Make Tick fair, then run the check.',
    outcome: 'Tick runs now, but +3s can keep refilling the timer.',
    model: { ...BASE_MODEL, fairness: false },
    done: s => s.model.fairness && !!s.result?.endless,
  },
  {
    title: 'Fix',
    idea: 'A failed check points at the spec to change.',
    task: 'Lock the timer while heating, then run the check.',
    outcome: 'Both properties hold in every reachable state.',
    model: BASE_MODEL,
    done: s => !!s.result && !s.result.unsafe && !s.result.endless,
  },
];
