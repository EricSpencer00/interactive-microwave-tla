import { Model } from '../model/state';
import { Step, findUnsafe, reachable } from './explore';
import { Lasso, findEndlessHeat } from './liveness';

export interface Result {
  states: number;
  /** Counterexample to Safe. */
  unsafe?: Step[];
  /** Counterexample to HeatLiveness. */
  endless?: Lasso;
}

export const check = (m: Model): Result => ({
  states: reachable(m).size,
  unsafe: findUnsafe(m),
  endless: findEndlessHeat(m),
});
