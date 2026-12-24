// [Next]_vars allows a Next step or a stuttering step, where vars' = vars.

import { BASE_MODEL, Model, Vars } from '../model/state';
import { Action, Next } from './spec';

export const STUTTER_NAME = '(stutter)';

export const Stutter: Action = {
  name: STUTTER_NAME,
  enabled: () => true,
  step: v => ({ ...v }),
};

export const NextWithStutter = (v: Vars, m: Model = BASE_MODEL): { name: string; v2: Vars }[] => [
  ...Next(v, m),
  { name: Stutter.name, v2: Stutter.step(v) },
];
