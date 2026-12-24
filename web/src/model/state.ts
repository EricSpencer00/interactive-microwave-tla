// The VARIABLES of Microwave.tla. One value for each is one state.
export type DoorState = 'OPEN' | 'CLOSED';
export type OnOff = 'ON' | 'OFF';

// Microwave.tla leaves time unbounded. Two presses of +3s keep the reachable
// graph small enough to draw in full.
export const MAX_TIME = 6;

export interface Vars {
  door: DoorState;
  time: number;
  radiation: OnOff;
  power: OnOff;
}

export const Init: Vars = {
  door: 'CLOSED',
  time: 0,
  radiation: 'OFF',
  power: 'OFF',
};

export const keyOf = (v: Vars) => `${v.door}|${v.time}|${v.radiation}|${v.power}`;

export const eqVars = (a: Vars, b: Vars): boolean => keyOf(a) === keyOf(b);

/** The parts of the spec a student can change. */
export interface Model {
  /** OpenDoor turns radiation off. */
  interlock: boolean;
  /** Spec includes WF_vars(Tick). */
  fairness: boolean;
  /** IncrementTime requires radiation = OFF. */
  timerLock: boolean;
}

/** Microwave.tla as written. */
export const BASE_MODEL: Model = { interlock: true, fairness: true, timerLock: false };
