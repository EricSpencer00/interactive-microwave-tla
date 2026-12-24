// Transcription of Microwave.tla. Each action carries its TLA+ text next to
// its semantics, so the buttons, the spec panel and the checker share one
// definition. spec.test.ts compares the text with Microwave.tla.

import { BASE_MODEL, MAX_TIME, Model, Vars } from '../model/state';

export interface Line {
  text: string;
  /** Present on guards: does this conjunct hold in v? */
  test?: (v: Vars) => boolean;
}

export interface Action {
  name: string;
  enabled(v: Vars): boolean;
  step(v: Vars): Vars;
}

export interface SpecAction extends Action {
  lines: Line[];
}

const action = (
  name: string,
  lines: Line[],
  step: (v: Vars) => Vars,
  bounded: (v: Vars) => boolean = () => true,
): SpecAction => ({
  name,
  lines,
  step,
  enabled: v => bounded(v) && lines.every(l => !l.test || l.test(v)),
});

const build = (m: Model): readonly SpecAction[] => [
  action(
    'TogglePower',
    [
      { text: 'UNCHANGED <<door, time, radiation>>' },
      { text: "power' = IF power = ON THEN OFF ELSE ON" },
    ],
    v => ({ ...v, power: v.power === 'ON' ? 'OFF' : 'ON' }),
  ),
  action(
    'IncrementTime',
    [
      ...(m.timerLock
        ? [{ text: 'radiation = OFF', test: (v: Vars) => v.radiation === 'OFF' }]
        : []),
      { text: 'UNCHANGED <<door, radiation, power>>' },
      { text: "time' = time + 3" },
    ],
    v => ({ ...v, time: v.time + 3 }),
    v => v.time + 3 <= MAX_TIME,
  ),
  action(
    'Start',
    [
      { text: 'time > 0', test: v => v.time > 0 },
      { text: 'door = CLOSED', test: v => v.door === 'CLOSED' },
      { text: 'power = ON', test: v => v.power === 'ON' },
      { text: "radiation' = ON" },
      { text: 'UNCHANGED <<door, time, power>>' },
    ],
    v => ({ ...v, radiation: 'ON' }),
  ),
  action(
    'Tick',
    [
      { text: 'time > 0', test: v => v.time > 0 },
      { text: "time' = time - 1" },
      { text: 'UNCHANGED <<door, power>>' },
      { text: "radiation' = IF time' = 0 THEN OFF ELSE radiation" },
    ],
    v => ({ ...v, time: v.time - 1, radiation: v.time === 1 ? 'OFF' : v.radiation }),
  ),
  action(
    'Cancel',
    [
      { text: "time' = 0" },
      { text: "radiation' = OFF" },
      { text: 'UNCHANGED <<door, power>>' },
    ],
    v => ({ ...v, time: 0, radiation: 'OFF' }),
  ),
  action(
    'CloseDoor',
    [
      { text: 'door = OPEN', test: v => v.door === 'OPEN' },
      { text: "door' = CLOSED" },
      { text: 'UNCHANGED <<time, radiation, power>>' },
    ],
    v => ({ ...v, door: 'CLOSED' }),
  ),
  action(
    'OpenDoor',
    [
      { text: 'door = CLOSED', test: v => v.door === 'CLOSED' },
      { text: "door' = OPEN" },
      ...(m.interlock
        ? [{ text: "radiation' = OFF" }, { text: 'UNCHANGED <<time, power>>' }]
        : [{ text: 'UNCHANGED <<time, radiation, power>>' }]),
    ],
    v => ({ ...v, door: 'OPEN', radiation: m.interlock ? 'OFF' : v.radiation }),
  ),
];

const cache = new Map<string, readonly SpecAction[]>();

export const actionsOf = (m: Model): readonly SpecAction[] => {
  const k = `${m.interlock}|${m.timerLock}`;
  let actions = cache.get(k);
  if (!actions) cache.set(k, (actions = build(m)));
  return actions;
};

export const Next = (v: Vars, m: Model = BASE_MODEL): { name: string; v2: Vars }[] =>
  actionsOf(m)
    .filter(a => a.enabled(v))
    .map(a => ({ name: a.name, v2: a.step(v) }));

export const Safe = (v: Vars): boolean => !(v.radiation === 'ON' && v.door === 'OPEN');

/** Why a disabled action cannot run: its first false guard, or the time bound. */
export const blockedBy = (a: SpecAction, v: Vars): string | undefined => {
  if (a.enabled(v)) return undefined;
  return a.lines.find(l => l.test && !l.test(v))?.text ?? `time <= ${MAX_TIME}`;
};

export interface Block {
  name: string;
  /** Text on the `==` line, for one-line definitions. */
  body?: string;
  lines?: Line[];
}

const VARS = '<<door, time, radiation, power>>';

/** The definitions of the module, in file order. */
export const blocksOf = (m: Model): Block[] => [
  {
    name: 'Init',
    lines: ['door = CLOSED', 'time = 0', 'radiation = OFF', 'power = OFF'].map(text => ({ text })),
  },
  ...actionsOf(m).map(a => ({ name: a.name, lines: a.lines })),
  { name: 'Next', body: actionsOf(m).map(a => a.name).join(' \\/ ') },
  { name: 'Safe', body: '~(radiation = ON /\\ door = OPEN)' },
  { name: 'HeatLiveness', body: '(radiation = ON) ~> (radiation = OFF)' },
  { name: 'Spec', body: `Init /\\ [][Next]_${VARS}${m.fairness ? ` /\\ WF_${VARS}(Tick)` : ''}` },
  { name: 'TimeBound', body: `time <= ${MAX_TIME}` },
];

/** A complete module that TLC can run. */
export const moduleText = (m: Model): string =>
  [
    '---- MODULE Microwave ----',
    'EXTENDS Integers',
    'VARIABLES door, time, radiation, power',
    'CONSTANTS OPEN, CLOSED, ON, OFF',
    ...blocksOf(m).map(b =>
      b.lines
        ? `${b.name} ==\n${b.lines.map(l => `  /\\ ${l.text}`).join('\n')}`
        : `${b.name} == ${b.body}`,
    ),
    '====',
  ].join('\n\n') + '\n';
