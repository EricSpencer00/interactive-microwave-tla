# TLA+ microwave, browser version

A seven-step tour of [`Microwave.tla`](../Microwave.tla): state, actions, state
space, safety, liveness, fairness, and a fix.

```sh
npm install
npm run dev
npm test
npm run build   # static site in dist/
```

It combines the earlier version in this folder with the state graph and spec
view from [tla-microwave](https://github.com/EricSpencer00/tla-microwave).

## How it works

- `src/checker/spec.ts` defines each action once: its TLA+ text and its
  semantics. The buttons, the spec panel, and the checker all use it. A test
  compares the text with `Microwave.tla`.
- `src/checker/explore.ts` finds every reachable state, breadth first.
- `src/checker/liveness.ts` looks for a cycle that heats forever, honoring weak
  fairness on `Tick`.
- `src/sim/sim.ts` is the simulator, a pure reducer.

`time` is bounded at 6 so the whole graph fits on screen.

## Spec variants

The page can change three parts of the spec. The results below match TLC on the
text that the Copy button gives, with `CONSTRAINT TimeBound`.

| Door interlock | Fair `Tick` | Timer lock | States | `Safe` | `HeatLiveness` |
| --- | --- | --- | --- | --- | --- |
| on | on | off | 40 | holds | fails |
| on | off | either | 40 | holds | fails |
| on | on | on | 40 | holds | holds |
| off | on | off | 52 | fails | fails |
| off | off | either | 52 | fails | fails |
| off | on | on | 52 | fails | holds |

The first row is `Microwave.tla` as written. Fairness alone does not give
`HeatLiveness`, because `IncrementTime` can keep refilling the timer while it
heats.

## Embedding

The bundle mounts on `#microwave-root` or `#root`. Its file names are stable
(`assets/index.js`, `assets/index.css`), and its styles are scoped to `.mw-app`.
