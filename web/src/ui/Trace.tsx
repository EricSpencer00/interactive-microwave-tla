import { useEffect, useRef } from 'react';
import { Vars } from '../model/state';
import { Sim } from '../sim/sim';

const NAMES = ['door', 'time', 'radiation', 'power'] as const;

const changes = (a: Vars | undefined, b: Vars) =>
  NAMES.filter(n => !a || a[n] !== b[n])
    .map(n => `${n} = ${b[n]}`)
    .join(', ') || 'no change';

/** Scroll `el` into view inside `box` without moving the page. */
export const reveal = (box: HTMLElement | null, el: HTMLElement | null | undefined) => {
  if (!box || !el) return;
  const top = el.offsetTop - box.offsetTop;
  if (top < box.scrollTop) box.scrollTop = top;
  else if (top + el.offsetHeight > box.scrollTop + box.clientHeight)
    box.scrollTop = top + el.offsetHeight - box.clientHeight;
};

export function Trace({
  sim,
  onSeek,
  onClock,
  onReset,
}: {
  sim: Sim;
  onSeek: (i: number) => void;
  onClock: (run: boolean) => void;
  onReset: () => void;
}) {
  const { steps, cursor, loopTo, stutters, clock } = sim;
  const list = useRef<HTMLOListElement>(null);
  useEffect(() => {
    reveal(list.current, list.current?.children[cursor] as HTMLElement);
  }, [cursor, steps]);

  const running = clock === 'running';
  return (
    <section className="mw-card">
      <header className="mw-card-head">
        <h2>Trace</h2>
        <button className="mw-btn mw-btn-small" onClick={() => onClock(!running)}>
          {running ? 'Pause' : 'Play'}
        </button>
        <button className="mw-btn mw-btn-small" onClick={onReset}>
          Reset
        </button>
      </header>
      <ol className="mw-trace" ref={list}>
        {steps.map((s, i) => (
          <li key={i} className={loopTo !== undefined && i > loopTo ? 'is-loop' : ''}>
            <button aria-current={i === cursor ? 'step' : undefined} onClick={() => onSeek(i)}>
              <span>{i}</span>
              <strong>{s.name}</strong>
              <code>{changes(steps[i - 1]?.state, s.state)}</code>
            </button>
          </li>
        ))}
      </ol>
      {(loopTo !== undefined || stutters > 0) && (
        <p className="mw-forever" role="status">
          {loopTo !== undefined ? `↺ Repeats from step ${loopTo} forever` : `Stuttering for ${stutters}s`}
        </p>
      )}
    </section>
  );
}
