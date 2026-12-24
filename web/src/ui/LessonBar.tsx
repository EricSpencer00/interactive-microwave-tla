import { useEffect, useRef } from 'react';
import { LESSONS } from './lessons';

export function LessonBar({
  index,
  done,
  onSelect,
}: {
  index: number;
  done: ReadonlySet<number>;
  onSelect: (i: number) => void;
}) {
  const lesson = LESSONS[index];
  const isDone = done.has(index);
  const steps = useRef<HTMLOListElement>(null);
  useEffect(() => {
    // Keep the current tab visible on narrow screens without moving the page.
    const box = steps.current!;
    const tab = box.children[index] as HTMLElement;
    box.scrollLeft = tab.offsetLeft - box.offsetLeft - (box.clientWidth - tab.offsetWidth) / 2;
  }, [index]);
  return (
    <section className="mw-lesson" aria-label="Lesson">
      <ol className="mw-steps" ref={steps}>
        {LESSONS.map((l, i) => (
          <li key={l.title}>
            <button
              className={done.has(i) ? 'is-done' : ''}
              aria-current={i === index ? 'step' : undefined}
              onClick={() => onSelect(i)}
            >
              <span className="mw-step-mark">{done.has(i) ? '✓' : i + 1}</span>
              {l.title}
            </button>
          </li>
        ))}
      </ol>
      <div className="mw-lesson-body">
        <div>
          <p className="mw-idea">{lesson.idea}</p>
          <p className={isDone ? 'mw-task is-done' : 'mw-task'} role="status">
            {isDone ? lesson.outcome : lesson.task}
          </p>
        </div>
        {index < LESSONS.length - 1 && (
          <button
            className={isDone ? 'mw-btn mw-btn-primary' : 'mw-btn'}
            onClick={() => onSelect(index + 1)}
          >
            {isDone ? 'Next' : 'Skip'}
          </button>
        )}
      </div>
    </section>
  );
}
