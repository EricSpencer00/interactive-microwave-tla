import { useEffect, useReducer, useState } from 'react';
import { Safe } from '../checker/spec';
import { current, reduce, start } from '../sim/sim';
import { CheckPanel } from './CheckPanel';
import { Controls } from './Controls';
import { LessonBar } from './LessonBar';
import { LESSONS } from './lessons';
import { Microwave } from './Microwave';
import { SpecView } from './SpecView';
import { StateGraph } from './StateGraph';
import { StateVars } from './StateVars';
import { Trace } from './Trace';

export function App() {
  const [sim, send] = useReducer(reduce, undefined, () => start());
  const [lesson, setLesson] = useState(0);
  const [done, setDone] = useState<ReadonlySet<number>>(new Set());

  // Any action restarts the second, so a click is never followed by an
  // immediate tick.
  useEffect(() => {
    if (sim.clock !== 'running') return;
    const id = setInterval(() => send({ type: 'second' }), 1000);
    return () => clearInterval(id);
  }, [sim.clock, sim.steps]);

  const finished = LESSONS[lesson].done(sim);
  useEffect(() => {
    if (finished) setDone(d => new Set(d).add(lesson));
  }, [finished, lesson]);

  const selectLesson = (i: number) => {
    setLesson(i);
    send({ type: 'reset', model: LESSONS[i].model });
  };

  const { name, state } = current(sim);
  return (
    <div className="mw-app">
      <div className="mw-page">
        <h1>TLA+ microwave</h1>
        <LessonBar index={lesson} done={done} onSelect={selectLesson} />

        <div className="mw-main">
          <section className="mw-card">
            <Microwave v={state} />
            <StateVars v={state} prev={sim.steps[sim.cursor - 1]?.state} />
            {!Safe(state) && (
              <p className="mw-alert" role="alert">
                Unsafe: heating with the door open
              </p>
            )}
            <Controls v={state} model={sim.model} onAct={n => send({ type: 'act', name: n })} />
          </section>
          <StateGraph
            model={sim.model}
            steps={sim.steps}
            cursor={sim.cursor}
            onPick={to => send({ type: 'jump', to })}
          />
        </div>

        <div className="mw-details">
          <CheckPanel
            model={sim.model}
            result={sim.result}
            onModel={model => send({ type: 'model', model })}
            onCheck={() => send({ type: 'check' })}
            onReplay={(steps, loopTo) => send({ type: 'replay', steps, loopTo })}
          />
          <Trace
            sim={sim}
            onSeek={to => send({ type: 'seek', to })}
            onClock={run => send({ type: 'clock', run })}
            onReset={() => send({ type: 'reset' })}
          />
          <SpecView model={sim.model} v={state} last={name} />
        </div>

        <footer className="mw-footer">
          Based on{' '}
          <a href="https://arxiv.org/abs/2407.21152" target="_blank" rel="noreferrer">
            Läufer, Mertin and Thiruvathukal
          </a>
        </footer>
      </div>
    </div>
  );
}
