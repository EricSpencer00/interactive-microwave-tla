import { useEffect, useRef, useState } from 'react';
import { Model, Vars } from '../model/state';
import { blocksOf, moduleText } from '../checker/spec';
import { reveal } from './Trace';

/** The spec as TLA+. Guards show whether they hold; the last action is lit. */
export function SpecView({ model, v, last }: { model: Model; v: Vars; last: string }) {
  const box = useRef<HTMLDivElement>(null);
  const [copied, setCopied] = useState(false);
  useEffect(() => {
    reveal(box.current, box.current?.querySelector<HTMLElement>('.is-lit'));
  }, [last]);
  useEffect(() => setCopied(false), [model]);

  const copy = () =>
    navigator.clipboard?.writeText(moduleText(model)).then(
      () => setCopied(true),
      () => {},
    );

  return (
    <section className="mw-card">
      <header className="mw-card-head">
        <h2>Spec</h2>
        <button className="mw-btn mw-btn-small" onClick={copy}>
          {copied ? 'Copied' : 'Copy'}
        </button>
      </header>
      <div className="mw-spec" ref={box} tabIndex={0} role="region" aria-label="TLA+ spec">
        {blocksOf(model).map(b => (
          <div key={b.name} className={b.name === last ? 'mw-def is-lit' : 'mw-def'}>
            <div>
              <b>{b.name}</b> == {b.body}
            </div>
            {b.lines?.map(l => {
              const holds = l.test?.(v);
              return (
                <div
                  key={l.text}
                  className={`mw-conj ${holds === undefined ? '' : holds ? 'is-true' : 'is-false'}`}
                >
                  {`/\\ ${l.text}`}
                  {holds !== undefined && (
                    <span aria-label={holds ? 'true' : 'false'}>{holds ? '✓' : '✗'}</span>
                  )}
                </div>
              );
            })}
          </div>
        ))}
      </div>
    </section>
  );
}
