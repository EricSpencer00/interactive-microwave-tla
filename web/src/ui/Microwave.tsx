import { Vars } from '../model/state';

export function Microwave({ v }: { v: Vars }) {
  const heating = v.radiation === 'ON';
  const open = v.door === 'OPEN';
  const powered = v.power === 'ON';

  return (
    <svg
      viewBox="0 0 440 236"
      className="mw-oven"
      role="img"
      aria-label={`Microwave: door ${v.door}, time ${v.time}, radiation ${v.radiation}, power ${v.power}`}
    >
      <rect x="40" y="222" width="32" height="10" rx="3" className="mw-foot" />
      <rect x="368" y="222" width="32" height="10" rx="3" className="mw-foot" />
      <rect x="6" y="6" width="428" height="220" rx="14" className="mw-body" />
      <rect
        x="24"
        y="24"
        width="286"
        height="184"
        rx="6"
        className={`mw-cavity ${heating ? 'is-hot' : ''} ${heating && open ? 'is-unsafe' : ''}`}
      />
      <ellipse cx="167" cy="184" rx="62" ry="9" className="mw-plate" />
      <path d="M137 180 q30 -38 60 0 z" className="mw-food" />
      {heating && (
        <g className="mw-waves">
          <path d="M92 74 q12 -12 24 0 t24 0" />
          <path d="M184 66 q12 -12 24 0 t24 0" />
          <path d="M130 112 q12 -12 24 0 t24 0" />
        </g>
      )}
      <g className={`mw-door ${open ? 'is-open' : ''}`}>
        <rect x="18" y="18" width="298" height="196" rx="8" className="mw-door-frame" />
        <rect x="40" y="40" width="236" height="152" rx="5" className="mw-door-glass" />
        <rect x="290" y="56" width="10" height="120" rx="5" className="mw-door-handle" />
      </g>
      <rect x="330" y="30" width="88" height="44" rx="5" className="mw-display" />
      <text x="374" y="60" textAnchor="middle" className={`mw-digits ${powered ? '' : 'is-off'}`}>
        {`0:${String(v.time).padStart(2, '0')}`}
      </text>
      <circle cx="342" cy="100" r="5" className={`mw-led ${powered ? 'is-power' : ''}`} />
      <text x="354" y="104" className="mw-led-label">power</text>
      <circle cx="342" cy="124" r="5" className={`mw-led ${heating ? 'is-heat' : ''}`} />
      <text x="354" y="128" className="mw-led-label">radiation</text>
    </svg>
  );
}
