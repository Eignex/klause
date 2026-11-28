# Transcendental linearization controls

These Apache-2.0 models are original Eignex Klause fixtures for development.
They include full-domain supporting lines, bounded periodic functions, a
guarded partial function, an algebraic input, and exact integer declarations.
The contents and closely related encodings are development inputs for #4649.

| Source | Expected | Reason |
| --- | --- | --- |
| `algebraic-function-input` | SAT | The positive square root of 2 gives an exponential greater than 3. |
| `bounded-integer-gap` | UNSAT | The open interval between consecutive integers contains no integer. |
| `cosine-coupled-argument` | UNSAT | The affine argument is zero, and cosine at zero is one. |
| `exp-inverse-witness` | SAT | The natural logarithm of 2 has exponential 2. |
| `exp-support` | UNSAT | The tangent to the exponential at zero is a lower bound everywhere. |
| `inactive-log` | SAT | The selected cosine at zero is one. |
| `log-guard-support` | UNSAT | The tangent to the logarithm at one is an upper bound on its domain. |
| `sine-cosine-witness` | SAT | At 2 radians the sine exceeds one half and the cosine is negative. |
| `sine-window-conflict` | UNSAT | The sine lies at most one half the squared radius above its tangent at zero. |
