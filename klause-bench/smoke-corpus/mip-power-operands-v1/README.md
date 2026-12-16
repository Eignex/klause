# MIP power operands

Self-authored Eignex fixtures, Apache-2.0. `integer-exponent` maximizes `x^degree` in both formats
with `x` fixed to −2 and `1.5 ≤ degree ≤ 2.5`. The integer declaration
admits only 2 under exact and default numerical feasibility. The exact
optimum is 4. Under positive absolute tolerance, the real base can move.
`integer-base` leaves the exponent variable and fixes the integer base to 1.

`semiinteger-exponent` has an active interval `[1.25, 1.75]` with no integer.
Its inactive value is zero and the objective is 1 under both default numerical
and exact feasibility.

`decimal-power` binds the reported result of `x^0.1` near its value at 2 in
both formats. The exponent is the binary64 value of the written decimal.
`bounded-base` keeps the same result and lets the base vary over `[1.5, 2.5]`.
