# 8. Exact and numerical arithmetic

Propagation and clause learning over Booleans and integers never round a number, and local
search does so only in the scores that rank its moves. The mechanisms in the next three
chapters do a lot of arithmetic with fractions, and there the solver has to choose between
being fast and being right to the last digit. Klause makes that choice once, before the
solve starts, and keeps to it.

## What rounding does to a solver

A double holds about 16 significant digits. That is plenty for engineering and treacherous
for logic, because a solver turns small differences into yes-or-no decisions.

Take `x = 0.1`, `y = 0.2` and `x + y = 0.3`. None of these numbers has an exact binary
representation, and in double arithmetic the sum misses 0.3 by about `5.6e-17`. A strict
comparison declares the model unsatisfiable. Now take `x >= 1` and `x <= 1 - 1e-20`. The
second bound rounds to exactly 1, so the same arithmetic finds a solution to a model that
has none.

The worst errors come where a rounded number meets an integrality argument. Suppose an
objective can only take integer values and a relaxation gives a lower bound of exactly 22.
Summing the terms in floating point may give `22.0000000001`. Rounding up to the next
integer is a standard and very useful step, and here it produces 23. The search then
discards every plan with cost 22, including the best one.

Tolerances are the usual remedy. Differing by less than a ten-millionth counts as equal,
and the bound of 22.0000000001 is lowered a little before it is rounded. This works well
in practice, and it changes what the answer means: a constraint is satisfied to within the
tolerance, and a refutation rests on a computation that was judged accurate enough.

## Two modes

Some users need the mathematical truth. A verification condition that is violated by
`1e-9` is violated. Others have measured coefficients, and an answer accurate to seven
digits an hour sooner is worth more. The source model says which kind it is through its
[feasibility tolerance](02-models.md#exact-and-approximate-meaning).

```mermaid
flowchart TD
    T{"Feasibility<br/>tolerance"}
    T -->|positive| N["Numerical mode<br/>MPS, LP, NL and FlatZinc by default"]
    T -->|zero| E["Exact mode<br/>every other format, or exact mode requested"]
    N --> NF["Floating point decides,<br/>under its tolerances"]
    E --> EF["Floating point proposes,<br/>exact arithmetic decides"]
    NF -->|cannot tell| U1["UNKNOWN"]
    EF -->|cannot tell| M["More digits, or a slower<br/>exact method"]
    M -->|budget spent| U2["UNKNOWN"]
```

**Numerical mode** accepts what the floating-point engine concludes. By default a
constraint may be missed by `1e-7`. In FlatZinc this applies only to constraints with real
variables, in MPS, LP and NL to every row. For MPS, LP and NL models, optimization also
stops at a relative gap of `1e-4` (with an absolute gap floor of `1e-7`). A solution with
real values is still checked against the source model, with the slack read on each row's
own scale, before it is reported. A claim that no solution exists, or that none is better,
rests on the engine's tolerances and carries that weight and no more.

**Exact mode** uses floating point too, but only to make suggestions. A fast simplex run
finds a likely answer, and rational arithmetic checks it. When the check fails, the solver
spends more digits. Nothing is reported on the strength of a rounded number.

### Why they never mix

It would be easy to let a numerical solve switch to exact arithmetic when it gets stuck.
Klause does not do this. In numerical mode an undecided case answers `UNKNOWN`, and the
user can run the model again in exact mode.

The reason is cost. Exact arithmetic can be slower by orders of magnitude, and its running
time is hard to predict. A fallback would make a fast solve slow at unpredictable moments,
for users who have said that they do not need the extra precision. An honest `UNKNOWN`
leaves that decision with them.

The tolerance is the error a numerical solve is allowed. It does not define a second,
larger model that every step has to preserve. A deduction that happens to be more precise
than the tolerance requires is welcome, and a model whose only solutions lie within the
slack may be reported feasible or infeasible.

Three things look like exceptions and are not:

- Boolean and integer reasoning is exact by construction in both modes. A clause is true
  or false, and an integer sum is computed without rounding. Tolerance can loosen an
  integer row in MPS, LP or NL, but it never lets an integer take a fractional value.
- Checking a finished solution against the source carries extra digits to measure how far
  a constraint is missed. The digits are floating point, and the slack is the source's.
- For linear input such as MPS, the user can ask for exact reasoning over rows that have
  first been widened by the absolute tolerance. That is an exact solve of a slightly
  larger model, and it is exact throughout.

## What exactness costs

Exact numbers grow. Adding fractions multiplies their denominators, and an elimination
that performs thousands of such steps can end with fractions of hundreds of digits. The
determinant of a 50 by 50 matrix of three-digit integers can have close to 200 digits, and
determinants of that kind are what the solution of a linear system is made of.

This growth shapes the design in three ways. Exact arithmetic is used to check, wherever
checking is cheaper than computing. Values stay in machine words as long as they fit. And
exact operations charge work according to the size of their operands, so a computation
that starts to swell runs into its [budget](12-budgets-and-sessions.md) instead of running
indefinitely. A computation that is stopped gives no partial conclusion.

## The tower of numbers

Exact arithmetic is not one representation. Each kind of number is used until a problem
needs the next.

### Machine words and big integers

Most coefficients are small integers, and a 64-bit multiplication is far cheaper than an
arbitrary-precision one. Operations that could overflow are checked or kept within a safe
range. On overflow the solver either moves to a wider representation or gives up that one
deduction. A missed deduction costs time, while a wrapped number would cost correctness.

### Rationals

Linear arithmetic never leaves the rational numbers. A linear system with rational
coefficients has a rational solution if it has any, and its optima, bounds and
infeasibility proofs are rational as well. Rational arithmetic therefore covers all of
exact linear programming, difference constraints and integer cuts.

### Algebraic numbers

Polynomials do leave the rationals. The equation `x * x = 2` has two solutions and neither
is a fraction. Klause stores such a number as a description: "the second real root of
`x^2 - 2`", together with a rational interval, such as `[1, 2]`, that contains that root
and no other.

This is enough to compute with. To compare two algebraic numbers, their intervals are
narrowed until they separate. If the numbers are equal, that would go on forever, so
equality is decided algebraically: two roots are the same number exactly when the greatest
common divisor of their polynomials has a root there as well. Sums and products come out
as roots of new polynomials. For instance, `sqrt(2) + sqrt(3)` is the largest root of
`x^4 - 10x^2 + 1`. The degree of the polynomials can grow quickly, and that growth is the
main cost of exact nonlinear reasoning.

### Transcendental values

Values such as `exp(1)`, `log(3)` or pi are not roots of any rational polynomial. Klause
keeps them as expressions. When it has to order two of them, it computes a rational
interval guaranteed to contain each value. The intervals come from standard power series,
evaluated in rational arithmetic with a proved bound on the remainder. Floating-point
library functions are not used, because their error is not guaranteed.

If the intervals separate, the order is settled. If they still overlap, Klause spends more
terms and narrows the intervals until they separate, the caller's budget ends or
intermediate sizes overflow machine addressing. Two different expressions may denote
the same number, and intervals alone can never establish that. Klause recognizes a set of
identities, such as `log(exp(x)) = x` and `sin(x)^2 + cos(x)^2 = 1`, along with algebraic
cancellation in sums and products. Outside those, a comparison can stay undecided no
matter how many digits are spent. This is the one layer where the arithmetic itself, and
not only the search, can answer "unknown".

## Where exact numbers are used

| Numbers | Used for |
|---|---|
| Checked and wide integers | Propagation, cutting planes, difference constraints, integer cuts, objective bounds |
| Rationals | [LP certification](09-linear-programming.md#checking-the-result), [linear theories](10-linear-theories.md), quadratic certificates |
| Algebraic numbers | [Polynomial reals](11-nonlinear-arithmetic.md#polynomial-reals) |
| Symbolic values and enclosures | [Transcendental functions](11-nonlinear-arithmetic.md#transcendental-functions) |

An exact solution keeps its exact values in the result. Many consumers want ordinary
floating-point numbers, so the solver also offers each value as a double: the nearest one
for fractions and nearly always for roots, and a close approximation for symbolic values.
The rounded copy is for display and further processing, and the exact value remains the
witness.

The kernels in this chapter know nothing of constraints or search. They receive numbers
and return numbers, intervals or certificates. Big integers, rationals and compact
collections come from `util`, a sibling library that is developed alongside Klause.

---

Previous: [7. Local search](07-local-search.md) · [Contents](README.md) · Next: [9. Linear programming](09-linear-programming.md)
