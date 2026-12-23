# 14. Results and evidence

[Chapter 1](01-introduction.md#what-an-answer-means) listed what must stand behind each
kind of answer. This chapter describes how that is enforced, given that a result may have
passed through presolve, a relaxation, several workers and a tolerance on its way to the
user.

## Back to the source model

Engines solve a prepared model, and users asked about another one. Before anything is
reported, a solution is carried back through every rewrite in reverse order: merged
variables are split again, eliminated ones are recomputed from the equation that
eliminated them, and auxiliary variables are dropped. The objective is translated along
with it, since presolve may have scaled or shifted it.

```mermaid
flowchart LR
    A[Engine finds a point] --> B[Undo presolve]
    B --> C{"Did the engine enforce<br/>every source constraint?"}
    C -->|yes| E[Publish]
    C -->|no| D{"Check against<br/>the source model"}
    D -->|holds| E
    D -->|violated| F[Reject the point]
    D -->|undecided| G[Publish nothing]
```

## Trust where it is earned

One could check every solution against the original model, always. Klause checks where the
engine leaves a gap and trusts it elsewhere.

Finite propagation enforces its constraints exactly. When it reaches a complete assignment
without conflict, each constraint has already been checked by the code that knows it best.
Repeating that at every leaf would cost time and could only find bugs, which is a job for
tests. The same reasoning lets a finite worker hand its solutions to the portfolio
directly.

Other points do need a check:

- starting points supplied by the caller,
- local search candidates, for the constraints local search cannot score exactly,
- real values from a floating-point LP,
- arithmetic solutions whose engine only enforced a relaxation or a private variant.

A check has three possible outcomes. A point can be accepted or rejected, or the check can
be undecided, for instance when it is interrupted or when two real numbers cannot be told
apart within the budget. Undecided counts as not accepted. A rejection concerns that point
only and says nothing about the model.

## What tolerance does to a claim

A positive tolerance is the error a solve is allowed, and a point is accepted when it
misses each constraint by no more than the slack. For the plant, a flow of
`x + y = 11.99999999` is accepted under the default slack although it is strictly below
12. Acceptance is all that the tolerance promises. A model whose only solutions lie within
the slack may be reported feasible or infeasible.

Candidate points in numerical mode are measured in floating point too. How far the point
misses each source constraint is summed in pairs of doubles that carry the rounding error
along, about twice the usual digits, and compared with the declared slack. Rounding can
decide the comparison only when a miss equals the slack in all of those digits.

Claims in numerical mode rest on the engine's own tolerance. "Infeasible" and "optimal"
are what the floating-point engine proves about the constraints as written, and Klause
reports them as such, with values printed as decimals. When the output format has room for
it, results say whether an optimum is attained or only within the declared optimality gap.

An accepted point can turn out slightly *better* than the proved optimum, since it may use
slack the proof did not have. It is still reported as optimal. An unboundedness claim needs
more: a feasible point and a direction that keeps every constraint satisfied however far
one goes, checked against the source coefficients. A tiny violation is harmless at one
point and is not harmless when multiplied forever. In numerical mode, a drift no larger
than rounding error is treated as zero in constraints over real variables. A FlatZinc
constraint over integers alone must hold exactly at every whole-number step.

## Bounds without solutions

In exact arithmetic an optimum need not exist. Minimizing `x` subject to `x > 0` has the
limit 0, and no solution reaches it. Such a result is reported as a bound together with
the statement that it is not attained, and the limit is never presented as a solution. The
same applies to a problem that is unbounded because of a curved path rather than a
straight direction: without a certificate for that shape, the claim is withheld. This
applies where an arithmetic theory or the quadratic engine solves the model. A finite
search with real variables reports only its best solution.

## Evidence that can be checked again

Trust in a claim normally rests on the engine that made it. For linear arithmetic Klause
can do better and keep a *derivation*: a record of the steps that lead from the source
constraints to the claim.

The plant's LP bound shows the idea. Take the source constraints with well-chosen
multipliers, add them up, and out comes an inequality saying that the cost is at least
19.8. Whoever has the constraints and the multipliers can repeat that addition without
running a simplex solver. The step from a relaxation to the integer problem is recorded as
a case split. One branch assumes `b = 0`, the other `b = 1`, and each has its own
derivation. If the two cover all possibilities, so does the combined claim. Rounding
steps, such as concluding `n <= 3` from `n <= 3.7` for an integer `n`, are recorded and
checked the same way.

A checker takes the original constraints from the source model, never from the derivation.
This closes the obvious loophole where a proof is correct but concerns the wrong problem.
The derivation also names its assumptions. A bound proved for one branch can be reused in
a narrower one, and it is rejected anywhere the assumptions do not hold.

Derivations are optional and live in memory. They cover certain claims in linear and
quadratic arithmetic. A complete solve also relies on propagation and clause learning that
is not recorded, so there is no exportable proof of a whole solve. When a step has no
derivation, the claim falls back to resting on its engine, and the two kinds of support
are kept apart in the result.

---

Previous: [13. The portfolio](13-portfolio.md) · [Contents](README.md) · Next: [15. Library and command line](15-library-and-cli.md)
