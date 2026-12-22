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

Candidate points are measured with exact arithmetic even in numerical mode. The point
itself came from floating point, but how far it misses each source constraint is computed
exactly and compared with the declared slack. This does not make the solve exact. It only
means that the acceptance rule itself has no rounding error in it.

Negative claims are more delicate. "Infeasible" from a floating-point LP means infeasible
under the engine's own tolerance, and Klause reports it as such. When the output format
has room for it, results say whether an optimum is exact, within tolerance, or within the
declared optimality gap.

A few combinations are refused. An accepted point can turn out slightly *better* than the
proved optimum, since it may use slack the proof did not have. If the difference is more
than tolerance can explain, the point is reported as the best found and the optimality
claim is dropped. An unboundedness claim needs a feasible point and a direction that keeps
every constraint satisfied however far one goes, checked against the source coefficients.
A tiny violation is harmless at one point and is not harmless when multiplied forever. In
numerical mode, a drift no larger than rounding error is treated as zero.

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
