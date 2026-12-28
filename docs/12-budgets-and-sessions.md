# 12. Budgets and sessions

The earlier chapters describe mechanisms that could each run for a very long time. This
one covers two questions about using them: how effort is limited and shared, and how one
model can answer many questions without starting from nothing each time.

## Why time alone is not enough

A deadline is the limit users care about, and every solve can have one. It is a poor
instrument for the solver's own decisions, though. The number of steps that fit in a
second depends on the machine and on what else it is doing. If time decided when to switch
from one worker to another, the same problem could take a different course on every run,
and nobody could tell a better algorithm from a quieter machine.

So the solver mostly counts *work*. Each mechanism has a natural unit: decisions in tree
search, moves in local search, constraint visits in propagation, arithmetic in the simplex
method. Where different kinds of work compete, they are converted to a common price. The
[portfolio](13-portfolio.md), for example, measures a worker's turn in search nodes and
charges LP and propagation work at a fixed rate. A worker that does heavy linear algebra
at every node therefore gets fewer nodes per turn instead of a larger share of the
machine.

The price list only decides who runs next. It has no influence on what counts as a proof.

## One containing allowance

Solving is deeply nested. A portfolio runs a worker, the worker repairs a solution with a
subproblem, the subproblem solves LPs, and an LP needs its result certified. If every
level brought its own limits, the total would be anyone's guess.

```mermaid
flowchart TD
    A["Whole solve<br/>deadline and work limit"] --> B[Presolve]
    A --> C[Worker 1]
    A --> D[Worker 2]
    C --> E[Subproblem]
    E --> F[LP solve]
    F -.->|"charges"| E
    E -.->|"charges"| C
    C -.->|"charges"| A
```

Work is therefore charged upward to everything that contains it. A nested operation can
have a smaller limit of its own, never a larger one, and restarting, rebuilding or
resuming does not refill anything. Optional preparation and tightening — such as the number
of presolve rounds or root cut rounds — keep bounded effort caps so they hand off to
search once their share is spent. Operations that would otherwise end a solve or drop a
deduction for good — lowering, source LPs, exact certification, ray searches, primal
recovery and theory completion — draw directly from this containing work budget instead
of hitting fixed solve-ending ceilings, so a larger budget lets them run further.

One example is the search for parity equations hidden in clauses. In a model with
integer variables, many clauses may simply connect Boolean choices to integer bounds.
The first root checks for explicit parity patterns. At later scheduled roots the search
also tries to uncover conjunctions. It allows enough work to repeat the largest scan
and explore as much again, within the enclosing limits.

Some operations cannot be interrupted halfway and may overshoot. The overshoot is recorded
as a debt that later turns pay off. With several cores, all workers draw from the same
work limit. What one worker does not use is left for the others, and a limit means the same
amount of work on any number of cores.

Presolve has its own share of the budget. It could otherwise spend everything on making
the problem smaller and leave nothing for solving it. Work that is *required*, such as
building the constraints that enforce the model, is not optional just because the presolve
share ran out. It continues under the overall limit.

## Stopping is not concluding

When a limit is reached, the solver keeps everything it finished and discards everything
it had half done. A completed bound still holds. A solution that was found and checked is
still a solution. A half-finished search of a subtree says nothing at all.

The reason for stopping stays with the result, because the remedies differ. Running out of
time suggests a longer run. A numerical question that stayed undecided suggests exact
mode. An unsupported combination of constraints will not improve with either.

Inside a solve, stopping often just means pausing. Workers keep their complete state
between turns: the search tree, learned constraints, LP basis and random generator all
wait for the next one. Even preparation can pause partway, so a slow start in one worker
does not hold up the others.

## Reproducible runs

By default the solver uses the clock in a few places, for instance to make sure every kind
of worker gets a fair chance early on, and to stop presolve from taking too long.
Reproducible mode replaces those with work counts. The deadline then remains only as an
emergency stop. Two completed runs with the same model, settings and seed on the same
platform follow the same path. This applies to a single core, since the interleaving of
parallel workers is up to the operating system.

## Sessions

Many applications ask one model a series of related questions. A configurator checks each
click against the same rules, and a planner asks what happens if one machine is down. For
the plant in [chapter 1](01-introduction.md), one might ask for the best plan while pump B
is being serviced.

A session supports this with *assumptions*: temporary restrictions placed on top of an
unchanged model. They form a stack, so a caller can add one, ask, and take it back. With
`b` assumed false the plant problem is infeasible, and the session can also say *why*. It
returns a subset of the assumptions that together cause the conflict. An application can
show that subset to the user as "these choices do not fit together".

### What carries over

The value of a session lies in what survives between questions. A clause learned while `b`
was assumed false could mean one of two things: it follows from the model itself, or it
only holds because of the assumption. Learning keeps the assumption inside the learned
clause where one was used ([chapter 6](06-learning.md)), so most clauses remain valid for
every later question. The session keeps those, along with branching statistics, saved
values and the LP basis. Facts tied to a restriction that cannot be expressed that way are
dropped when the restriction goes away.

This holds for satisfaction questions asked with the same search settings. An optimization
under assumptions starts a fresh search each time.

### Streams

Asking for all solutions, for samples, or for a sequence of improving solutions produces a
stream that is consumed one item at a time. While it is open it owns the session. Changing
the assumptions in the middle of an enumeration would make the remaining answers
meaningless, so that is rejected. Results already delivered are independent and stay valid
after the session closes.

## Counting and sampling

Two questions go beyond finding a solution: how many are there, and what does a typical
one look like?

**Exact counting** explores the whole space. If a model made only of clauses falls apart
into independent parts, their counts are multiplied. It can be stopped at any time, and
then reports a lower and an upper bound. Every region is either counted or still open, and
the open regions contribute only to the upper bound.

**Approximate counting** suits spaces that are too large for that. It adds random parity
constraints that cut the space into cells of roughly equal size, counts one cell
completely and scales up. It repeats this many times and takes the median, so the answer
comes with a stated confidence. A small space is simply counted exactly. **Accurate
sampling** uses the same cells to draw solutions close to uniformly, which a plain search
would not do, since it favors whatever its heuristics like. If the sampler cannot
count the space or finds no usable cell, it stops and reports why.

Both count combinations of the discrete variables only. A real variable can take
infinitely many values, so it counts as satisfied or not for each discrete combination. A
cell also has to be searched to exhaustion before it can be used, and a cell that hit a
limit gives a lower bound at best.

Counting changes what presolve may do. Removing symmetric solutions is an excellent idea
when one solution is wanted and a wrong answer when all of them are being counted.
[Chapter 4](04-presolve.md) describes how reductions declare what they preserve.

---

Previous: [11. Nonlinear arithmetic](11-nonlinear-arithmetic.md) · [Contents](README.md) · Next: [13. The portfolio](13-portfolio.md)
