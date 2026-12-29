# 2. Models and meaning

Every solve starts from a source model: a set of variables, the constraints over them, an
optional objective, and the rules for reading its numbers. This chapter covers what the
model promises and how several solving mechanisms can share it.

## Variables and factors

Variables are Boolean, integer or real. An integer has a lower and an upper bound, either
of which may be missing, or an explicit set of allowed values.

Constraints are called *factors*. A factor states a relation between variables, such as a
clause, a linear inequality, a product, "all these are different" or "these tasks never
exceed the capacity". The vocabulary is deliberately rich. "All different" over ten
variables could be written as 45 pairwise disequalities, but then every mechanism would
have to rediscover that they belong together. With the relation intact, propagation can
reason about it as a matching problem, the LP can derive cuts from it, and local search
can swap two values without ever breaking it.

A model never changes while it is being solved. Every rewrite produces a new model with an
explicit mapping back to the old one. Workers can therefore share a model freely, and
anything derived from it stays valid for as long as the model exists.

For example, a file can declare five Booleans and constrain only the first and fifth.
The solver gives those two variables adjacent columns and keeps their original numbers
for assumptions and answers. Each solution represents eight assignments to the five
Booleans. Pinning the third Boolean leaves four. Counting multiplies by that factor,
and enumeration supplies the missing values as each assignment is requested.

## One relation, several views

Each mechanism builds its own view of a factor.

```mermaid
flowchart LR
    F["Factor<br/>e.g. result = a * b"]
    F --> P["Propagation<br/>narrow the domains"]
    F --> L["Local search<br/>score how badly it is violated"]
    F --> R["Relaxation<br/>linear inequalities it implies"]
    F --> E["Theory encoding<br/>the same relation as arithmetic"]
    P -.->|may enforce| X[Complete solution]
    E -.->|may enforce| X
    L -.->|guides, checks if exact| X
    R -.->|guides only| X
```

These views have different strength. Propagation and encodings can *enforce* a factor:
when they accept a complete assignment, the relation holds. A relaxation cannot. The
linear relaxation of `result = a * b` admits points where the product is wrong. A score
says how far off an assignment is. Where the score is exact, zero does show that the
assignment is valid, but no score can show that a solution does not exist.

Preparation therefore gives every variable and every factor exactly one primary owner that
can enforce it. Other mechanisms may take part as well, and usually do. If no available
mechanism can enforce some factor, Klause claims no proof for the model. A numerical solve
declines it. An exact solve may still look for a solution heuristically, and checks what
it finds.

What is available depends on the relation:

| Relations | Finite propagation | Linear theory | Polynomial theory |
|---|---|---|---|
| Clauses, cardinalities, weighted Boolean sums | yes | yes | yes |
| Linear rows, all-different, ordering chains | integers and Booleans | yes | yes |
| Absolute value, minimum, maximum, array selection | integers | yes | yes |
| Integer division and remainder | yes | when the divisor is fixed | yes |
| Products and powers | integers | some, when the integer factor or base is fixed | yes |
| XOR and reified cardinality | yes | no | no |
| Scheduling, packing, routing, tables, automata, counting | yes | no | no |

The last two rows are Boolean and combinatorial by nature and stay with finite
propagation, even in a model that also has real arithmetic. A plant model can combine a
scheduling constraint with a nonlinear energy equation, and each goes to the mechanism
that understands it.

## Finite and open integers

An integer is *finite* when both its bounds are known and *open* otherwise. The difference
matters more than it may seem, because constraint propagation works by shrinking domains.
An open integer has no domain to shrink.

A common shortcut is to give open integers some huge range. Klause does not, for two
reasons. A solution could lie outside the range, so "unsatisfiable" would really mean
"unsatisfiable within a range nobody asked for". The large range also hurts propagation,
which can end up creeping through billions of values one step at a time.

Instead, preparation first tries to *prove* bounds from the constraints. If `n >= 0` and
`3n + 5m <= 100` with `m >= 0`, then `n` is at most 33, and it can join the finite search
as if it had been declared that way. What cannot be bounded stays open and goes to a
mechanism that reasons about rows instead of domains: an arithmetic theory in exact mode,
or branch-and-bound over floating-point LPs in numerical mode.

## Exact and approximate meaning

Files do not all mean the same thing by a number. In SMT-LIB, `0.1` is one tenth. In a
typical optimization model it is a measurement, and nobody minds if a constraint is missed
by a ten-millionth. The model records which reading applies: how literals are read, what
undeclared bounds default to, and how much slack is acceptable. Each format has its own
defaults, which the caller can override before the model is built, where the format allows
it.

**Feasibility tolerance** says how far a real constraint may be missed. It has an absolute
part and a part relative to the magnitude of the row. Zero means exact. Tolerance never
extends to integrality or logic: an integer is an integer, and a clause is true or false.

**Optimality tolerance** says when optimization may stop. With incumbent value `z` and
proved bound `b`, the search is done once

```text
|z - b| <= max(absolute, relative * |z|)
```

The feasibility tolerance also selects the arithmetic for the whole solve.

| | Exact mode | Numerical mode |
|---|---|---|
| Chosen by | Zero tolerance, or exact mode requested | Positive tolerance |
| Default for | SMT-LIB, the Kotlin DSL and the discrete formats | MPS, LP, NL and FlatZinc |
| Decisions rest on | Rational and algebraic arithmetic | Floating point under its tolerances |
| When precision runs out | More digits, within the budget | `UNKNOWN` |

Results carry the interpretation they were produced under, and the command line's default
output states any overridden bounds or tolerances.

## Objectives

An objective is usually a linear expression over the variables. That is the form engines
can use best: they can bound it, propagate it and derive cuts from it. Quadratic
objectives are supported directly as well, through exact quadratic reasoning in exact mode
and box-based branch-and-bound in numerical mode.

A caller can also supply an arbitrary scoring function. Klause then has only the values it
gets by asking. It can search for better scores and prove constraints infeasible, but it
cannot reason about scores it has not seen. The techniques that need an algebraic
objective step aside.

## Hints

Models often carry more than constraints. MiniZinc says which variable a constraint
defines, which constraints are redundant and which exist only to break symmetry. These are
kept as hints. Local search uses them to compute defined variables instead of searching
for them, and gives redundant constraints less weight. Presolve avoids adding symmetry
breaking on top of a model that already has its own.

A hint never replaces a constraint. If one is wrong, the solve may be slower, but the
answer stays correct.

---

Previous: [1. Introduction](01-introduction.md) · [Contents](README.md) · Next: [3. Input formats](03-formats.md)
