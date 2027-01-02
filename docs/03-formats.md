# 3. Input formats

Klause reads models from a Kotlin DSL, from JSON and from nine file formats. Each format
grew up in its own community and has its own idea of what a variable, a number and an
objective mean. A frontend has to preserve those ideas while turning everything into the
shared [source model](02-models.md).

Most mistakes in this area are quiet. A solver that reads `0.1` as a nearby binary
fraction, or gives an undeclared integer a range the author never wrote, will usually
return something plausible. This chapter covers where the formats differ and what Klause
does about it.

## The common contract

Reading a model happens in two steps.

```mermaid
flowchart LR
    A[Text] -->|parse| B["Syntax as written<br/>names, numbers, structure"]
    B -->|"lower, on the<br/>solve budget"| C["Source model<br/>variables, factors, objective"]
    C --> D[Presolve and routing]
    B -.->|malformed or<br/>inexpressible| E[Input error]
    C -.->|out of budget| F[UNKNOWN]
```

**Parsing** reads the file as a stream and has no deadline. It costs time in proportion to
the size of the file, and it does no solving work. **Lowering** turns syntax into
variables and factors. It can be expensive: a 64-bit multiplier in SMT-LIB becomes
thousands of small constraints. For the formats where this matters, lowering is part of
preparation and is charged to the solve budget like everything else. If the budget runs
out, the parsed document is intact and can be prepared again with a larger one. FlatZinc
and XCSP3 are already close to the factor vocabulary, and are lowered as they are read.

Two rules hold for every frontend:

- **Reject what cannot be expressed.** If an encoding cannot match what the format says a
  construct means, the file is refused with a message that names the construct. An
  approximation would produce answers to a different problem.
- **Do not choose a solver.** A frontend describes the problem. Recognizing that a group
  of pairwise disequalities is really an "all different" is useful, but it is analysis, so
  it belongs in [presolve](04-presolve.md), where every format benefits from it.

## What each format assumes

| Format | Describes | Numbers | Range when none is declared |
|---|---|---|---|
| Kotlin DSL, JSON | Any model | Exact integers, binary64 reals taken exactly | Integers must be stated; reals open |
| DIMACS, WCNF, OPB/WBO | Boolean constraints, weighted preferences | Exact integers | No integer variables |
| XCSP3 | Finite constraint programming | Exact integers | Must be stated |
| FlatZinc | Compiled MiniZinc models | Exact integers, floats within tolerance | Integers -1,000,000 to 1,000,000; floats open |
| LP | Mixed-integer programs | Within tolerance | From 0 upward |
| MPS | Mixed-integer programs | Within tolerance | Integers 0 to 1; reals from 0 upward |
| AMPL NL | Nonlinear programs | Within tolerance | Must be stated |
| SMT-LIB | Logical formulas over arithmetic | Exact rationals | Open |

The last column deserves attention. An integer column in an MPS file with no bounds at all
is a 0/1 variable by convention. Adding the seemingly harmless declaration "at least 0"
can change the optimum, because the column now has a declared range with no upper end. The
same undeclared integer in SMT-LIB is any integer at all. Klause follows each convention,
lets the caller replace the defaults, and says so in its default output when that was
done.

The number column has a similar twist. In numerical mode, MPS, LP and AMPL NL literals
become the nearest binary64 values. In exact mode they are read as the decimals that were
written, so `0.1` is one tenth.

## The Kotlin DSL

The DSL is for applications that build models in code. A schema is a class whose
properties declare variables and constraints. Compiling it gives a source model together
with typed handles, which later translate a solution back into Kotlin values. The plant
from chapter 1 appears as a schema in [chapter
15](15-library-and-cli.md#a-model-in-kotlin).

Beyond Booleans, integers and reals, a schema can declare variables that range over names
such as `"day"` and `"night"`, set variables, and optional variables that may be absent.
These are conveniences: they become Booleans with constraints tying them together, and the
handles hide that encoding from the caller. Globals, conditionals and comparisons can be
combined in one expression, and most relations can sit under an implication or a negation.

Two decisions shape the DSL. First, structure survives compilation. `x.min(y)` stays a
minimum and an array lookup stays an array selection, so search, LP and local search each
see the relation the author wrote. Second, an integer must have its range stated, and
leaving a side open is a separate, visible choice. Code has no format convention to fall
back on, and a silent default would be a guess.

Real coefficients are taken as exactly the binary64 value that the Kotlin program holds,
and there is no default tolerance. Models from the DSL are therefore solved in [exact
mode](08-numbers.md).

## JSON models

**Schema JSON** is the DSL as data. It keeps names and expressions and is meant to be
written by other programs or by hand:

```json
{"entries": {
  "a": "bool",
  "x": {"int": [0, 10]},
  "idleA": {"constraint": {"implies": [{"notRef": "a"}, {"eq": [{"ref": "x"}, 0]}]}}}}
```

This says that without pump A there is no flow. The vocabulary is that of the DSL: logic,
integer and real arithmetic, set relations, and global constraints for assignment,
scheduling, packing, routing, tables and automata. The library can generate a JSON Schema
document that lists it in full, for editors and validators. Integer expressions accept
only integer literals, so a stray `2.5` is an error and is never rounded.

Klause and its sibling library Kumulant share a small expression language, described in
the [portable expression
profile](../klause/src/jvmTest/resources/portable-expression/README.md).

## Boolean and finite formats

**DIMACS** is the simplest case: clauses over numbered Booleans, and each clause becomes a
factor. **WCNF** adds soft clauses with weights, and asks for the assignment that violates
as little weight as possible. This is an objective, but not one written as a sum over
variables.

Klause keeps the soft clauses in their original form for exact cost checks and derives what each
mechanism needs. Identical normalized soft clauses are coalesced with exact summed weights, and
proven hard pins and literal equivalences from presolve remap soft clauses and fold constants
before building search views. Local search scores violated clauses directly. A complete search
needs a linear objective, so its private view gives a soft clause an extra Boolean that means
"this one is violated" and puts the price there. A soft clause of a single literal can often carry
its cost on that literal directly. Reported costs are always recomputed from the original clauses.

**OPB** states weighted sums of Booleans, such as `3x + 2y - 5z >= 1`, with constraint
coefficients of any size. Objective coefficients must fit in 64 bits. The sum is kept as
one relation. Expanding it into clauses would lose the arithmetic that [cutting
planes](06-learning.md) work with. Products of literals are allowed and mean "all of
these". Each distinct product gets one shared Boolean. **WBO** adds soft constraints and
an optional ceiling on the total penalty, which becomes a hard constraint of its own.

**XCSP3** is rich in global constraints, and the work consists of matching each one to a
native factor: tables, automata, bin packing, circuits, scheduling and so on. Matching has
to be exact about details that vary between systems, such as whether a zero-length task
occupies its position or what an index counts from. A form that the native factor cannot
represent faithfully is rejected. Constraints that the file marks as redundant or
symmetry-breaking keep that mark as a [hint](02-models.md#hints).

## FlatZinc and MiniZinc

MiniZinc models are compiled to FlatZinc before a solver sees them. The compiler asks a
library which constraints the solver understands and rewrites the rest into simpler ones.
[Klause's library](../klause-mzn-lib/README.md) lists the ones with a native counterpart,
from linear rows and the common globals to trigonometric functions. The longer that list,
the more structure survives compilation.

Models also bring advice. Search annotations say which variables to branch on first, and
definitions say which variable is computed from which others. Klause keeps these as hints.
The default engine is free to ignore a search annotation; selecting the fixed-search
engine lets the annotation decide the branching order.

FlatZinc is where tolerance needs the most care, because a model can mix integer logic
with real arithmetic. Relations over integers and Booleans never read the tolerance. Four
real-valued cases show the choices involved.

**Strict inequalities.** The default slack is one ten-millionth. Applied to `x < y`, it
would accept `x = y`, and the word "strictly" would mean nothing. Numerical mode therefore
reads a strict inequality (including the strict side of a reified comparison or disequality)
as `x <= y - 0.000001` on the row's equilibrated scale, following MiniZinc's own convention,
and caps that row's slack at a tenth of its margin. Binary64 rounding on the closed boundary
is admitted while `x = y` stays refused even under larger tolerances, and `x < y` together
with `y <= x` remains infeasible. In exact mode a strict inequality is simply strict.

**Products.** Take `z = x * y` where another constraint sets `y` to 0.5. It is tempting to
replace the product by `z = 0.5x`. But `y` is only 0.5 to within the slack, and if `x` is
a million, that small freedom in `y` moves `z` by up to 0.1. The replacement would reject
points the model accepts, and could even make the model look infeasible. Klause keeps the
product and lets the [nonlinear machinery](11-nonlinear-arithmetic.md) handle it. Local
search may use the simplified form, because all it does is propose points that are then
checked against the original.

**Division.** A quotient `t = a / b` is kept as the product `b * t = a` with `b != 0`.
An ordinary product's residual `r` on `b * t - a` would allow an error of `r / |b|` in `t`,
which reaches ten percent when `b` sits on the strict-inequality margin near zero. Under
positive tolerance, division scales its absolute product slack by `min(1, |b|)` across source
checking, relaxation envelopes, and point repair so the tolerance applies to the quotient the
model states, while ordinary products keep their unscaled check.

**Exact mode.** Here the literals keep their binary64 values and rounding is not forgiven.
The number written `0.01` is stored slightly too large, so `r = 0.01 * 200` together with
`r <= 2` has no exact solution. That surprises people who switch to exact mode in the hope
of a better answer. It is a more literal one.

The decimals a user reads in the output are themselves a rounded version of the solution.
Under tolerance, Klause checks the printed values against the model before printing them.

## Mixed-integer formats

**LP** and **MPS** describe the same kind of model, one in readable algebra and the other
in columns. Both support integers, ranges and indicator rows that apply only when a binary
variable has a given value. Beyond that they allow sets where only one or two neighboring
variables may be nonzero, minima and maxima, piecewise-linear curves, quadratic terms and
functions such as the exponential. The two formats share one lowering. Sets, minima,
maxima and piecewise-linear curves become rows guarded by choices, while quadratic terms
and functions go to the [nonlinear machinery](11-nonlinear-arithmetic.md).

MPS has no way to write infinity, so practice settled on a magnitude: a bound of `1e20` or
more is read as no bound. In numerical mode Klause also drops constraint coefficients of
`1e-16` or less, which are below binary64 resolution next to a coefficient of one, and
rejects coefficients of `1e100` or more. The command line says how many it dropped. Exact
mode keeps every coefficient.

**What a tolerance measures.** An absolute slack of one ten-millionth means one thing for
`x + y <= 3` and something far harsher for the same row multiplied by a million. The LP
engine avoids this by rescaling rows with powers of two before it solves. The acceptance
check uses the same kind of scaling, computed once from the file's own coefficients, so
that engine and checker have the same idea of a small miss. Because the scale depends only
on the file, the verdict on a point cannot depend on how the search found it. If a point
misses a row by more than the written tolerance, but within its scaled one, the output
says so.

**AMPL NL** is a solver interchange format in which each constraint is an expression tree.
The trees are lowered into a shared graph, so a common subexpression that the file defines
once is also constrained once. Functions bring domains with them: `log(x)` needs a
positive `x`, and a quotient needs a nonzero divisor. A domain is a hard requirement with
no slack, but it applies only where the expression is actually used. In `if x > 0 then
log(x) else 0`, the logarithm imposes nothing when `x` is negative. Even the sign of a
written zero is kept, since the two-argument arctangent depends on it.

## SMT-LIB

SMT-LIB comes from program verification, where a formula is a claim about code and
rounding would defeat the purpose. Numerals are exact rationals, integers are unbounded,
and nothing is forgiven by default. A user can ask for the tolerance of the numerical
formats instead. It then applies to each constraint that the formula is broken into, as it
does to a compiled MiniZinc model, so a value that passes through several of them can be
off by the sum of their slacks. Klause supports quantifier-free formulas over Booleans,
integers, reals, fixed-width bitvectors, arrays, algebraic datatypes and uninterpreted
functions, with common extensions for one objective and for `exp`, `log`, `sin` and `cos`.

**Bitvectors become circuits.** A 32-bit word is lowered to 32 Booleans, and addition to
the same carry chain a hardware adder uses. The search then sees ordinary Boolean
structure and can learn about single bits, at the price of large encodings for
multiplication and division. Every script gets its lowered model from the incremental
session: the clauses of its Boolean structure and circuits, a linear row for every
comparison of integers or reals, and a product for every multiplication of two unknowns.
A session that searches puts large word operations off until they matter. One that only
produces a model writes every operation out, since the engines of the portfolio know
nothing of what was put off; when those clauses outgrow the eager lowering limit, the
run routes back to the incremental session instead of exhausting memory, and declines
only when session execution is disabled.
Conversions between words and integers stay exact. A word read as an integer is a weighted sum
of its bits. Turning an unbounded integer into an 8-bit word introduces a quotient `k` with
`x = word + 256k`, and neither `x` nor `k` receives an invented bound.

No row or product says what a logarithm or a sine is. Each of their results becomes a real number of
its own, and a formula beside the rows ties it to its
[function](11-nonlinear-arithmetic.md#transcendental-functions). A logarithm needs a positive argument
wherever it is evaluated, even where its value makes no difference: `(or p (> (log x) 0))` has no
model with a negative `x`. Only the branch that an `ite` or a `match` leaves out is exempt, so the
session keeps the conditions under which each logarithm is reached. An integer power with an
unknown exponent uses the same formula. Small cases such as `0 ** n` and `(- 1) ** n` are clauses,
and any other `b ** n` with a positive `n` has the size `exp(n · log |b|)` and a sign that follows
the parity of `n`. The polynomial power `x ^ n` is no function of its exponent, only a short way to
write a product, so the script has to fix its exponent. Where a session states the script, an
equality, an array element or a choice that another assertion settles can do that. A script that
leaves the exponent open is refused.

**Arrays and functions are stated for the terms that occur.** A function symbol without a
definition may be any function, as long as equal arguments give equal results. Only
finitely many applications appear in a formula, so it is enough to give each one a result
variable and to enforce that rule between them. If `f(a)` and `f(b)` occur, one clause says that
`a` and `b` differ or the two results are equal. A pair whose arguments are known to differ needs
no clause, and a function over a handful of listed values becomes a table that every application
looks its result up in. The values of a sort the script leaves open are told apart by a small
integer. A sort needs no more of them than the formula has terms of that sort, so its integers
are bounded without losing a model.

An array needs no variable of its own either, only the elements that are read from it. A read of
an array that was written at `i` gives the written value when its index equals `i`, and otherwise
passes on to the array underneath. An array with nothing underneath behaves like a function of its
index. Two arrays that differ only by writes are compared at the written indices. For any other
comparison, equal arrays have to agree at every index in play, and different ones have to differ at
some index that the encoding names. An array that holds one value everywhere also says something
about the indices nobody mentions. With more possible indices than named ones, some index is left
over, and there the two sides of an equality have to agree as well. With no more than that, as
when both entries of an array over Booleans are overwritten, all indices are named instead. For a
sort the script leaves open neither is certain, so such a comparison is refused.

**Algebraic datatypes model inductive trees.** A datatype declaration introduces mutually
distinct constructors, testers, selectors and pattern matching over well-founded, possibly
polymorphic or mutually recursive types. In live incremental sessions, datatype reasoning
runs directly on the congruence graph with on-demand clash, injectivity, collapse,
projection and acyclicity lemmas, while finite datatypes enforce their exact cardinalities
through collapse and wrong-constructor selectors behave as total uninterpreted functions.

A session that only produces a model has no search to raise those lemmas, so it numbers the values
instead. Every constructor owns a range of the numbers, as wide as the formula has terms that can
use it. `nil` takes a single number and every `cons` a higher one. The number of a list then tells
its constructor, no list has two, and a sort of three colors has three values without a word about
it. Two terms with equal numbers have equal fields. Two different lists need no reason to differ as
long as the formula leaves some field of one of them open, since that field can hold a value of its
own. Otherwise a clause says that one of the fields differs. A pair of Booleans has only four values
to give away, so there the fields are always compared. A list has a higher number than its tail,
which rules out a list that contains itself. Where several constructors or sorts refer to each
other, a height next to the number says the same.

**Partial functions are total.** SMT-LIB says that `x / 0` has *some* value, unspecified
but always the same for the same `x`. A formula claiming that `n` divided by zero is 7 is
therefore satisfiable. Klause treats the result as a function of `x` like any other, and
includes the chosen interpretation when it reports the model.

A solution of the encoding is not yet a solution of the formula. Words, arrays, datatypes and
functions are rebuilt from the private variables, and every assertion of a script that holds any of
these is evaluated on them before `sat` is reported. In a script of numbers alone, it is each
division, rounding and power that is checked. A session evaluates every active assertion and
assumption, exactly as written, on the values it rebuilt. If one of them is false, something between
the script and its search went wrong, and the answer is `unknown` instead of `sat`. An assertion
whose value a session cannot compute leaves the answer as the search gave it.

**A script is a conversation.** Files contain commands: assert this, check, push a scope,
add something, check again, pop. For quantifier-free scripts over uninterpreted functions,
linear and polynomial nonlinear arithmetic (including Euclidean division and remainder via
on-demand incremental linearization), fixed-width bitvectors, extensional arrays and algebraic
datatypes, the session keeps one persistent search state alive across checks instead of
rebuilding from scratch. Scoped assertions and named assertions are guarded by activation
Booleans, popping permanently disables a scope's guard while leaving learned clauses and
theory lemmas intact, and `get-unsat-core` and `get-unsat-assumptions` extract minimal subsets
directly from the search's assumption refutation. A script that enters unsupported territory,
such as transcendental functions or variable exponents, falls back to solving an independent
snapshot of the active assertions, with QuickXplain (Junker, 2004) for unsat cores.

**One question starts in a session.** Many files hold one question. A session settles many of
them in less time than it takes to lower the file to constraints, so it goes first and reads
the script as it was written. This opening ends with an answer, or with a pause after a small
part of the time the solve has. A model found here has been checked against the script and
needs nothing else.

If the question is still open, the script is lowered and the [portfolio](13-portfolio.md) takes
over. Lowering a large script can take longer than answering it, so the session takes turns
beside the lowering, which stops if one of them settles the question. The paused session joins
it as one of the workers, next to local search and the engines of the lowered problem, and goes
on with the clauses it has learned and the choices it had made. Until there is a solution it is
sure of a fixed part of the time, since a search that has to refute the script shows nothing
for its turns before the last one. A model it finds enters the portfolio once it is completed
to a checked solution of the constraints, and its refutation settles the question. The run ends
as soon as the session has an answer of its own, so a completion that is slow or fails costs no
answer. A script that the constraints cannot hold leaves the portfolio nothing to solve, and
the session then goes on alone.

With an objective the session looks for better models. The cost of a solution is then its cost
in the constraints, and a cost that the session proves unbeatable is the optimum once a
solution of that cost is known, whichever worker found it. The best model of the opening is the
first thing the session offers the others. When the lowered problem falls apart into
independent blocks, the clauses of the session do not divide. It goes on beside the largest
block, since what it refutes or solves holds for every block, and each other block gets a
session of its own. With an objective every block starts a new one.

**Several questions stay in one session.** A script that asks several questions or wants an
unsat core keeps one session for as long as it runs, without a portfolio beside it, and only
questions with products of variables are handed over when the session gets stuck. Streamed
input is treated the same way, since nobody knows what it will ask next. An explicit presolve
level skips the persistent session as well as the opening, and a chosen engine skips the
opening.

**An objective is a series of questions.** The session answers `minimize` and `maximize` by
asking for a model and then for a better one, with the bound on the objective as a temporary
assumption, so nothing of it constrains a later check. Each model fixes the Boolean choices,
which array indices are equal and one factor of every product. What is left is a linear program,
and it says how far the objective can move before some choice has to change. The next question
asks for that value. In `(assert (or (>= x 5) (= x 3)))` with `(minimize x)`, a model with
`x = 8` leads to 5, and asking for less than 5 leads to 3. When nothing better exists the last
model is optimal. In a portfolio another worker may already have a solution at 3. The session
then asks for less than 3 at once, and finding nothing proves that solution optimal without a
model of its own. If the linear program can improve forever the objective is unbounded, and if
it only approaches a value that no model reaches, that value is reported as an infimum or
supremum. A search that stops early reports the best model it has.

A recursive definition is an equation over every argument, more than a ground search can
hold. A check assumes the equation at the arguments the script mentions, which is enough to
refute it, and otherwise looks for a total function that satisfies the script. `sat` needs a
proof that the function obeys the equation everywhere. Each of these questions is ground and
gets a session of its own.

---

Previous: [2. Models and meaning](02-models.md) · [Contents](README.md) · Next: [4. Presolve](04-presolve.md)
