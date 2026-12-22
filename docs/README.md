# How Klause works

This book explains the architecture of Klause and the choices behind it. It is written to
be read without the code open. Implementation details live next to the code, and the user
guide is at [eignex.com/docs/klause](https://eignex.com/docs/klause/).

Read it front to back the first time. Each chapter builds on the ones before it, and the
two-pump example from the introduction returns in many of them.

**Foundations**

1. [Introduction](01-introduction.md): the path of a solve, what answers mean and the
   principles behind the design.
2. [Models and meaning](02-models.md): how one model serves many solving methods, and what
   exact and approximate mean.
3. [Input formats](03-formats.md): what each source language brings along and how it is
   preserved.
4. [Presolve](04-presolve.md): making the problem smaller without changing the question.

**Searching**

5. [Search and propagation](05-search.md): deciding, deducing and backtracking.
6. [Learning](06-learning.md): turning dead ends into new constraints.
7. [Local search](07-local-search.md): repairing and improving complete assignments.

**Arithmetic**

8. [Exact and numerical arithmetic](08-numbers.md): two ways to compute, and why a solve
   never mixes them.
9. [Linear programming](09-linear-programming.md): relaxations, bounds and certificates.
10. [Theories and linear arithmetic](10-linear-theories.md): open integers and reals
   inside the search.
11. [Nonlinear arithmetic](11-nonlinear-arithmetic.md): products, polynomials and
   transcendental functions.

**Putting it together**

12. [Budgets and sessions](12-budgets-and-sessions.md): limiting effort and asking one
   model many questions.
13. [The portfolio](13-portfolio.md): different strategies cooperating on one problem.
14. [Results and evidence](14-results.md): what stands behind a claim.
15. [Library and command line](15-library-and-cli.md): using Klause.
