<p align="center">
  <a href="https://eignex.com/">
    <picture>
      <source media="(prefers-color-scheme: dark)"
        srcset="https://raw.githubusercontent.com/Eignex/.github/refs/heads/main/profile/banner-white.svg">
      <source media="(prefers-color-scheme: light)"
        srcset="https://raw.githubusercontent.com/Eignex/.github/refs/heads/main/profile/banner.svg">
      <img alt="Eignex"
        src="https://raw.githubusercontent.com/Eignex/.github/refs/heads/main/profile/banner.svg"
        style="max-width: 100%; width: 22em;">
    </picture>
  </a>
</p>

# Klause

[![License](https://img.shields.io/github/license/eignex/klause)](LICENSE)

Klause is a constraint solver for satisfaction and optimization problems over Booleans, integers and reals. Compile a model once, then solve it under different assumptions. On supported models you can also enumerate solutions, sample alternatives, check assignments, and count possibilities exactly or estimate the count with a stated confidence level.

## Install

TODO

## Model support

Boolean models can express required rules with SAT and add weighted preferences with MaxSAT. Linear optimization can mix integer decisions with continuous quantities. The SMT-LIB frontend supports quantifier-free formulas over Booleans, integers, reals, and fixed-size bitvectors.

Klause's global constraints include scheduling with variable job durations and resource demands, packing rectangles without overlap, and routing with optional stops. Weighted automata can enforce sequence rules and assign costs to valid sequences. See the [modeling vocabulary](docs/03-input-semantics.md#schema-json).

Klause reads DIMACS, WCNF, OPB/WBO, XCSP3, MPS, SMT-LIB and FlatZinc, with an integration for [MiniZinc](klause-mzn-lib/README.md). You can use the same solving API across formats because Klause converts their models to a [shared representation](docs/03-input-semantics.md).

## When to use Klause

Klause fits applications that keep a model and ask new questions as inputs change. A product configurator can check each new feature choice against the rules. A test generator can sample different valid inputs. A scheduler can replan assignments when people or equipment become unavailable.

Embed Klause as a Kotlin Multiplatform library for in-process solving, with a [modeling DSL](docs/03-input-semantics.md#schema-lowering) for defining constraints in code. The CLI solves models from files. Deploy Klause as a [Docker server](https://github.com/Eignex/eignex) when applications need to call it over HTTP.

## How Klause solves a model

Klause combines CP-SAT-style constraint search with satisfiability modulo theories (SMT), the approach used by Z3. Its finite-domain search uses lazy clause generation (LCG), following Chuffed's pioneering implementation. Propagators explain why they narrow a variable's domain. When a branch hits a conflict, Klause uses those explanations to learn a clause that rules out the conflicting combination of decisions.

In SMT, theory solvers check whether the constraints are consistent with the current search decisions. Klause uses finite-domain propagation for Boolean and bounded integer choices, and arithmetic theories for unbounded integers and reals. For example, choosing to run a job can activate both a linear budget constraint and a nonlinear energy equation. The arithmetic check considers both constraints together and can fill in missing values or report a conflict to the search. See [how theories work together](docs/17-theories.md#shared-composition-contract).

Local search changes values in a candidate assignment to reduce violations or improve the objective. It can use the same arithmetic checks to complete a candidate. On supported models, local search and backtracking can run side by side and share improving solutions while backtracking works toward a proof.

## The LP engine

Klause uses its linear programming (LP) engine across its arithmetic theories, including nonlinear ones. The linear theory can solve linear constraints directly to find values or explain a conflict. Nonlinear theories use linear relaxations to bound expressions and rule out impossible regions. They check candidate solutions against the original constraints.

Klause also uses LP relaxations for constraint propagation. These relaxations combine linear constraints with simpler forms of selected global constraints. For example, a shared equipment limit can give a lower bound on a schedule's finish time. LP bounds can narrow variable domains or rule out branches, and LP conflicts feed into clause learning. See [linear programming in Klause](docs/20-linear-programming.md).

- **Klause** combines CP-SAT-style LP propagation with Z3-style arithmetic theory checks in one search. Both roles share Klause's main LP engine, a floating-point revised simplex with Forrest-Tomlin basis updates.
- **CP-SAT** uses LP relaxations to guide integer search. Klause also uses LP to solve for real values in the original model. CP-SAT can add cuts to tighten the relaxation or drop inactive rows to keep the LP smaller, then warm-start the rebuilt LP. Klause can turn conditional rows off on backtracking and keep the matrix assembled.
- **Z3** uses an exact tableau throughout linear real arithmetic search. Klause's revised simplex can propose results in floating point even in exact mode. Klause checks those results with exact arithmetic and can switch to an exact tableau for feasibility checks.

SMT-LIB uses exact mode by default in Klause. MPS and FlatZinc default to numerical checks with small tolerances and also support exact mode. See the [LP engine documentation](docs/21-lp-engine.md#lp-certification).

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
