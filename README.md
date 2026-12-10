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

Klause is an embeddable constraint solver written in Kotlin Multiplatform. It solves satisfaction and optimization problems over Booleans, integers and reals. Compile a model once, then solve it under different assumptions. On supported models you can also enumerate solutions, sample alternatives, check assignments, and count possibilities exactly or estimate the count with a stated confidence level.

Use Klause through the [modeling DSL](docs/03-input-semantics.md#schema-lowering), run it as a CLI, or deploy it as a [Docker server](https://github.com/Eignex/eignex).

## Install

TODO

## Model support

Boolean models can express required rules with SAT and add weighted preferences with MaxSAT. For constraint programming, Klause provides built-in constraints for distinct assignments, tables of allowed combinations, and shared resource limits. Linear optimization can mix integer decisions with continuous quantities. The SMT-LIB frontend supports quantifier-free formulas over Booleans, integers, reals, and fixed-size bitvectors.

Klause reads DIMACS, WCNF, OPB/WBO, XCSP3, MPS, SMT-LIB and FlatZinc, with an integration for [MiniZinc](klause-mzn-lib/README.md). You can use the same solving API across formats because Klause converts their models to a [shared representation](docs/03-input-semantics.md).

## When to use Klause

Klause fits applications that keep a model and ask new questions as inputs change. A product configurator can check each new feature choice against the rules. A test generator can sample different valid inputs. A scheduler can replan assignments when people or equipment become unavailable.

## How Klause solves a model

Klause uses lazy clause generation (LCG) for finite-domain search, as in Chuffed. Propagators explain why they narrow a variable's domain. When a branch hits a conflict, Klause uses those explanations to learn a clause that rules out the conflicting combination of decisions.

Arithmetic theories work under the same search decisions. Finite-domain constraints narrow Boolean and bounded integer choices, while arithmetic components handle open-ended integers and reals. For example, choosing to run a job can activate both a linear budget constraint and a nonlinear energy equation. The arithmetic check considers both constraints together and can fill in missing values or report a conflict to the search. See [how theories work together](docs/17-theories.md#shared-composition-contract).

Local search changes values in a candidate assignment to reduce violations or improve the objective. It can use the same arithmetic checks to complete a candidate. On supported models, local search and backtracking can run side by side and share improving solutions while backtracking works toward a proof.

## The LP engine

Klause uses linear programming (LP) to guide search and to solve for real variables in the original model. To guide search, it runs an LP relaxation alongside constraint propagation, as CP-SAT does for integer models. The relaxation combines linear constraints with simpler forms of selected global constraints. For example, a shared equipment limit can give a lower bound on a schedule's finish time. LP bounds can narrow variable domains or rule out branches, and LP conflicts feed into clause learning. See [linear programming in Klause](docs/20-linear-programming.md).

Klause and CP-SAT both update LP bounds in place and reuse simplex state. Klause can turn a conditional row off on backtracking by relaxing its bounds in place. That keeps the matrix assembled and can preserve the sparse LU factors across compatible bound changes. CP-SAT's constraint manager can add cuts to tighten the relaxation and drop inactive rows to keep it smaller. When the selection of rows changes, CP-SAT rebuilds the matrix and warm-starts the solve from its saved basis.

Klause can use floating-point simplex pivots to find a result and exact arithmetic to check it. In exact mode, for example, a proposed bound can rule out a branch once it passes an exact check against the model. Z3's linear real arithmetic solver uses exact arithmetic during the solve itself, updating an exact tableau at every pivot.

SMT-LIB uses exact mode by default in Klause. MPS and FlatZinc default to numerical checks with small tolerances and also support exact mode. See the [LP engine documentation](docs/21-lp-engine.md#lp-certification).

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
