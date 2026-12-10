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

Use Klause through the [Kotlin DSL](docs/03-input-semantics.md#schema-lowering), run it as a CLI, or deploy it as a [Docker server](https://github.com/Eignex/eignex).

## Install

TODO

## Model support

Boolean models can express required rules with SAT and add weighted preferences with MaxSAT. For constraint programming, Klause provides built-in constraints for distinct assignments, tables of allowed combinations, and shared resource limits. Linear optimization can mix integer decisions with continuous quantities. The SMT-LIB frontend supports quantifier-free formulas over Booleans, integers, reals, and fixed-size bitvectors.

Klause reads DIMACS, WCNF, OPB/WBO, XCSP3, MPS, SMT-LIB and FlatZinc, with an integration for [MiniZinc](klause-mzn-lib/README.md). You can use the same solving API across formats because Klause converts their models to a [shared representation](docs/03-input-semantics.md).

## When to use Klause

Klause fits applications that keep a model and ask new questions as inputs change. A product configurator can check each new feature choice against the rules. A test generator can sample different valid inputs. A scheduler can replan assignments when people or equipment become unavailable.

On supported optimization models, Klause can run searches side by side. One can look for a usable solution while another works to prove which solution is best.

## The LP engine

Klause uses linear programming (LP) to narrow the search. It builds a relaxation from linear constraints and selected global constraints. For example, a shared equipment limit can give the LP a lower bound on a schedule's finish time. The LP can tighten variable bounds, show that a branch cannot beat the best solution, and explain conflicts using the original constraints and current decisions. See [linear programming in Klause](docs/20-linear-programming.md).

Klause's revised simplex is written in Kotlin. It can reuse its sparse LU factorization as search tightens bounds or backtracks. The engine can also deactivate rows in place to preserve the LP's layout. CP-SAT carries simplex state forward when it rebuilds the LP matrix after a change to the active rows. See the [CP-SAT LP implementation](https://github.com/google/or-tools/blob/stable/ortools/sat/linear_programming_constraint.cc#L2106-L2112).

Klause runs simplex in floating point. In exact mode, it checks the results with exact arithmetic before using them to rule out choices or prove a result. Z3's linear real arithmetic solver performs the simplex steps directly in an exact tableau. See [Z3's arithmetic documentation](https://z3prover.github.io/papers/programmingz3.html).

SMT-LIB uses exact mode by default in Klause. MPS and FlatZinc default to numerical checks with small tolerances and also support exact mode. See the [LP engine documentation](docs/21-lp-engine.md#lp-certification).

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
