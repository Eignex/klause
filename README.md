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

For example, pin a feature in a product configurator and ask whether the remaining options still fit. Change the pin to explore another configuration, or sample valid combinations for tests.

Use Klause through the [Kotlin DSL](docs/03-input-semantics.md#schema-lowering), run it as a CLI, or deploy it as a [Docker server](https://github.com/Eignex/eignex).

## Install

TODO

## Model support

Klause covers SAT and MaxSAT, constraint programming, mixed-integer linear programming, and SMT arithmetic. It reads DIMACS, WCNF, OPB/WBO, XCSP3, MPS, SMT-LIB and FlatZinc, with an integration for [MiniZinc](klause-mzn-lib/README.md). You can use the same solving API across formats because Klause converts their models to a [shared representation](docs/03-input-semantics.md).

## What makes Klause different

Klause can combine global constraints, Boolean rules, and integer and real arithmetic in one model. A schedule can enforce a shared resource limit, choose which jobs to run, and optimize a real-valued cost. For supported models, local search and complete search can run together in a portfolio, so one worker can find good solutions while another works to prove optimality.

Klause runs its own floating-point simplex inside search and can reuse the LP basis as bounds change. In exact mode it checks LP results in rational arithmetic before using them to prune search or support a proof. MPS and FlatZinc use feasibility tolerances by default. Pass `--exact` to require [rational certification](docs/21-lp-engine.md#lp-certification).

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
