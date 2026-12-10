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

A single Klause model can choose which jobs to run, keep shared equipment within capacity, and minimize costs that vary with run time. On supported models, one search can look for good solutions while another works to prove that a solution is optimal.

## The LP engine

Klause has its own linear programming (LP) engine, written in Kotlin. It can reuse earlier calculations as the search progresses, helping it spot dead ends and skip choices that cannot improve on the best solution so far.

For formats such as SMT-LIB, Klause checks LP results with exact arithmetic before using them to rule out choices or prove a result. MPS and FlatZinc use numerical checks with small tolerances by default. Pass `--exact` to require [exact checks](docs/21-lp-engine.md#lp-certification).

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
