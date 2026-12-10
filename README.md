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

Klause has its own linear programming (LP) engine, written in Kotlin. It uses a floating-point revised simplex with sparse LU factorization. The engine can reuse its basis as search tightens variable bounds and restores them on backtracking.

Klause builds the LP from linear constraints and selected global constraints. For example, an equipment capacity limit can give the LP a lower bound on when a schedule can finish. The LP can tighten variable bounds, rule out branches that cannot improve the best solution, and explain conflicts using the original constraints and search decisions. Propagation and search enforce the full model. See [linear programming in Klause](docs/20-linear-programming.md).

In exact mode, Klause checks LP results with exact arithmetic before using them to rule out choices or prove a result. SMT-LIB uses this mode by default. MPS and FlatZinc use numerical checks with small tolerances by default and also support exact mode. See the [LP engine documentation](docs/21-lp-engine.md#lp-certification).

Z3's linear real arithmetic solver maintains an exact simplex tableau as search asserts bounds. CP-SAT reuses simplex state and rebuilds the LP matrix when the active set of rows changes. Klause's scoped LP can leave an inactive row in place, keeping the matrix layout when it backtracks. See [Z3's arithmetic documentation](https://z3prover.github.io/papers/programmingz3.html) and the [CP-SAT LP implementation](https://github.com/google/or-tools/blob/stable/ortools/sat/linear_programming_constraint.cc#L2106-L2112).

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
