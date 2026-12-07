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

Use the [Kotlin DSL](docs/03-input-semantics.md#schema-lowering), run the CLI on the JVM or as a native executable, or run Klause as a Docker server through [Eignex/eignex](https://github.com/Eignex/eignex).

## Build

With JDK 25 or newer, build the JVM CLI and try a configuration where portable mode (`1`) is enabled and requires a battery (`2`).

```sh
./gradlew :klause-cli:installJvmDist
printf 'p cnf 2 2\n1 0\n-1 2 0\n' > config.cnf
klause-cli/build/install/klause-cli-jvm/bin/klause-cli config.cnf
```

The solver prints `s SATISFIABLE` and the assignment `v 1 2 0`.

## Model support

Klause covers SAT and MaxSAT, constraint programming, mixed-integer linear programming, and SMT arithmetic. It reads DIMACS, WCNF, OPB/WBO, XCSP3, MPS, SMT-LIB and FlatZinc, with an integration for [MiniZinc](klause-mzn-lib/README.md). The library can save and load its [problem representation as JSON](docs/03-input-semantics.md#problem-json).

Klause's [simplex engine](docs/21-lp-engine.md) uses floating-point arithmetic for speed. In exact mode it checks LP results in rational arithmetic before using them to prune or prove a claim. MPS and FlatZinc use feasibility tolerances by default. Pass `--exact` to require exact checks.

Nonlinear integer and transcendental arithmetic can return `unknown`, and Klause cannot export proof files. See [SMT-LIB coverage](docs/05-arithmetic-formats.md#supported-models) for the supported language.

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
