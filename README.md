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

Download a prebuilt native CLI binary (`klause-<version>-<os>-<arch>`) or JVM distribution from [GitHub Releases](https://github.com/Eignex/klause/releases). Native executables require no JVM; the JVM distribution requires JDK 25 or newer.

To build and install the CLI from source:

```sh
# Native executable (Linux x86-64/ARM64, macOS Apple Silicon) -> ~/.local/bin/klause
# Override the destination with -PinstallDir=/path
./gradlew :klause-cli:installNative
klause --help

# Fast debug native build for local iteration
./gradlew :klause-cli:installNativeDebug

# JVM distribution (requires JDK 25+)
./gradlew :klause-cli:installJvmDist
./klause-cli/build/install/klause-cli-jvm/bin/klause-cli --help
```

To register Klause with MiniZinc (using the embedded predicate library):

```sh
klause minizinc install
minizinc --solver klause model.mzn
```

To use Klause as a Kotlin Multiplatform library, add `com.eignex:klause:<version>` from Maven Central. See the [user guide](https://eignex.com/docs/klause/) for library setup and shell completions (`klause completions bash|zsh|fish`).

## Model support

Boolean models can express required rules with SAT and add weighted preferences with MaxSAT. Linear optimization can mix integer decisions with continuous quantities. The SMT-LIB frontend supports quantifier-free formulas over Booleans, integers, reals, and fixed-size bitvectors.

Klause's global constraints include scheduling with variable job durations and resource demands, packing rectangles without overlap, and routing with optional stops. Weighted automata can enforce sequence rules and assign costs to valid sequences. See the [modeling vocabulary](docs/03-input-semantics.md#schema-json).

Klause reads DIMACS, WCNF, OPB/WBO, XCSP3, MPS, LP, AMPL NL, SMT-LIB and FlatZinc, with an integration for [MiniZinc](klause-mzn-lib/README.md). You can use the same solving API across formats because Klause converts their models to a [shared representation](docs/03-input-semantics.md).

## When to use Klause

Klause fits applications that keep a model and ask new questions as inputs change. A product configurator can check each new feature choice against the rules. A test generator can sample different valid inputs. A scheduler can replan assignments when people or equipment become unavailable.

Embed Klause as a Kotlin Multiplatform library for in-process solving, with a [modeling DSL](docs/03-input-semantics.md#schema-lowering) for defining constraints in code. The CLI solves models from files. Deploy Klause as a [Docker server](https://github.com/Eignex/eignex) when applications need to call it over HTTP.

## How Klause solves a model

Klause combines CP-SAT-style constraint search with satisfiability modulo theories (SMT), the approach used by Z3. Its finite-domain search uses lazy clause generation (LCG), following Chuffed's pioneering implementation. Propagators explain why they narrow a variable's domain. When a branch hits a conflict, Klause uses those explanations to learn a clause that rules out the conflicting combination of decisions.

In SMT, theory solvers check whether the constraints are consistent with the current search decisions. Klause uses finite-domain propagation for Boolean and bounded integer choices, and arithmetic theories for unbounded integers and reals. For example, choosing to run a job can activate both a linear budget constraint and a nonlinear energy equation. The arithmetic check considers both constraints together and can fill in missing values or report a conflict to the search. See [how theories work together](docs/17-theories.md#shared-composition-contract).

Local search changes values in a candidate assignment to reduce violations or improve the objective. It can use the same arithmetic checks to complete a candidate. On supported models, local search and backtracking can run side by side and share improving solutions while backtracking works toward a proof.

## The LP engine

Klause uses the same linear programming (LP) engine in its arithmetic theories and in constraint propagation. The linear arithmetic theory can solve its constraints directly to find values or explain a conflict. Nonlinear theories use linear relaxations to bound expressions and rule out impossible regions, then check candidates against the original constraints.

During constraint propagation, Klause builds an LP relaxation from linear constraints and simpler forms of selected global constraints. A shared equipment limit, for example, can give a lower bound on a schedule's finish time. LP bounds can narrow variable domains or rule out branches, and LP conflicts feed into clause learning. See [linear programming in Klause](docs/20-linear-programming.md).

SMT-LIB uses exact mode by default in Klause. MPS and FlatZinc default to numerical checks with small tolerances and also support exact mode. See the [LP engine documentation](docs/21-lp-engine.md#lp-certification).

Klause draws heavily on CP-SAT and Z3 for its approach to arithmetic during search. The solvers differ in what they use LP for and when they use exact arithmetic.

- **Klause** combines CP-SAT-style LP propagation with Z3-style arithmetic theory checks in one search. Both roles share Klause's main LP engine, a floating-point revised simplex with Forrest-Tomlin basis updates.
- **CP-SAT** uses a heavily tuned LP relaxation to guide search over Boolean and integer decisions. Klause also uses LP to solve for continuous variables in the model itself. For example, a solution can choose which pumps to run and give their real-valued flow rates.
- **Z3** uses an exact rational tableau throughout linear real arithmetic search. Klause's revised simplex uses double-precision floating point. In exact mode, Klause checks results with exact fractions, using big integers when needed. It switches to an exact tableau when a feasibility check needs an exact solve.

## Documentation

Start with the [user guide](https://eignex.com/docs/klause/) or the [developer documentation](docs/README.md).
