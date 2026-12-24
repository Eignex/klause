package com.eignex.klause.bench.catalog

internal object SourceFormatSuites {
    private const val HIGHS_REVISION = "73cac48c5340d775a477087198611862559be250"

    val all: List<Suite> = listOf(
        suite("divmod", "Integer quotient and remainder source relations") {
            format = Format.SMTLIB
            license = "internal"
            for (name in listOf("euclidean", "euclidean-linear", "wide")) {
                vendored(name, Category.CSP, Expected.Sat, relPath = "divmod/$name.smt2")
            }
            vendored("joint-conflict", Category.UNSAT, Expected.Unsat, relPath = "divmod/joint-conflict.smt2")
            vendored("truncating-xcsp3", Category.CSP, Expected.Sat,
                relPath = "divmod/truncating.xml", format = Format.XCSP3)
            workspace("truncating-minizinc", "klause-mzn-lib/test-models/klause-test-divmod.mzn", Category.OPTIMIZATION,
                Expected.Opt(-7), format = Format.MINIZINC)
        },
        suite("abs-relations", "Integer and real absolute value source relations") {
            license = "internal"
            for (name in listOf("magnitude", "aliases", "scopes", "optional", "real", "real-alias")) {
                vendoredMzn(name, Category.CSP, Expected.Sat, model = "abs-relations/$name.mzn")
            }
            for (name in listOf("distance", "boolean-scopes")) {
                vendored(name, Category.CSP, Expected.Sat, relPath = "abs-relations/$name.xml", format = Format.XCSP3)
            }
        },
        suite("scheduling-completion", "Long-horizon scheduling completion objectives") {
            license = "internal"
            vendoredMzn("unary-precedence", Category.SCHEDULING, Expected.Opt(1_015_000),
                model = "scheduling-completion/unary-precedence.mzn")
            vendored("cumulative-completion", Category.SCHEDULING, Expected.Opt(953_000),
                relPath = "scheduling-completion/cumulative-completion.xml", format = Format.XCSP3)
        },
        suite("continuous-arithmetic", "Continuous product source and grid execution controls") {
            license = "internal"
            for ((name, optimum) in listOf("square" to 1L, "product" to 0L, "chain" to 0L, "power" to 4L)) {
                vendoredMzn(name, Category.OPTIMIZATION, Expected.Opt(optimum),
                    model = "continuous-arithmetic/$name.mzn")
            }
            vendoredMzn("power-sat", Category.CSP, Expected.Sat, model = "continuous-arithmetic/power-sat.mzn")
        },
        fixtureSuite(
            "mps-linear-source-v1",
            "Exact decimal MPS source and execution controls",
            setOf("linear-source"),
            "bounded-mixed-decimal" to Expected.Sat,
            "indicator-shared-contradiction" to Expected.Unsat,
            "indicator-disabled" to Expected.Sat,
            "bounded-decimal-constant" to Expected.Sat,
            "continuous-decimal" to Expected.Sat,
            "fixed-indicator-bound-closure" to Expected.Sat,
            "wide-bounded-mixed" to Expected.Sat,
            "original-decimal-cancellation" to Expected.Sat,
            "zero-row-disabled" to Expected.Sat,
            "primal-point-min" to Expected.Sat,
            "primal-point-max" to Expected.Sat,
            "primal-point-wide" to Expected.Sat,
            format = Format.MPS,
        ),
        suite("lp-producer-v1", "Producer LP input controls") {
            format = Format.LP
            category = Category.OPTIMIZATION
            license = "MIT"
            vendored("semi-continuous", expected = Expected.Sat)
        },
        suite("mip-power-operands-v1", "MIP power operand declarations") {
            category = Category.OPTIMIZATION
            license = FIXTURE_LICENSE
            vendored("lp-integer-exponent", format = Format.LP, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/integer-exponent.lp")
            vendored("lp-integer-base", format = Format.LP, expected = Expected.Opt(1),
                relPath = "mip-power-operands-v1/integer-base.lp")
            vendored("mps-integer-exponent", format = Format.MPS, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/integer-exponent.mps")
            vendored("mps-semiinteger-exponent", format = Format.MPS, expected = Expected.Opt(1),
                relPath = "mip-power-operands-v1/semiinteger-exponent.mps")
        },
        suite("mip-decimal-power-v1", "MIP power with a wide binary64 exponent") {
            category = Category.OPTIMIZATION
            license = FIXTURE_LICENSE
            vendored("lp-decimal-power", format = Format.LP, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/decimal-power.lp")
            vendored("mps-decimal-power", format = Format.MPS, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/decimal-power.mps")
            vendored("lp-bounded-base", format = Format.LP, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/bounded-base.lp")
            vendored("mps-bounded-base", format = Format.MPS, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/bounded-base.mps")
        },
        suite("ampl-nl-complementarity-v1", "AMPL NL complementarity controls") {
            format = Format.AMPL_NL
            vendored("upper", relPath = "nl/complementarity/upper.nl", expected = Expected.Sat)
            vendored("upper-only", relPath = "nl/complementarity/upper-only.nl", expected = Expected.Sat)
            vendored("fixed", relPath = "nl/complementarity/fixed.nl", expected = Expected.Sat)
        },
        suite("ampl-nl-producer-v1", "Producer AMPL NL input controls") {
            format = Format.AMPL_NL
            license = "AMPL MP license"
            vendored("simple", category = Category.OPTIMIZATION, expected = Expected.Sat)
            vendored("unbounded", category = Category.OPTIMIZATION, expected = Expected.Sat)
            vendored("feasible", expected = Expected.Sat)
            vendored("infeasible", expected = Expected.Unsat)
            vendored("numberof", expected = Expected.Sat)
        },
        highsSuite("lp-lifecycle", "Pinned original MPS exact-claim lifecycle controls",
            listOf("afiro", "adlittle", "atwood0", "avgas"),
            reason = "Original MPS inputs at the immutable revision used by the LP basis corpus"),
        highsSuite("lp-lifecycle-heldout", "Pinned original linear MPS held-out controls",
            listOf("avgas", "blending"),
            reason = "Separate original linear MPS controls for exact-claim lifecycle qualification"),
        highsSuite("lp-lifecycle-reuse", "Pinned original mixed-integer MPS reuse control",
            listOf("egout"),
            reason = "Original mixed-integer MPS source for checked-result reuse applicability"),
        suite("source-ownership", "Bounded mixed arithmetic beside finite source constraints") {
            license = "Apache-2.0"
            for (name in listOf("mixed", "mixed-global")) {
                vendoredMzn(name, Category.CSP, Expected.Sat, model = "source-ownership/$name.mzn")
            }
        },
        fixtureSuite(
            "rewrite-structure-v1",
            "Affine Table and Element representation controls",
            setOf("presolve-structure"),
            "affine-table" to Expected.Opt(0),
            "element-cone" to Expected.Opt(2),
            format = Format.XCSP3,
            category = Category.OPTIMIZATION,
            license = "Apache-2.0",
        ),
        fixtureSuite(
            "rewrite-structure-canonical-v1",
            "Canonical XCSP3 Element rewrite control",
            setOf("presolve-structure"),
            "element-cone" to Expected.Opt(2),
            format = Format.XCSP3,
            category = Category.OPTIMIZATION,
            license = "Apache-2.0",
        ),
        suite("exact-globals", "Advertised MiniZinc global wrapper compositions") {
            license = "internal"
            for (name in listOf("bin-packing", "bin-packing-capa", "bin-packing-load", "count-variable",
                "circuit-offset", "subcircuit-offset", "symmetric-offset", "inverse-offset",
                "float-array-maximum", "float-array-minimum")) {
                for (coupling in 0..2) {
                    for (claim in 0..2) {
                        vendoredMzn("$name-$coupling-$claim", Category.OPTIMIZATION,
                            if (claim == 1) Expected.Unsat else Expected.Opt(1),
                            model = "exact-globals/$name.mzn", data = "exact-globals/$coupling-$claim.dzn")
                    }
                }
            }
        },
        fixtureSuite(
            "source-equalities-v1",
            "Exact real, mixed and wide equality blocks",
            setOf("source-equalities"),
            "real-dependent" to Expected.Sat,
            "fractional-dependent" to Expected.Sat,
            "mixed-dependent" to Expected.Sat,
            "wide-dependent" to Expected.Sat,
            "polynomial-dependent" to Expected.Sat,
            "guarded-alternative" to Expected.Sat,
            "real-inconsistent" to Expected.Unsat,
        ),
        fixtureSuite(
            "integer-aggregate-v1",
            "Thin primitive integer aggregate controls",
            setOf("integer-aggregate"),
            "finite-gap" to Expected.Unsat,
            "open-gap" to Expected.Unsat,
            "gcd-gap" to Expected.Unsat,
        ),
        fixtureSuite(
            "smtlib-quadratic-proposals-v1",
            "Quadratic active-row proposal source controls",
            setOf("quadratic-objective", "quadratic-proposals-v1"),
            "interior-1" to Expected.Opt(0),
            "coupled-interior-2" to Expected.Opt(0),
            "active-boundary-2" to Expected.Opt(0),
            "integer-interior-2" to Expected.Opt(0),
            "diagonal-16-rows-128" to Expected.Opt(0),
            "diagonal-32-rows-256" to Expected.Opt(0),
            "coupled-32-rows-256" to Expected.Opt(0),
            "diagonal-64-rows-512" to Expected.Opt(0),
            category = Category.OPTIMIZATION,
        ),
    )

    private fun highsSuite(id: String, description: String, names: List<String>, reason: String): Suite {
        val collection = ExternalCollection(
            id = "highs-$id-$HIGHS_REVISION",
            url = "https://raw.githubusercontent.com/ERGO-Code/HiGHS/$HIGHS_REVISION/check/instances",
            license = "MIT (HiGHS public MPS test inputs)",
            reason = reason,
            fetch = FetchMethod.Files(names.map { "$it.mps" }, "mps") { name, text ->
                listOf(name.removeSuffix(".mps") to text)
            },
        )
        return suite("$id-v1", description) {
            format = Format.MPS
            category = Category.OPTIMIZATION
            for (name in names) external(name, collection, "$name.mps")
        }
    }
}
