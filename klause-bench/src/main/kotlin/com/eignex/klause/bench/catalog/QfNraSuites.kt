package com.eignex.klause.bench.catalog

internal object QfNraSuites {
    val all: List<Suite> = listOf(
        fixtureSuite(
            "smtlib-qfnra-core-v1",
            "Frozen polynomial real core",
            setOf("polynomial-real", "qfnra-core-v1"),
            "algebraic/cubic-positive" to Expected.Sat,
            "algebraic/irrational-positive-section" to Expected.Sat,
            "algebraic/irrational-shared-embedding" to Expected.Unsat,
            "algebraic/irrational-tower" to Expected.Sat,
            "algebraic/quartic-no-real-root" to Expected.Unsat,
            "boolean/equivalence-unsat" to Expected.Unsat,
            "boolean/negated-equality" to Expected.Sat,
            "boolean/nontrivial-boolean-alternative" to Expected.Sat,
            "boolean/xor-sat" to Expected.Sat,
            "constants/constant-unsat" to Expected.Unsat,
            "constants/zero-sat" to Expected.Sat,
            "degeneracy/degree-drop" to Expected.Sat,
            "degeneracy/equal-degree-common-root" to Expected.Sat,
            "degeneracy/irrational-degree-drop" to Expected.Sat,
            "degeneracy/nonzero-leading-zero-discriminant" to Expected.Sat,
            "degeneracy/positive-dimensional-nullification" to Expected.Sat,
            "degeneracy/repeated-section" to Expected.Sat,
            "degeneracy/shared-section" to Expected.Sat,
            "degeneracy/zero-specialization" to Expected.Sat,
            "degeneracy/zero-specialization-contradiction" to Expected.Unsat,
            "exact/huge-decimal-sat" to Expected.Sat,
            "exact/huge-decimal-unsat" to Expected.Unsat,
            "exact/wide-exact-rational" to Expected.Sat,
            "multivariate/elimination-contradiction" to Expected.Unsat,
            "multivariate/lower-dimensional-intersection" to Expected.Sat,
            "multivariate/singular-repeated-curve" to Expected.Sat,
            "strict/irrational-boundary-unsat" to Expected.Unsat,
            "strict/strict-between-roots" to Expected.Sat,
            "strict/strict-root-contradiction" to Expected.Unsat,
            "strict/strict-shared-boundary" to Expected.Unsat,
            "syntax/assumption-unsat" to Expected.Unsat,
            "syntax/chained-comparison-unsat" to Expected.Unsat,
            "syntax/constant-division-sat" to Expected.Sat,
            "syntax/lexical-define-fun" to Expected.Sat,
            "syntax/parallel-let-sat" to Expected.Sat,
            "syntax/power-sat" to Expected.Sat,
            "syntax/real-ite-sat" to Expected.Sat,
            directory = "qfnra-v1/core",
        ),
        fixtureSuite(
            "smtlib-qfnra-holdout-v1",
            "Frozen polynomial real holdout",
            setOf("polynomial-real", "qfnra-holdout-v1"),
            "boolean/branch-3-sat" to Expected.Sat,
            "boolean/branch-3-unsat" to Expected.Unsat,
            "boolean/branch-5-sat" to Expected.Sat,
            "boolean/branch-5-unsat" to Expected.Unsat,
            "boolean/branch-7-sat" to Expected.Sat,
            "boolean/branch-7-unsat" to Expected.Unsat,
            "circle/intersection-3-sat" to Expected.Sat,
            "circle/intersection-5-sat" to Expected.Sat,
            "circle/intersection-7-sat" to Expected.Sat,
            "circle/outside-3-unsat" to Expected.Unsat,
            "circle/outside-5-unsat" to Expected.Unsat,
            "circle/outside-7-unsat" to Expected.Unsat,
            "singular/nullified-3-sat" to Expected.Sat,
            "singular/nullified-3-unsat" to Expected.Unsat,
            "singular/nullified-5-sat" to Expected.Sat,
            "singular/nullified-5-unsat" to Expected.Unsat,
            "singular/nullified-7-sat" to Expected.Sat,
            "singular/nullified-7-unsat" to Expected.Unsat,
            "tower/tower-3-sat" to Expected.Sat,
            "tower/tower-3-unsat" to Expected.Unsat,
            "tower/tower-5-sat" to Expected.Sat,
            "tower/tower-5-unsat" to Expected.Unsat,
            "tower/tower-7-sat" to Expected.Sat,
            "tower/tower-7-unsat" to Expected.Unsat,
            directory = "qfnra-v1/holdout",
        ),
        suite("smtlib-qfnra-extensions-v1", "Explicit nonpolynomial, mixed-sort and session controls") {
            format = Format.SMTLIB
            license = FIXTURE_LICENSE
            vendored(
                "division/symbolic-divisor", expected = Expected.Unknown,
                relPath = "qfnra-v1/extensions/division/symbolic-divisor.smt2",
                tags = setOf("division-by-variable", "qfnra-extensions-v1"),
            )
            vendored(
                "mixed/integer-real", expected = Expected.Unknown,
                relPath = "qfnra-v1/extensions/mixed/integer-real.smt2",
                tags = setOf("mixed-integer", "qfnra-extensions-v1"),
            )
            vendored(
                "nonpolynomial/negative-power", expected = Expected.Unknown,
                relPath = "qfnra-v1/extensions/nonpolynomial/negative-power.smt2",
                tags = setOf("negative-power", "qfnra-extensions-v1"),
            )
            vendored(
                "nonpolynomial/transcendental", expected = Expected.Unknown,
                relPath = "qfnra-v1/extensions/nonpolynomial/transcendental.smt2",
                tags = setOf("transcendental", "qfnra-extensions-v1"),
            )
            vendored(
                "session/multiple-queries", expected = Expected.Unknown,
                relPath = "qfnra-v1/extensions/session/multiple-queries.smt2",
                tags = setOf("multiple-queries", "qfnra-extensions-v1"),
            )
        },
    )
}
