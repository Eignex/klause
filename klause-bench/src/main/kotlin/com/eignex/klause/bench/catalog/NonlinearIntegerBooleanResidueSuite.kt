package com.eignex.klause.bench.catalog

internal object NonlinearIntegerBooleanResidueSuite {
    val suite = fixtureSuite(
        "smtlib-nonlinear-integer-boolean-residues-v1",
        "Boolean integer residue consumption controls",
        setOf("nonlinear-integer", "nonlinear-integer-boolean-residues-v1"),
        "covered-unsat" to Expected.Unsat,
        "negated-support-sat" to Expected.Sat,
    )
}
