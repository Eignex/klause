package com.eignex.klause.bench.catalog

internal object NonlinearIntegerImageSuite {
    val suite = fixtureSuite(
        "smtlib-nonlinear-integer-images-v1",
        "Compositional integer residue image controls",
        setOf("nonlinear-integer", "nonlinear-integer-images-v1"),
        "powers-seven" to Expected.Unsat,
        "powers-three" to Expected.Sat,
        "powers-four" to Expected.Sat,
    )
}
