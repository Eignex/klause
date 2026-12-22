package com.eignex.klause.bench.catalog

internal object IntegerAggregateSuite {
    val suite = fixtureSuite(
        "integer-aggregate-v1",
        "Thin primitive integer aggregate controls",
        setOf("integer-aggregate"),
        "finite-gap" to Expected.Unsat,
        "open-gap" to Expected.Unsat,
        "gcd-gap" to Expected.Unsat,
    )
}
