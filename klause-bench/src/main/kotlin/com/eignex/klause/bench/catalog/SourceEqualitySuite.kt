package com.eignex.klause.bench.catalog

internal object SourceEqualitySuite {
    val suite = fixtureSuite(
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
    )
}
