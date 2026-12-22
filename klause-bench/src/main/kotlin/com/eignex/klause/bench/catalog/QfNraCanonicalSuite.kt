package com.eignex.klause.bench.catalog

internal object QfNraCanonicalSuite {
    val suite = fixtureSuite(
        "smtlib-qfnra-source-canonical-v1",
        "Canonical negative constants in polynomial-real sources",
        setOf("polynomial-real", "qfnra-source-canonical-v1"),
        "degeneracy/degree-drop" to Expected.Sat,
        "degeneracy/equal-degree-common-root" to Expected.Sat,
    )
}
