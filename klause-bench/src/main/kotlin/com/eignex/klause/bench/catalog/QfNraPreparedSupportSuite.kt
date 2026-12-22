package com.eignex.klause.bench.catalog

internal object QfNraPreparedSupportSuite {
    val suite = fixtureSuite(
        "smtlib-qfnra-prepared-support-v1",
        "Frozen prepared coupled-support branches",
        setOf("polynomial-real", "qfnra-prepared-support-v1"),
        "degree-2-pairs-1-sat" to Expected.Sat,
        "degree-8-pairs-1-sat" to Expected.Sat,
        "strict-alternative" to Expected.Sat,
    )
}
