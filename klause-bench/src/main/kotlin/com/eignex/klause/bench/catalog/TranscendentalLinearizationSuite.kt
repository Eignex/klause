package com.eignex.klause.bench.catalog

internal object TranscendentalLinearizationSuite {
    val suite = fixtureSuite(
        "smtlib-transcendental-linearization-v1",
        "Transcendental linearization source controls",
        setOf("transcendental", "transcendental-linearization-v1"),
        "algebraic-function-input" to Expected.Sat,
        "bounded-integer-gap" to Expected.Unsat,
        "cosine-coupled-argument" to Expected.Unsat,
        "exp-inverse-witness" to Expected.Sat,
        "exp-support" to Expected.Unsat,
        "inactive-log" to Expected.Sat,
        "log-guard-support" to Expected.Unsat,
        "sine-cosine-witness" to Expected.Sat,
        "sine-window-conflict" to Expected.Unsat,
    )
}
