package com.eignex.klause.bench.catalog

internal object TranscendentalConfirmationSuite {
    val suite = fixtureSuite(
        "smtlib-transcendental-confirmation-v1",
        "Transcendental confirmation sources",
        setOf("transcendental", "transcendental-confirmation-v1"),
        "algebraic-inverse-loop" to Expected.Sat,
        "complementary-phases" to Expected.Unsat,
        "guarded-mixture-conflict" to Expected.Unsat,
        "integer-exponential-gap" to Expected.Unsat,
        "integer-log-sum" to Expected.Sat,
        "inverse-loop-gap" to Expected.Unsat,
        "selected-temperature" to Expected.Sat,
        "shifted-oscillator" to Expected.Sat,
    )
}
