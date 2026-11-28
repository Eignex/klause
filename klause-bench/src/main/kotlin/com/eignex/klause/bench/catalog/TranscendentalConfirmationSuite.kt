package com.eignex.klause.bench.catalog

internal object TranscendentalConfirmationSuite {
    val suite: Suite = suite("smtlib-transcendental-confirmation-v1", "Transcendental confirmation sources") {
        format = Format.SMTLIB
        license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
        val cases = listOf(
            "algebraic-inverse-loop" to Expected.Sat,
            "complementary-phases" to Expected.Unsat,
            "guarded-mixture-conflict" to Expected.Unsat,
            "integer-exponential-gap" to Expected.Unsat,
            "integer-log-sum" to Expected.Sat,
            "inverse-loop-gap" to Expected.Unsat,
            "selected-temperature" to Expected.Sat,
            "shifted-oscillator" to Expected.Sat,
        )
        for ((name, expected) in cases) {
            vendored(name, expected = expected, relPath = "transcendental-confirmation-v1/$name.smt2",
                tags = setOf("transcendental", "transcendental-confirmation-v1"))
        }
    }
}
