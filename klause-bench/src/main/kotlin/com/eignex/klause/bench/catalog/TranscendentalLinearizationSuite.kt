package com.eignex.klause.bench.catalog

internal object TranscendentalLinearizationSuite {
    val suite: Suite = suite("smtlib-transcendental-linearization-v1", "Transcendental linearization source controls") {
        format = Format.SMTLIB
        license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
        val cases = listOf(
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
        for ((name, expected) in cases) {
            vendored(name, expected = expected, relPath = "transcendental-linearization-v1/$name.smt2",
                tags = setOf("transcendental", "transcendental-linearization-v1"))
        }
    }
}
