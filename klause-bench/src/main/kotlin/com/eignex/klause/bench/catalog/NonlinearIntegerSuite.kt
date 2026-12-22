package com.eignex.klause.bench.catalog

internal object NonlinearIntegerSuite {
    val suite = fixtureSuite(
        "smtlib-nonlinear-integer-v1",
        "Polynomial integer and mixed source regressions",
        setOf("nonlinear-integer"),
        "bounded-product-sat" to Expected.Sat,
        "bounded-product-unsat" to Expected.Unsat,
        "bounded-power-chain" to Expected.Sat,
        "product-divmod" to Expected.Sat,
        "mixed-finite-product" to Expected.Sat,
        "mixed-product-power" to Expected.Sat,
        "boolean-product-conditional" to Expected.Sat,
        "lexical-integer-helper" to Expected.Sat,
        "wide-integer-square" to Expected.Sat,
        "overflow-cancellation" to Expected.Sat,
        "open-integer-product" to Expected.Sat,
        "open-no-integer-root" to Expected.Unsat,
        "whole-real-refutation" to Expected.Unsat,
        "square-bound-sat" to Expected.Sat,
        "square-bound-unsat" to Expected.Unsat,
        "square-band-sat" to Expected.Sat,
    )
}
