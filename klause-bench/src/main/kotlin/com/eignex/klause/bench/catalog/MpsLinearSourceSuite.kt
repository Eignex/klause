package com.eignex.klause.bench.catalog

internal object MpsLinearSourceSuite {
    val suite = fixtureSuite(
        "mps-linear-source-v1",
        "Exact decimal MPS source and execution controls",
        setOf("linear-source"),
        "bounded-mixed-decimal" to Expected.Sat,
        "indicator-shared-contradiction" to Expected.Unsat,
        "indicator-disabled" to Expected.Sat,
        "bounded-decimal-constant" to Expected.Sat,
        "continuous-decimal" to Expected.Sat,
        "fixed-indicator-bound-closure" to Expected.Sat,
        "wide-bounded-mixed" to Expected.Sat,
        "original-decimal-cancellation" to Expected.Sat,
        "zero-row-disabled" to Expected.Sat,
        "primal-point-min" to Expected.Sat,
        "primal-point-max" to Expected.Sat,
        "primal-point-wide" to Expected.Sat,
        format = Format.MPS,
    )
}
