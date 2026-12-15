package com.eignex.klause.bench.catalog

internal object SourceFormatSuites {
    val all = listOf(
        suite("lp-producer-v1", "Producer LP input controls") {
            format = Format.LP
            category = Category.OPTIMIZATION
            license = "MIT"
            vendored("semi-continuous", expected = Expected.Sat)
        },
        suite("ampl-nl-complementarity-v1", "AMPL NL complementarity controls") {
            format = Format.AMPL_NL
            vendored("upper", relPath = "nl/complementarity/upper.nl", expected = Expected.Sat)
            vendored("upper-only", relPath = "nl/complementarity/upper-only.nl", expected = Expected.Sat)
            vendored("fixed", relPath = "nl/complementarity/fixed.nl", expected = Expected.Sat)
        },
        suite("ampl-nl-producer-v1", "Producer AMPL NL input controls") {
            format = Format.AMPL_NL
            license = "AMPL MP license"
            vendored("simple", category = Category.OPTIMIZATION, expected = Expected.Sat)
            vendored("unbounded", category = Category.OPTIMIZATION, expected = Expected.Sat)
            vendored("feasible", expected = Expected.Sat)
            vendored("infeasible", expected = Expected.Unsat)
            vendored("numberof", expected = Expected.Sat)
        },
    )
}
