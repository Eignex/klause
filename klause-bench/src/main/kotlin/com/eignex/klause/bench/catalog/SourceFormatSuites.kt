package com.eignex.klause.bench.catalog

internal object SourceFormatSuites {
    val all = listOf(
        suite("lp-producer-v1", "Producer LP input controls") {
            format = Format.LP
            category = Category.OPTIMIZATION
            license = "MIT"
            vendored("semi-continuous", expected = Expected.Sat)
        },
        suite("mip-power-operands-v1", "MIP power operand declarations") {
            category = Category.OPTIMIZATION
            license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
            vendored("lp-integer-exponent", format = Format.LP, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/integer-exponent.lp")
            vendored("lp-integer-base", format = Format.LP, expected = Expected.Opt(1),
                relPath = "mip-power-operands-v1/integer-base.lp")
            vendored("mps-integer-exponent", format = Format.MPS, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/integer-exponent.mps")
            vendored("mps-semiinteger-exponent", format = Format.MPS, expected = Expected.Opt(1),
                relPath = "mip-power-operands-v1/semiinteger-exponent.mps")
        },
        suite("mip-decimal-power-v1", "MIP power with a wide binary64 exponent") {
            category = Category.OPTIMIZATION
            license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
            vendored("lp-decimal-power", format = Format.LP, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/decimal-power.lp")
            vendored("mps-decimal-power", format = Format.MPS, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/decimal-power.mps")
            vendored("lp-bounded-base", format = Format.LP, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/bounded-base.lp")
            vendored("mps-bounded-base", format = Format.MPS, expected = Expected.Sat,
                relPath = "mip-power-operands-v1/bounded-base.mps")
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
