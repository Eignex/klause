package com.eignex.klause.bench.catalog

internal object SchedulingCompletionSuite {
    val suite = suite("scheduling-completion", "Long-horizon scheduling completion objectives") {
        license = "internal"
        vendoredMzn("unary-precedence", Category.SCHEDULING, Expected.Opt(1_015_000),
            model = "scheduling-completion/unary-precedence.mzn")
        vendored("cumulative-completion", Category.SCHEDULING, Expected.Opt(953_000),
            relPath = "scheduling-completion/cumulative-completion.xml", format = Format.XCSP3)
    }
}
