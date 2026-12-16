package com.eignex.klause.bench.catalog

// Bench-only screening branch for #3843 step 3; not for main.
internal object CohortScreenSuite {
    val suite: Suite = suite("klause-generated-3843-cohort-v1", "#3843 closable cohort screening candidates") {
        format = Format.MPS
        category = Category.OPTIMIZATION
        license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
        val names = listOf(
            "channel-r2s7-1", "channel-r2s7-2", "channel-r2s7-3", "channel-r2s8-1", "channel-r2s8-2", "channel-r2s8-3",
            "channel-r3s7-1", "gap-m4n15-1", "gap-m4n15-2", "gap-m4n15-3", "gap-m4n16-1", "gap-m5n14-1", "gap-m5n14-2",
            "gap-m5n14-3", "gap-m5n15-1",
        )
        for (name in names) vendored(name, relPath = "klause-generated-3843-cohort-v1/$name.mps")
    }
}
