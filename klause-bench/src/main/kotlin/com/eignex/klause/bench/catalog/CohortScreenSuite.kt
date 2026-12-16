package com.eignex.klause.bench.catalog

// Bench-only cohort-serving branch for #3843 step 4; not for main.
internal object CohortScreenSuite {
    private val mpsNames = listOf(
        "channel-r2s7-1", "channel-r2s7-2", "channel-r2s7-3", "channel-r2s8-1", "channel-r2s8-2", "channel-r2s8-3",
        "channel-r3s7-1", "gap-m4n15-1", "gap-m4n15-2", "gap-m4n16-1", "gap-m5n14-1", "gap-m5n14-2", "gap-m5n14-3",
        "gap-m5n15-1",
    )

    val suite: Suite = suite("klause-generated-3843-cohort-v1", "#3843 closable cohort (integer-rows-closable-v1)") {
        format = Format.MPS
        category = Category.OPTIMIZATION
        license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
        for (name in mpsNames) vendored(name, relPath = "klause-generated-3843-cohort-v1/$name.mps")
    }

    val opbSuite: Suite = suite("klause-generated-3843-cohort-v1-opb", "#3843 closable cohort OPB twins") {
        format = Format.OPB
        category = Category.OPTIMIZATION
        license = "Apache-2.0 (self-authored Eignex Klause fixtures)"
        for (name in mpsNames.filter { it.startsWith("gap-") }) {
            vendored(name, relPath = "klause-generated-3843-cohort-v1-opb/$name.opb")
        }
    }
}
