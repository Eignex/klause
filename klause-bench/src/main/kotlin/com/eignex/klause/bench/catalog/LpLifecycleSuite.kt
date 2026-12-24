package com.eignex.klause.bench.catalog

internal object LpLifecycleSuite {
    private const val REVISION = "73cac48c5340d775a477087198611862559be250"

    val suite = pinned("lp-lifecycle", "Pinned original MPS exact-claim lifecycle controls",
        listOf("afiro", "adlittle", "atwood0", "avgas"),
        reason = "Original MPS inputs at the immutable revision used by the LP basis corpus")

    val heldoutSuite = pinned("lp-lifecycle-heldout", "Pinned original linear MPS held-out controls",
        listOf("avgas", "blending"),
        reason = "Separate original linear MPS controls for exact-claim lifecycle qualification")

    val reuseSuite = pinned("lp-lifecycle-reuse", "Pinned original mixed-integer MPS reuse control",
        listOf("egout"),
        reason = "Original mixed-integer MPS source for checked-result reuse applicability")

    private fun pinned(id: String, description: String, names: List<String>, reason: String): Suite {
        val collection = ExternalCollection(
            id = "highs-$id-$REVISION",
            url = "https://raw.githubusercontent.com/ERGO-Code/HiGHS/$REVISION/check/instances",
            license = "MIT (HiGHS public MPS test inputs)",
            reason = reason,
            fetch = FetchMethod.Files(names.map { "$it.mps" }, "mps") { name, text ->
                listOf(name.removeSuffix(".mps") to text)
            },
        )
        return suite("$id-v1", description) {
            format = Format.MPS
            category = Category.OPTIMIZATION
            for (name in names) external(name, collection, "$name.mps")
        }
    }
}
