package com.eignex.klause.localsearch.movesource

/**
 * The named sources axis of an LS recipe: a registry mapping a stable label to a default-configured
 * [MoveSource], and a parser turning a `sources=…` spec into the [ConfiguredSource] list a
 * source-driven strategy draws from.
 */
object MoveSourceCatalog {

    private val factories: Map<String, () -> MoveSource> = linkedMapOf(
        "violated" to { ViolatedRepairs.tunedDefault() },
        "frontier" to { Frontier.tunedDefault() },
        "structured" to { SatisfiedStructured.tunedSampled() },
        "elected" to { SatisfiedStructured.tunedElected() },
        "objective" to { ObjectiveSeed() },
        "argmin" to { ArgminJump.tunedDefault() },
        "stall-swaps" to { StallSwaps.tunedDefault() },
        "pair-swap" to { PairSwap.tunedDefault() },
        "partition-relocations" to { PartitionRelocations },
        "continuous-polish" to { ContinuousPolish.tunedDefault() },
        "continuous-manifold" to { ContinuousManifoldDescent.tunedDefault() },
    )

    /** Every known source label, in catalog order. */
    val labels: List<String> get() = factories.keys.toList()

    /** A default-configured source for [label]; errors on an unknown label. */
    fun configured(label: String): ConfiguredSource = ConfiguredSource(
        (factories[label] ?: error("unknown move source '$label' (have ${labels.joinToString()})")).invoke(),
    )

    /** The stable [MoveSourceId] the source [label] resolves to — for matching a configured source
     *  back to its catalog token (e.g. removing `violated`, whose source id is `violated-repairs`).
     *  Tokens that share a generator share an id (`structured` and `elected` both map to
     *  `satisfied-structured`), so a removal by either drops that source. */
    fun idOf(label: String): MoveSourceId = configured(label).source.id

    /** Resolve a comma-separated `sources=` spec into configured sources, order preserved and blanks
     *  skipped (e.g. `"violated, frontier, argmin"`). An empty spec yields an empty list. */
    fun parse(spec: String): List<ConfiguredSource> =
        spec.split(',').map { it.trim() }.filter { it.isNotEmpty() }.map { configured(it) }
}
