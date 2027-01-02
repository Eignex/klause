package com.eignex.klause.presolve

/**
 * Root-bake integer probing policy for [RootBaker], kept separate from the immutable model.
 * [OFF] disables probing so [RootBaker.reseed] returns the base bake unchanged.
 */
class BakeConfig(
    /**
     * Bounded integer probing (singleton arc consistency over bounds and interior holes) on a
     * persistent root propagation session, funded by credit and a deterministic work slice.
     */
    val probeInt: Boolean = false,
    /** Effort multiplier inherited from [PresolveEmphasis.effortScale] scaling probe credit and work. */
    val effortScale: Double = 1.0,
    /**
     * Seed for the RNG that breaks ties in the wdeg-weighted SAC probe order. Deterministic for a given
     * seed.
     */
    val probeSeed: Long = 0L,
) {
    /** True iff root-bake probing is enabled. */
    val anyEnabled: Boolean get() = probeInt

    /** Shared config and the [PresolveConfig]-derived factory. */
    companion object {
        /** No probing. */
        val OFF: BakeConfig = BakeConfig()

        /** Resolve root-bake probing policy from [config] under [context]. */
        fun from(config: PresolveConfig, context: PresolveContext = PresolveContext.EMPTY): BakeConfig = BakeConfig(
            probeInt = config.resolved(PresolvePass.PROBE_INT, context),
            effortScale = config.effortScale,
        )
    }
}
