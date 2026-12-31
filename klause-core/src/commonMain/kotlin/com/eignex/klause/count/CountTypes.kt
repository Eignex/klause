package com.eignex.klause.count

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.util.ExecutionControl

/**
 * Configuration for approximate model counting ([com.eignex.klause.engine.Solver.approximateCount]).
 *
 * XOR hashes are propagated jointly by Gauss-Jordan elimination (see [com.eignex.klause.factor.bool.GaussianXor]).
 * The result is correct within a multiplicative `(1 ± epsilon)` factor with probability at least `1 - delta`.
 *
 * Integer projection variables ([intSamplingSet]) are channelled to Boolean bits, so counting
 * is over distinct integer values. Real columns constrain feasibility but are not counted.
 */
data class ApproxCountConfig(
    /** Multiplicative tolerance `ε`. Smaller ε → tighter bound → more enumeration work. */
    val epsilon: Double = 0.8,
    /** Failure probability `δ`. Smaller δ → more independent runs (median). */
    val delta: Double = 0.2,
    /**
     * Boolean variable ids to count over. When both this and [intSamplingSet] are `null`, the
     * projection defaults to *all* variables (every Boolean and every integer var). When either is
     * non-`null`, only the listed variables are counted. Counting is over *distinct projections*.
     */
    val samplingSet: IntArray? = null,
    /**
     * Integer variable ids to count over (their distinct values). Channelled to Boolean bits;
     * hashes range over the bits. `null` together with a `null` [samplingSet] means "all int vars";
     * `null` with a non-`null` [samplingSet] means "no int vars".
     */
    val intSamplingSet: IntArray? = null,
    /** Seed for the hash-family RNG; `null` draws a fresh seed. Fix it for reproducibility. */
    val seed: Long? = null,
    /** Cooperative cancellation predicate; see [ExecutionControl]. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    init {
        require(epsilon > 0.0) { "epsilon must be positive, was $epsilon" }
        require(delta > 0.0 && delta < 1.0) { "delta must be in (0,1), was $delta" }
    }
}

/**
 * A model-count answer as an interval `[lower, upper]` that contains the true (projected) count,
 * together with the [confidence] that it does. Produced by both counting entry points on
 * [com.eignex.klause.engine.Solver]:
 *
 *  - [com.eignex.klause.engine.Solver.approximateCount] (ApproxMC) fills a *probabilistic* interval
 *    at [confidence] `1 - δ` around a median [estimate].
 *  - [com.eignex.klause.engine.Solver.exactCount] (anytime exact) fills a *deterministic* interval
 *    ([confidence] `1.0`) that tightens — [lower] only rises, [upper] only falls — until [exact].
 */
data class Count(
    /** Best point estimate of the count. */
    val estimate: Long,
    /** The count is `≥ lower`. For the anytime exact counter this only increases. */
    val lower: Long,
    /**
     * The count is `≤ upper`; [Long.MAX_VALUE] is an unbounded sentinel, including counts beyond
     * the [Long] range. For exact counting it only decreases.
     */
    val upper: Long,
    /** True when the count is proven exactly and representable; equal saturated bounds are not a proof. */
    val exact: Boolean,
    /** Probability the true count lies in `[lower, upper]`: `1.0` for exact, `1 - δ` for ApproxMC. */
    val confidence: Double,
    /** Effective source interpretation, independent of the counting method's confidence. */
    val semantics: EffectiveSourceSemantics? = null,
) {
    /** Multiplicative gap `upper / lower` (1.0 == exact, ∞ when nothing is proven yet). */
    val ratio: Double get() = if (lower <= 0L) Double.POSITIVE_INFINITY else upper.toDouble() / lower.toDouble()
}

/**
 * Configuration for anytime exact (projected) model counting
 * ([com.eignex.klause.engine.Solver.exactCount]). Counting walks the projection variables in a
 * fixed order, proving each partial assignment feasible or not via the solver. Independent Boolean
 * clause components multiply their projected intervals under one shared feasibility-check budget;
 * components without projected variables contribute existential feasibility. The deterministic
 * interval tightens to exact when the count is established and representable.
 */
data class ExactCountConfig(
    /** Boolean variable ids to count over; see [ApproxCountConfig.samplingSet] for defaulting. */
    val samplingSet: IntArray? = null,
    /** Integer variable ids to count over; see [ApproxCountConfig.intSamplingSet] for defaulting. */
    val intSamplingSet: IntArray? = null,
    /** Overall budget: stop after this many feasibility checks, reporting the current interval. */
    val maxChecks: Long = Long.MAX_VALUE,
    /** Per-check search budget; a check that exceeds it is treated as "possibly feasible" (kept in [Count.upper]). */
    val maxDecisionsPerCheck: Long = Long.MAX_VALUE,
    /** Emit a tighter [Count] roughly every this many feasibility checks. */
    val reportEvery: Long = 1_000L,
    /** Cooperative cancellation predicate; see [ExecutionControl]. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    init {
        require(maxChecks > 0) { "maxChecks must be positive" }
        require(reportEvery > 0) { "reportEvery must be positive" }
    }
}

/**
 * Configuration for the hybrid [com.eignex.klause.engine.Solver.count]: try exact counting first,
 * fall back to ApproxMC if it doesn't converge within the budget. Carries a single projection used
 * by both phases so their bounds are comparable.
 */
data class CountConfig(
    /** Boolean variable ids to count over; see [ApproxCountConfig.samplingSet] for defaulting. */
    val samplingSet: IntArray? = null,
    /** Integer variable ids to count over; see [ApproxCountConfig.intSamplingSet] for defaulting. */
    val intSamplingSet: IntArray? = null,
    /** Feasibility-check budget for the exact phase before handing off to ApproxMC. */
    val exactBudget: Long = 100_000L,
    /** Per-check search budget within the exact phase. */
    val maxDecisionsPerCheck: Long = Long.MAX_VALUE,
    /** ApproxMC multiplicative tolerance for the fallback. */
    val epsilon: Double = 0.8,
    /** ApproxMC failure probability for the fallback. */
    val delta: Double = 0.2,
    /** Seed for the ApproxMC fallback's hash family. */
    val seed: Long? = null,
    /** Cooperative cancellation predicate; see [ExecutionControl]. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    @InternalKlauseApi
    fun toExactConfig(): ExactCountConfig = ExactCountConfig(
        samplingSet = samplingSet,
        intSamplingSet = intSamplingSet,
        maxChecks = exactBudget,
        maxDecisionsPerCheck = maxDecisionsPerCheck,
        reportEvery = exactBudget, // the hybrid only needs the final interval
        cancellation = cancellation,
    )

    @InternalKlauseApi
    fun toApproxConfig(): ApproxCountConfig = ApproxCountConfig(
        epsilon = epsilon,
        delta = delta,
        samplingSet = samplingSet,
        intSamplingSet = intSamplingSet,
        seed = seed,
        cancellation = cancellation,
    )
}

/** Quality tier for [com.eignex.klause.engine.Solver.samples]. */
enum class SampleQuality {
    /** Fast, biased draws from the backend's own [com.eignex.klause.engine.Solver.samples]; no uniformity guarantee. */
    CHEAP,

    /**
     * Near-uniform draws via XOR-hashing (UniGen2). An accuracy-validation tool: far more
     * expensive than [CHEAP], used to check how biased the cheap path is. Uniformity concerns the
     * Boolean/integer projection; real completions retain their coordinates and exact rational payloads.
     * Sampling that cannot keep the guarantee throws [SamplingStoppedException] instead of yielding a biased draw.
     */
    ACCURATE,
}

/** Why [SampleQuality.ACCURATE] sampling stopped. */
enum class SamplingStopReason {
    /** Some of the space could not be searched to exhaustion, so the number of solutions is not known. */
    CountUndecided,

    /** Repeated hashing found no cell of a usable size. */
    NoUsableCell,
}

/** Ends [SampleQuality.ACCURATE] sampling that has no further near-uniform draw; earlier draws keep their guarantee. */
class SamplingStoppedException(
    /** Why sampling stopped. */
    val reason: SamplingStopReason,
) : IllegalStateException("accurate sampling stopped: $reason")

/**
 * Configuration for [com.eignex.klause.engine.Solver.samples] (the quality-tiered overload).
 * Defaults select the cheap production path.
 */
data class SamplingConfig(
    /** Cheap (default) or accurate near-uniform. */
    val quality: SampleQuality = SampleQuality.CHEAP,
    /**
     * Boolean variable ids to sample over (the projection). With a `null` [intSamplingSet] too, the
     * projection defaults to all variables. Only consulted by [SampleQuality.ACCURATE].
     */
    val samplingSet: IntArray? = null,
    /**
     * Integer variable ids to sample over (their values), channelled to bits and hashed over them.
     * Defaulting matches [ApproxCountConfig.intSamplingSet]. Only consulted by [SampleQuality.ACCURATE].
     */
    val intSamplingSet: IntArray? = null,
    /** Seed for the hash-family RNG; `null` draws a fresh seed. */
    val seed: Long? = null,
    /**
     * UniGen2 tolerance `κ` (> 0): sets the target cell-size band. Smaller κ → tighter, more
     * uniform, more expensive. Only consulted by [SampleQuality.ACCURATE].
     */
    val tolerance: Double = 0.5,
    /**
     * ApproxMC multiplicative tolerance for the internal one-shot count estimate that seeds the
     * hash depth. Coarse is fine for sampling: the estimate only picks the starting cell size,
     * and draws still enforce the `κ` band. Only consulted by [SampleQuality.ACCURATE].
     */
    val countEpsilon: Double = 0.8,
    /** ApproxMC failure probability for the internal count estimate; see [countEpsilon]. */
    val countDelta: Double = 0.2,
    /** Cooperative cancellation predicate; see [ExecutionControl]. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    init {
        require(tolerance > 0.0) { "tolerance must be positive, was $tolerance" }
    }
}
