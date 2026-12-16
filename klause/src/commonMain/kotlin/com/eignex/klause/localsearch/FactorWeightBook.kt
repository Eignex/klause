package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import kotlin.reflect.KClass

/** Per-invariant dynamic weights that weighted-violation strategies read and bump between picks. */
class FactorWeightBook internal constructor(private val problem: Problem, private val uniformClass: Boolean) {
    /** Create a weight book for the factors of [problem]. */
    constructor(problem: Problem) : this(problem, false)

    /** Damps over-represented factor classes by population so no kind dominates by count; set before first access. */
    var normalizeWeightsByClass: Boolean = false
        internal set

    private var live: LiveFactorWeights? = null
    private var baseSnapshot: DoubleArray? = null
    private var seed: FactorWeightSeed? = null

    /** Live per-invariant weights. Implied invariants start at [IMPLIED_FACTOR_INITIAL_WEIGHT] so the implied bulk
     *  cannot dominate the first descent; bumping still raises one that persistently blocks progress. */
    val factorWeights: DoubleArray get() = activeWeights().array

    /** The seeded weights, never mutated; smoothing pulls the live weights back toward them. */
    val baseFactorWeights: DoubleArray
        get() {
            baseSnapshot?.let { return it }
            activeWeights()
            return DoubleArray(problem.numFactors, checkNotNull(seed)::get).also { baseSnapshot = it }
        }

    /** True when the seed weights are available to score moves. */
    val allocated: Boolean get() = live != null

    internal fun activeWeights(): LiveFactorWeights {
        live?.let { return it }
        preparation().forEach { }
        return checkNotNull(live)
    }

    internal fun baseWeight(factor: Int): Double = baseSnapshot?.get(factor) ?: checkNotNull(seed).get(factor)

    internal fun snapshot(): LiveFactorWeights? = live?.snapshot()

    internal fun restoreSteps(snapshot: LiveFactorWeights): Sequence<Unit> = sequence {
        yieldAll(preparation())
        if (snapshot.size == problem.numFactors) {
            for (copy in snapshot.restoreSteps()) {
                if (copy == null) yield(Unit) else live = copy
            }
        }
    }

    internal fun preparation(): Sequence<Unit> = sequence {
        if (live != null) return@sequence
        val source = problem
        val implied = source.impliedFactorMask
        val counts = HashMap<KClass<*>, Int>()
        if (normalizeWeightsByClass && !uniformClass) {
            for (i in 0 until source.numFactors) {
                if (i % INITIALIZATION_BATCH == 0) yield(Unit)
                if (implied != null && implied[i]) continue
                val kind = source.factors[i]::class
                counts[kind] = (counts[kind] ?: 0) + 1
            }
        }
        var total = 0L
        var classes = 0
        for (count in counts.values) {
            total += count
            if (++classes % INITIALIZATION_BATCH == 0) yield(Unit)
        }
        val meanClassSize = if (counts.isEmpty()) 0.0 else total.toDouble() / counts.size
        val damped = HashMap<KClass<*>, Double>()
        var visited = 0
        for ((kind, count) in counts) {
            if (count > meanClassSize) damped[kind] = meanClassSize / count
            if (++visited % INITIALIZATION_BATCH == 0) yield(Unit)
        }
        val baseline = if (damped.isEmpty() && implied == null) {
            FactorWeightSeed { 1.0 }
        } else {
            FactorWeightSeed { factor ->
                when {
                    implied?.get(factor) == true -> IMPLIED_FACTOR_INITIAL_WEIGHT
                    damped.isEmpty() -> 1.0
                    else -> damped[source.factors[factor]::class] ?: 1.0
                }
            }
        }
        yield(Unit)
        seed = baseline
        live = LiveFactorWeights(source.numFactors, baseline)
    }
}
