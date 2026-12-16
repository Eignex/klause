package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import kotlin.reflect.KClass

/**
 * Per-invariant dynamic weights that weighted-violation strategies read and bump between picks; the engine also
 * bumps factors an exact completion refutes. Allocated on first [factorWeights] access, so weight-blind strategies
 * pay nothing.
 */
class FactorWeightBook(private val problem: Problem) {

    /** Damps over-represented factor classes by population so no kind dominates by count; set before first access. */
    var normalizeWeightsByClass: Boolean = false
        internal set

    private var _factorWeights: DoubleArray? = null
    private var baseSnapshot: DoubleArray? = null
    private var dampedClasses: Map<KClass<*>, Double> = emptyMap()

    /** Live per-invariant weights. Implied invariants start at [IMPLIED_FACTOR_INITIAL_WEIGHT] so the implied bulk
     *  cannot dominate the first descent; bumping still raises one that persistently blocks progress. */
    val factorWeights: DoubleArray
        get() {
            _factorWeights?.let { return it }
            preparation().forEach { }
            return checkNotNull(_factorWeights)
        }

    /** The seeded weights, never mutated; smoothing pulls the live weights back toward them, so the seeding survives
     *  reactive bumping. */
    val baseFactorWeights: DoubleArray
        get() {
            baseSnapshot?.let { return it }
            factorWeights
            return DoubleArray(problem.numFactors, ::seedWeight).also { baseSnapshot = it }
        }

    /** True iff [factorWeights] has been allocated; probing it does not force the allocation. */
    val allocated: Boolean get() = _factorWeights != null

    internal fun baseWeight(factor: Int): Double = baseSnapshot?.get(factor) ?: seedWeight(factor)

    private fun seedWeight(factor: Int): Double {
        if (problem.impliedFactorMask?.get(factor) == true) return IMPLIED_FACTOR_INITIAL_WEIGHT
        if (dampedClasses.isEmpty()) return 1.0
        return dampedClasses[problem.factors[factor]::class] ?: 1.0
    }

    internal fun preparation(): Sequence<Unit> = sequence {
        if (_factorWeights != null) return@sequence
        val n = problem.numFactors
        val implied = problem.impliedFactorMask
        val w = DoubleArray(n)
        yield(Unit)
        val counts = HashMap<KClass<*>, Int>()
        if (normalizeWeightsByClass) {
            for (i in 0 until n) {
                if (i % INITIALIZATION_BATCH == 0) yield(Unit)
                if (implied != null && implied[i]) continue
                val k = problem.factors[i]::class
                counts[k] = (counts[k] ?: 0) + 1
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
        dampedClasses = damped
        for (i in 0 until n) {
            if (i % INITIALIZATION_BATCH == 0) yield(Unit)
            w[i] = seedWeight(i)
        }
        _factorWeights = w
    }
}
