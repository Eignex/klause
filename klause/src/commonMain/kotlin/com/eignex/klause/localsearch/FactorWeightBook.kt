package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import kotlin.reflect.KClass

/**
 * Worker-private dynamic weights. A uniform clause projection shares exact weight values
 * across factors with the same baseline.
 */
class FactorWeightBook internal constructor(private val problem: Problem, private val compact: Boolean) {
    constructor(problem: Problem) : this(problem, compact = false)

    /** Damps over-represented factor classes by population; set before first access. */
    var normalizeWeightsByClass: Boolean = false
        internal set

    private var denseWeights: DoubleArray? = null
    private var denseBase: DoubleArray? = null
    private var clauseWeights = if (compact) ClauseWeights(problem.numFactors) else null

    /** Live weights in factor order. Requesting the array materializes a compact weight book. */
    val factorWeights: DoubleArray
        get() {
            ensureInitialized()
            return materializeWeights()
        }

    /** The seeded baseline for smoothing. */
    val baseFactorWeights: DoubleArray
        get() {
            ensureInitialized()
            materializeWeights()
            return denseBase ?: DoubleArray(problem.numFactors) { baseline(it) }.also { denseBase = it }
        }

    /** True after a consumer has initialized weights, even when all weights remain at their defaults. */
    val allocated: Boolean get() = initialized

    private var initialized: Boolean = false

    internal fun ensureInitialized() {
        if (!allocated) preparation().forEach { }
    }

    private fun isImplied(id: Int): Boolean = problem.impliedFactorMask?.get(id) == true

    private fun baseline(id: Int): Double = if (isImplied(id)) IMPLIED_FACTOR_INITIAL_WEIGHT else 1.0

    private fun materializeWeights(): DoubleArray =
        denseWeights ?: DoubleArray(problem.numFactors) { id -> weight(id) }.also {
            denseWeights = it
            clauseWeights = null
        }

    internal fun weight(id: Int): Double {
        ensureInitialized()
        return denseWeights?.get(id) ?: checkNotNull(clauseWeights).weight(id, isImplied(id))
    }

    internal fun bump(id: Int, increment: Double) {
        ensureInitialized()
        val dense = denseWeights
        if (dense != null) {
            dense[id] += increment
            return
        }
        val weights = checkNotNull(clauseWeights)
        weights.bump(id, isImplied(id), increment)
        if (weights.distinctValues > maxOf(256, problem.numFactors / 8)) materializeWeights()
    }

    internal fun relax(scale: Double, keep: Double) {
        ensureInitialized()
        val dense = denseWeights
        if (dense != null) {
            val base = denseBase
            for (id in dense.indices) {
                val target = scale * (base?.get(id) ?: baseline(id))
                dense[id] = relaxed(dense[id], target, keep)
            }
            return
        }
        checkNotNull(clauseWeights).relax(scale, keep)
    }

    private fun relaxed(weight: Double, target: Double, keep: Double): Double = target + (weight - target) * keep

    internal fun snapshot(): FactorWeightBook = FactorWeightBook(problem, compact).also { copy ->
        copy.initialized = initialized
        copy.denseWeights = denseWeights?.copyOf()
        copy.clauseWeights = clauseWeights?.copy()
    }

    internal fun restore(snapshot: FactorWeightBook): Sequence<Unit> = sequence {
        if (problem.numFactors != snapshot.problem.numFactors) return@sequence
        yieldAll(preparation())
        val snapshotClauses = snapshot.clauseWeights
        if (clauseWeights != null && snapshotClauses != null && problem === snapshot.problem) {
            clauseWeights = snapshotClauses.copy()
        } else {
            val target = materializeWeights()
            for (id in target.indices) {
                target[id] = snapshot.weight(id)
                if ((id + 1) % INITIALIZATION_BATCH == 0) yield(Unit)
            }
        }
    }

    internal fun preparation(): Sequence<Unit> = sequence {
        if (allocated) return@sequence
        if (compact) {
            initialized = true
            return@sequence
        }
        val n = problem.numFactors
        val w = DoubleArray(n)
        yield(Unit)
        val counts = HashMap<KClass<*>, Int>()
        if (normalizeWeightsByClass) {
            for (i in 0 until n) {
                if (i % INITIALIZATION_BATCH == 0) yield(Unit)
                if (isImplied(i)) continue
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
        for (i in 0 until n) {
            if (i % INITIALIZATION_BATCH == 0) yield(Unit)
            w[i] = when {
                isImplied(i) -> IMPLIED_FACTOR_INITIAL_WEIGHT
                counts.isNotEmpty() && counts.getValue(problem.factors[i]::class) > meanClassSize ->
                    meanClassSize / counts.getValue(problem.factors[i]::class)
                else -> 1.0
            }
        }
        val base = DoubleArray(n)
        yield(Unit)
        for (from in 0 until n step INITIALIZATION_BATCH) {
            w.copyInto(base, from, from, minOf(from + INITIALIZATION_BATCH, n))
            yield(Unit)
        }
        denseBase = base
        denseWeights = w
        initialized = true
    }
}
