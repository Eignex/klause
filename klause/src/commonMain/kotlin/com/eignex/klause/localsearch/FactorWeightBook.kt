package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntDoubleMap
import kotlin.reflect.KClass

/**
 * Worker-private dynamic weights. A uniform clause projection tracks deviations from two defaults,
 * one for source factors and one for implied factors.
 */
class FactorWeightBook internal constructor(private val problem: Problem, private val compact: Boolean) {
    constructor(problem: Problem) : this(problem, compact = false)

    /** Damps over-represented factor classes by population; set before first access. */
    var normalizeWeightsByClass: Boolean = false
        internal set

    private var denseWeights: DoubleArray? = null
    private var denseBase: DoubleArray? = null
    private var changes = if (compact) MutableIntDoubleMap() else null
    private var ordinaryDefault = 1.0
    private var impliedDefault = IMPLIED_FACTOR_INITIAL_WEIGHT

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
    var allocated: Boolean = false
        private set

    internal fun ensureInitialized() {
        if (!allocated) preparation().forEach { }
    }

    private fun isImplied(id: Int): Boolean = problem.impliedFactorMask?.get(id) == true

    private fun baseline(id: Int): Double = if (isImplied(id)) IMPLIED_FACTOR_INITIAL_WEIGHT else 1.0

    private fun default(id: Int): Double = if (isImplied(id)) impliedDefault else ordinaryDefault

    private fun materializeWeights(): DoubleArray =
        denseWeights ?: DoubleArray(problem.numFactors) { id -> weight(id) }.also {
            denseWeights = it
            changes = null
        }

    internal fun weight(id: Int): Double {
        ensureInitialized()
        return denseWeights?.get(id) ?: checkNotNull(changes).getOrDefault(id, default(id))
    }

    internal fun bump(id: Int, increment: Double) {
        val updated = weight(id) + increment
        val dense = denseWeights
        if (dense != null) {
            dense[id] = updated
            return
        }
        val entries = checkNotNull(changes)
        if (updated.toRawBits() == default(id).toRawBits()) entries.remove(id) else entries.put(id, updated)
        if (entries.size > problem.numFactors / 8) materializeWeights()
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
        ordinaryDefault = relaxed(ordinaryDefault, scale, keep)
        impliedDefault = relaxed(impliedDefault, scale * IMPLIED_FACTOR_INITIAL_WEIGHT, keep)
        val entries = checkNotNull(changes)
        val redundant = IntArrayList()
        entries.forEach { id, weight ->
            val updated = relaxed(weight, scale * baseline(id), keep)
            if (updated.toRawBits() == default(id).toRawBits()) redundant.add(id) else entries.put(id, updated)
        }
        for (i in 0 until redundant.size) entries.remove(redundant[i])
    }

    private fun relaxed(weight: Double, target: Double, keep: Double): Double = target + (weight - target) * keep

    internal fun snapshot(): FactorWeightBook = FactorWeightBook(problem, compact).also { copy ->
        copy.allocated = allocated
        copy.denseWeights = denseWeights?.copyOf()
        copy.ordinaryDefault = ordinaryDefault
        copy.impliedDefault = impliedDefault
        copy.changes = changes?.let { values ->
            MutableIntDoubleMap(values.size).also { entries -> values.forEach { id, weight -> entries.put(id, weight) } }
        }
    }

    internal fun restore(snapshot: FactorWeightBook): Sequence<Unit> = sequence {
        if (problem.numFactors != snapshot.problem.numFactors) return@sequence
        yieldAll(preparation())
        val entries = snapshot.changes
        if (changes != null && entries != null && problem === snapshot.problem) {
            ordinaryDefault = snapshot.ordinaryDefault
            impliedDefault = snapshot.impliedDefault
            val target = checkNotNull(changes)
            target.clear()
            var visits = 0
            entries.forEach { id, weight ->
                target.put(id, weight)
                if (++visits % INITIALIZATION_BATCH == 0) yield(Unit)
            }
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
            allocated = true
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
        allocated = true
    }
}
