package com.eignex.klause.meta.alns

import com.eignex.klause.localsearch.LocalSearchOccurrences
import com.eignex.klause.localsearch.LocalSearchProblem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SharedRootLpPoint
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import kotlin.math.abs
import kotlin.math.pow
import kotlin.random.Random

// Operators should be stateless and cheap; they run once per ALNS iteration.
internal fun interface DestroyOperator {
    fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
    ): FreedVars

    fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction)

    companion object {
        val Random: DestroyOperator = RandomDestroy

        // Frees variables with the largest signed slack toward their objective-improving bound, using Shaw
        // randomization (u^p) so every iteration explores a fresh high-slack subset rather than repeating the
        // same deterministic top-k variables (P. Shaw, CP 1998, https://doi.org/10.1007/3-540-49481-2_30).
        val WorstObjective: DestroyOperator = WorstObjectiveDestroy

        // Frees a connected cluster by BFS through factor co-occurrence, re-seeding when a component is
        // exhausted, so coupled variables are re-optimised together (P. Shaw, CP 1998,
        // https://doi.org/10.1007/3-540-49481-2_30).
        val AdjacencyRelated: DestroyOperator = AdjacencyDestroy

        // Seeds a connected co-occurrence cluster from a variable with positive improving objective slack.
        val ObjectiveCluster: DestroyOperator = ObjectiveClusterDestroy

        // Relaxation Induced Neighborhood Search: fixes variables agreeing with the shared root LP primal
        // point and frees those that disagree (E. Danna, E. Rothberg, C. Le Pape, "Exploring relaxation
        // induced neighborhoods to improve MIP solutions", Mathematical Programming 102, 2005,
        // https://doi.org/10.1007/s10107-004-0518-7).
        fun rins(rootLpPoint: SharedRootLpPoint): DestroyOperator = RinsDestroy(rootLpPoint)

        val Defaults: List<DestroyOperator> = listOf(Random, WorstObjective, AdjacencyRelated)
    }
}

private const val SHAW_EXPONENT: Double = 3.0
private const val RINS_AGREEMENT_TOLERANCE: Double = 1e-6
private const val FINITE_BOUND_MIN: Long = Long.MIN_VALUE / 2L
private const val FINITE_BOUND_MAX: Long = Long.MAX_VALUE / 2L

private fun objectiveSlack(
    problem: BakedProblem,
    incumbent: Sample,
    objective: Objective,
    cancellation: ExecutionControl,
): DoubleArray? {
    require(objective is LinearObjective) { "an objective-slack neighbourhood needs a LinearObjective" }
    val boolCount = problem.numBoolVars
    val total = boolCount + problem.numIntVars
    val slack = DoubleArray(total)
    for (b in 0 until boolCount) {
        if (!visitDestroyEntry(cancellation)) return null
        val w = objective.boolWeightValues.getOrElse(b) { 0L }
        val active = incumbent.boolValue(b)
        slack[b] = when {
            w > 0L && active -> w.toDouble()
            w < 0L && !active -> (-w).toDouble()
            else -> 0.0
        }
    }
    for (i in 0 until problem.numIntVars) {
        if (!visitDestroyEntry(cancellation)) return null
        val c = objective.intCoefficientValues.getOrElse(i) { 0L }
        if (c == 0L) continue
        val v = incumbent.intValue(i)
        val dom = problem.foldedIntDomains[i]
        slack[boolCount + i] = when {
            c > 0L -> {
                val dist = if (dom.min > FINITE_BOUND_MIN) (v - dom.min).toDouble() else maxOf(0.0, v.toDouble())
                if (dist > 0.0) c.toDouble() * dist else 0.0
            }
            else -> {
                val dist = if (dom.max < FINITE_BOUND_MAX) (dom.max - v).toDouble() else maxOf(0.0, -v.toDouble())
                if (dist > 0.0) (-c).toDouble() * dist else 0.0
            }
        }
    }
    return slack
}

// Draws `k` indices without replacement from `ranked` (descending priority) with Shaw bias `u^SHAW_EXPONENT`.
private fun shawPick(
    rng: Random,
    ranked: IntArray,
    count: Int,
    boolCount: Int,
    cancellation: ExecutionControl,
): FreedVars {
    val empty = FreedVars(emptyIntArray(), emptyIntArray())
    val n = minOf(count, ranked.size)
    if (n <= 0) return empty
    var remaining = ranked.size
    val picked = IntArray(n)
    var freedBools = 0
    for (step in 0 until n) {
        if (!visitDestroyEntry(cancellation)) return empty
        val pos = (rng.nextDouble().pow(SHAW_EXPONENT) * remaining).toInt().coerceIn(0, remaining - 1)
        val id = ranked[pos]
        picked[step] = id
        if (id < boolCount) freedBools++
        // Shift left to preserve the descending priority order of the remaining tail when small, or swap
        // tail when large to keep O(k * remaining) bounded.
        if (remaining <= 256) {
            ranked.copyInto(ranked, destinationOffset = pos, startIndex = pos + 1, endIndex = remaining)
        } else {
            ranked[pos] = ranked[remaining - 1]
        }
        remaining--
    }
    val bools = IntArray(freedBools)
    val ints = IntArray(n - freedBools)
    var bi = 0
    var ii = 0
    for (id in picked) {
        if (id < boolCount) bools[bi++] = id else ints[ii++] = id - boolCount
    }
    return if (cancellation()) empty else FreedVars(bools, ints)
}

private object WorstObjectiveDestroy : DestroyOperator {
    private val empty = FreedVars(emptyIntArray(), emptyIntArray())

    override fun destroy(
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: Objective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars {
        val boolCount = problem.numBoolVars
        val total = boolCount + problem.numIntVars
        if (total == 0 || cancellation()) return empty
        val slack = objectiveSlack(problem, incumbent, objective, cancellation) ?: return empty
        val k = (fraction * total).toInt().coerceIn(1, total)
        val ranked = (0 until total).sortedByDescending { slack[it] }.toIntArray()
        return shawPick(rng, ranked, k, boolCount, cancellation)
    }
}

private class RinsDestroy(private val rootLpPoint: SharedRootLpPoint) : DestroyOperator {
    private val empty = FreedVars(emptyIntArray(), emptyIntArray())

    override fun destroy(
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: Objective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars {
        val lp = rootLpPoint.latest()
            ?: return AdjacencyDestroy.destroy(rng, problem, incumbent, objective, fraction, assumptions, cancellation)
        val boolCount = problem.numBoolVars
        val total = boolCount + problem.numIntVars
        if (total == 0 || cancellation()) return empty
        val distances = DoubleArray(total)
        var disagreeCount = 0
        val nBool = minOf(boolCount, lp.boolValues.size)
        for (b in 0 until nBool) {
            if (!visitDestroyEntry(cancellation)) return empty
            if (!lp.boolKnown[b]) continue
            val inc = if (incumbent.boolValue(b)) 1.0 else 0.0
            val diff = abs(inc - lp.boolValues[b])
            if (diff >= RINS_AGREEMENT_TOLERANCE) {
                distances[b] = diff
                disagreeCount++
            }
        }
        val nInt = minOf(problem.numIntVars, lp.intValues.size)
        for (i in 0 until nInt) {
            if (!visitDestroyEntry(cancellation)) return empty
            if (!lp.intKnown[i]) continue
            val diff = abs(incumbent.intValue(i).toDouble() - lp.intValues[i])
            if (diff >= RINS_AGREEMENT_TOLERANCE) {
                distances[boolCount + i] = diff
                disagreeCount++
            }
        }
        if (disagreeCount == 0) {
            return AdjacencyDestroy.destroy(rng, problem, incumbent, objective, fraction, assumptions, cancellation)
        }
        val k = (fraction * total).toInt().coerceIn(1, disagreeCount)
        val disagreeing = IntArray(disagreeCount)
        var pos = 0
        for (v in 0 until total) {
            if (distances[v] >= RINS_AGREEMENT_TOLERANCE) disagreeing[pos++] = v
        }
        val ranked = disagreeing.sortedByDescending { distances[it] }.toIntArray()
        return shawPick(rng, ranked, k, boolCount, cancellation)
    }
}

private object ObjectiveClusterDestroy : DestroyOperator {
    private val empty = FreedVars(emptyIntArray(), emptyIntArray())

    override fun destroy(
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: Objective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars {
        val boolCount = problem.numBoolVars
        val total = boolCount + problem.numIntVars
        if (total == 0 || cancellation()) return empty
        val slack = objectiveSlack(problem, incumbent, objective, cancellation) ?: return empty
        var positiveCount = 0
        for (s in slack) if (s > 0.0) positiveCount++
        if (positiveCount == 0) {
            return AdjacencyDestroy.destroy(rng, problem, incumbent, objective, fraction, assumptions, cancellation)
        }
        val projection = if (problem.numFactors == 0) null else {
            LocalSearchProblem.adjacencyOccurrences(problem, cancellation) ?: return empty
        }
        val positives = IntArray(positiveCount)
        var p = 0
        for (v in 0 until total) if (slack[v] > 0.0) positives[p++] = v
        val ranked = positives.sortedByDescending { slack[it] }.toIntArray()
        val seedPos = (rng.nextDouble().pow(SHAW_EXPONENT) * ranked.size).toInt().coerceIn(0, ranked.size - 1)
        val firstSeed = ranked[seedPos]
        return expandCluster(rng, problem, projection, firstSeed, fraction, cancellation)
    }
}

private object RandomDestroy : DestroyOperator {
    private val empty = FreedVars(emptyIntArray(), emptyIntArray())

    override fun destroy(
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: Objective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars {
        val boolCount = problem.numBoolVars
        val total = boolCount + problem.numIntVars
        if (total == 0 || cancellation()) return empty
        val count = (fraction * total).toInt().coerceIn(1, total)
        val ids = IntArray(total)
        for (i in ids.indices) {
            if (!visitDestroyEntry(cancellation)) return empty
            ids[i] = i
        }
        for (i in ids.lastIndex downTo 1) {
            if (!visitDestroyEntry(cancellation)) return empty
            val swap = rng.nextInt(i + 1)
            val id = ids[i]
            ids[i] = ids[swap]
            ids[swap] = id
        }
        var freedBools = 0
        for (i in 0 until count) {
            if (!visitDestroyEntry(cancellation)) return empty
            if (ids[i] < boolCount) freedBools++
        }
        val bools = IntArray(freedBools)
        val ints = IntArray(count - freedBools)
        var boolIndex = 0
        var intIndex = 0
        for (i in 0 until count) {
            if (!visitDestroyEntry(cancellation)) return empty
            val id = ids[i]
            if (id < boolCount) bools[boolIndex++] = id else ints[intIndex++] = id - boolCount
        }
        return if (cancellation()) empty else FreedVars(bools, ints)
    }
}

private object AdjacencyDestroy : DestroyOperator {
    private val empty = FreedVars(emptyIntArray(), emptyIntArray())

    override fun destroy(
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: Objective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: Objective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars {
        val total = problem.numBoolVars + problem.numIntVars
        if (total == 0 || cancellation()) return empty
        val projection = if (problem.numFactors == 0) null else {
            LocalSearchProblem.adjacencyOccurrences(problem, cancellation) ?: return empty
        }
        return expandCluster(rng, problem, projection, initialSeed = -1, fraction, cancellation)
    }
}

@Suppress("LongParameterList")
internal fun expandCluster(
    rng: Random,
    problem: BakedProblem,
    projection: LocalSearchOccurrences?,
    initialSeed: Int,
    fraction: Double,
    cancellation: ExecutionControl,
): FreedVars {
    val empty = FreedVars(emptyIntArray(), emptyIntArray())
    val boolCount = problem.numBoolVars
    val total = boolCount + problem.numIntVars
    val k = (fraction * total).toInt().coerceIn(1, total)
    val remaining = IntArray(total)
    for (v in remaining.indices) {
        if (!visitDestroyEntry(cancellation)) return empty
        remaining[v] = v
    }
    var left = total
    val queued = BooleanArray(total)
    val freed = BooleanArray(total)
    val visitedFactors = BooleanArray(problem.numFactors)
    val queue = IntArrayDeque()
    var freedBools = 0

    fun enqueue(variable: Int) {
        if (queued[variable]) return
        queued[variable] = true
        queue.addLast(variable)
    }

    if (initialSeed in 0 until total) enqueue(initialSeed)

    for (count in 0 until k) {
        if (!visitDestroyEntry(cancellation)) return empty
        if (queue.isEmpty()) {
            // Discard variables reached by a previous BFS as they are drawn. The first live draw is
            // uniform over the remaining components' variables, and each slot is drawn at most once.
            var seed: Int
            do {
                if (!visitDestroyEntry(cancellation)) return empty
                val slot = rng.nextInt(left)
                seed = remaining[slot]
                remaining[slot] = remaining[--left]
            } while (queued[seed])
            enqueue(seed)
        }
        val v = queue.removeFirst()
        freed[v] = true
        if (v < boolCount) freedBools++
        if (count + 1 == k) break
        val graph = projection ?: continue
        val factors = if (v < boolCount) graph.bools[v] else graph.ints[v - boolCount]
        for (fid in factors) {
            if (!visitDestroyEntry(cancellation)) return empty
            if (visitedFactors[fid]) continue
            visitedFactors[fid] = true
            val factor = problem.factors[fid]
            for (b in factor.boolVars) {
                if (!visitDestroyEntry(cancellation)) return empty
                enqueue(b)
            }
            for (i in factor.intVars) {
                if (!visitDestroyEntry(cancellation)) return empty
                enqueue(boolCount + i)
            }
        }
    }
    val bools = IntArray(freedBools)
    val ints = IntArray(k - freedBools)
    var b = 0
    var i = 0
    for (v in freed.indices) {
        if (!visitDestroyEntry(cancellation)) return empty
        if (freed[v]) {
            if (v < boolCount) bools[b++] = v else ints[i++] = v - boolCount
        }
    }
    return if (cancellation()) empty else FreedVars(bools, ints)
}

internal fun visitDestroyEntry(cancellation: ExecutionControl): Boolean {
    if (cancellation.pollStop()) return false
    cancellation.charge(1L)
    return true
}

internal data class FreedVars(val bools: IntArray, val ints: IntArray) {
    val isEmpty: Boolean get() = bools.isEmpty() && ints.isEmpty()
    override fun equals(other: Any?): Boolean = other is FreedVars &&
        bools.contentEquals(other.bools) && ints.contentEquals(other.ints)
    override fun hashCode(): Int = 31 * bools.contentHashCode() + ints.contentHashCode()
}
