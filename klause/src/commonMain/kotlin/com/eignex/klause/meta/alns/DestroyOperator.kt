package com.eignex.klause.meta.alns

import com.eignex.klause.localsearch.LocalSearchProblem
import com.eignex.klause.localsearch.LocalSearchSession
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import kotlin.math.abs
import kotlin.random.Random

// Operators should be stateless and cheap; they run once per ALNS iteration.
internal fun interface DestroyOperator {
    fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: LinearObjective,
        fraction: Double,
    ): FreedVars

    fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: LinearObjective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction)

    companion object {
        val Random: DestroyOperator = RandomDestroy

        val WorstObjective: DestroyOperator = DestroyOperator { _, problem, incumbent, objective, fraction ->
            val totalVars = problem.numBoolVars + problem.numIntVars
            if (totalVars == 0) return@DestroyOperator FreedVars(emptyIntArray(), emptyIntArray())
            val k = (fraction * totalVars).toInt().coerceIn(1, totalVars)
            val contribs = DoubleArray(totalVars)
            // A coefficient array need not cover the whole namespace: presolve can extend it (a `{0, 1}`
            // column substituted for a literal), leaving the tail weightless.
            for (b in 0 until problem.numBoolVars) {
                val w = objective.boolWeightValues.getOrElse(b) { 0L }
                contribs[b] = abs(w.toDouble()) * (if (incumbent.boolValue(b)) 1.0 else 0.0)
            }
            for (i in 0 until problem.numIntVars) {
                contribs[problem.numBoolVars + i] = abs(
                    (objective.intCoefficientValues.getOrElse(i) { 0L } * incumbent.intValue(i)).toDouble(),
                )
            }
            val indexed = (0 until totalVars).sortedByDescending { contribs[it] }
            split(indexed.take(k), problem.numBoolVars)
        }

        // Frees a connected cluster by BFS through factor co-occurrence, re-seeding when a component is
        // exhausted, so coupled variables are re-optimised together (relatedness removal from P. Shaw, "Using
        // Constraint Programming and Local Search Methods to Solve Vehicle Routing Problems", CP 1998,
        // https://doi.org/10.1007/3-540-49481-2_30).
        val AdjacencyRelated: DestroyOperator = AdjacencyDestroy

        // A feasible incumbent frees nothing, which Alns scores as a rejected iteration.
        val CurrentlyViolated: DestroyOperator = DestroyOperator { rng, problem, incumbent, _, fraction ->
            val totalVars = problem.numBoolVars + problem.numIntVars
            if (totalVars == 0) return@DestroyOperator FreedVars(emptyIntArray(), emptyIntArray())
            val scratch = LocalSearchState(problem, rng)
            for (b in 0 until problem.numBoolVars) scratch.assignment.setBool(b, incumbent.boolValue(b))
            for (i in 0 until problem.numIntVars) scratch.assignment.setInt(i, incumbent.intValue(i))
            scratch.recompute()
            val violatedFactors = scratch.violated.toIntArray()
            if (violatedFactors.isEmpty()) return@DestroyOperator FreedVars(emptyIntArray(), emptyIntArray())
            val freedSlots = IntHashSet()
            for (fid in violatedFactors) {
                val f = problem.factors[fid]
                for (v in f.boolVars) freedSlots.add(v)
                for (v in f.intVars) freedSlots.add(problem.numBoolVars + v)
            }
            val k = (fraction * totalVars).toInt().coerceIn(1, totalVars)
            val pool = freedSlots.toIntArray().toList()
            val picked = if (pool.size <= k) pool else pool.shuffled(rng).take(k)
            split(picked, problem.numBoolVars)
        }

        // Frees the variables the inner search touched most; falls back to Random until the session has captured
        // activity.
        fun activityBiased(session: LocalSearchSession?): DestroyOperator =
            DestroyOperator { rng, problem, incumbent, objective, fraction ->
                val touches = session?.warmStateView?.activityTouches() ?: emptyIntArray()
                if (touches.isEmpty()) {
                    return@DestroyOperator Random.destroy(
                        rng,
                        problem,
                        incumbent,
                        objective,
                        fraction,
                    )
                }
                val totalVars = problem.numBoolVars + problem.numIntVars
                val k = (fraction * totalVars).toInt().coerceIn(1, totalVars)
                val indexed = IntArray(touches.size) { it }
                val sorted = indexed.sortedByDescending { touches[it] }.take(k)
                split(sorted, problem.numBoolVars)
            }

        val Defaults: List<DestroyOperator> = listOf(Random, WorstObjective, AdjacencyRelated)

        // Frees int vars whose value lies in a random window, so scheduled tasks sharing a temporal slice are
        // re-optimised together. Bool vars stay pinned.
        fun timeWindow(windowSize: Int): DestroyOperator = DestroyOperator { rng, problem, incumbent, _, fraction ->
            require(windowSize > 0) { "windowSize must be > 0, got $windowSize" }
            val n = problem.numIntVars
            if (n == 0) return@DestroyOperator FreedVars(emptyIntArray(), emptyIntArray())
            var globalLo = Long.MAX_VALUE
            var globalHi = Long.MIN_VALUE
            for (i in 0 until n) {
                val d = problem.rootIntDomain(i)
                if (d.min < globalLo) globalLo = d.min
                if (d.max > globalHi) globalHi = d.max
            }
            if (globalLo > globalHi) return@DestroyOperator FreedVars(emptyIntArray(), emptyIntArray())
            val span = globalHi - globalLo + 1
            val start = if (span <= windowSize) {
                globalLo
            } else {
                globalLo + rng.nextLong(span - windowSize + 1)
            }
            val end = start + windowSize // exclusive
            val inWindow = IntArrayList()
            for (i in 0 until n) {
                val v = incumbent.intValue(i)
                if (v in start until end) inWindow.add(i)
            }
            // An empty window falls back to a uniform random pick over int vars.
            if (inWindow.size == 0) {
                val cap = ((problem.numBoolVars + n) * fraction).toInt().coerceIn(1, n)
                val all = IntArray(n) { it }.also { it.shuffle(rng) }
                val ints = IntArray(cap) { all[it] }
                return@DestroyOperator FreedVars(emptyIntArray(), ints)
            }
            val cap = ((problem.numBoolVars + n) * fraction).toInt().coerceAtLeast(1)
            val take = minOf(cap, inWindow.size)
            val idxs = IntArray(inWindow.size) { it }.also { it.shuffle(rng) }
            val ints = IntArray(take) { inWindow[idxs[it]] }
            FreedVars(emptyIntArray(), ints)
        }

        private fun split(ids: List<Int>, numBoolVars: Int): FreedVars {
            val bools = IntArrayList()
            val ints = IntArrayList()
            for (v in ids) {
                if (v < numBoolVars) bools.add(v) else ints.add(v - numBoolVars)
            }
            return FreedVars(bools.toIntArray(), ints.toIntArray())
        }
    }
}

private object RandomDestroy : DestroyOperator {
    private val empty = FreedVars(emptyIntArray(), emptyIntArray())

    override fun destroy(
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: LinearObjective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: LinearObjective,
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
        rng: Random, problem: BakedProblem, incumbent: Sample, objective: LinearObjective, fraction: Double,
    ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

    override fun destroy(
        rng: Random,
        problem: BakedProblem,
        incumbent: Sample,
        objective: LinearObjective,
        fraction: Double,
        assumptions: Assumptions,
        cancellation: ExecutionControl,
    ): FreedVars {
        val boolCount = problem.numBoolVars
        val total = boolCount + problem.numIntVars
        if (total == 0 || cancellation()) return empty
        val projection = if (problem.numFactors == 0) null else {
            LocalSearchProblem.adjacencyOccurrences(problem, cancellation) ?: return empty
        }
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
}

private fun visitDestroyEntry(cancellation: ExecutionControl): Boolean {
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
