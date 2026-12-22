package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchProblem
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.ResumableOptimizer
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet
import kotlin.random.Random

// What an Alns needs to minimize an objective known only by its score: engines that search by the score, the values
// of the points it holds and neighbourhoods drawn from the variables the score reads. One scorer serves both engines,
// so a point has one value wherever it was found.
//
// The Alns still hands its engines a linear objective. They ignore it and accept only UNREAD, so a real linear
// objective cannot be mistaken for the score.
internal class ScoredAlns(
    val objective: Objective,
    local: LocalSearchSolver,
    repair: BacktrackSolver? = null,
    sweep: DefinitionalSweep? = null,
) {
    private val scorer = ObjectiveScorer.of(objective)

    // A score can be costly, so points the engines valued and points the run holds are not scored again. Held by
    // identity; an entry that has aged out is valued again. An objective is stable only within one solve, so each run
    // starts empty.
    private val held = arrayOfNulls<Valued>(HELD_POINTS)
    private var nextHeld = 0

    val inner: ResumableOptimizer<LocalSearchParams> = object : ResumableOptimizer<LocalSearchParams> by local {
        override fun minimize(objective: LinearObjective, params: LocalSearchParams): MinimizeResult {
            requireUnread(objective)
            return local.minimize(scorer, params).also { hold(it) }
        }

        override fun resumable(objective: LinearObjective, params: LocalSearchParams): ResumableSearch {
            requireUnread(objective)
            return local.resumable(scorer, params)
        }
    }

    // Every repair opens a fresh search. The retained one rebinds an objective row, which a score does not have.
    val backtrack: ResumableOptimizer<BacktrackParams>? = repair?.let { solver ->
        object : ResumableOptimizer<BacktrackParams> by solver {
            override fun minimize(objective: LinearObjective, params: BacktrackParams): MinimizeResult {
                requireUnread(objective)
                return solver.minimize(scorer, params).also { hold(it) }
            }

            override fun resumable(objective: LinearObjective, params: BacktrackParams): ResumableSearch {
                requireUnread(objective)
                return solver.resumable(scorer, params)
            }
        }
    }

    // Without a support naming discrete variables, the support neighbourhoods would repeat the blind ones.
    val destroyOperators: List<DestroyOperator> = run {
        val cone = scorer.support?.let { readVariables(local.problem, it, sweep) }
        if (cone == null || cone.isEmpty()) listOf(DestroyOperator.Random, DestroyOperator.AdjacencyRelated)
        else listOf(DestroyOperator.Random, SupportDraw(cone), DestroyOperator.AdjacencyRelated, SupportCluster(cone))
    }

    // Called as a search starts; the slices of one search share what it holds.
    fun beginRun() = held.fill(null)

    // The canonical score, infinite when the objective refuses the sample so that a refused point never leads.
    fun score(sample: Sample): Double {
        for (entry in held) if (entry != null && entry.sample === sample) return entry.score
        return (scorer.incumbentScore(sample) ?: Double.POSITIVE_INFINITY).also { hold(sample, it) }
    }

    private fun hold(result: MinimizeResult) {
        if (result is MinimizeResult.WithSample) hold(result.sample, result.objective)
    }

    private fun hold(sample: Sample, score: Double) {
        held[nextHeld] = Valued(sample, score)
        nextHeld = (nextHeld + 1) % held.size
    }

    private fun requireUnread(objective: LinearObjective) =
        require(objective === UNREAD) { "this ALNS minimizes a caller's score, not a LinearObjective" }

    private class Valued(val sample: Sample, val score: Double)

    companion object {
        private const val HELD_POINTS = 4

        // Stands where the shared ALNS driver passes a linear objective.
        val UNREAD = LinearObjective()
    }
}

// The variables a score reads with everything their definitions read, as Boolean ids followed by integer ids offset by
// the Boolean count. A defined variable moves only with its inputs, so both belong to its neighbourhood.
private fun readVariables(problem: BakedProblem, support: ObjectiveSupport, sweep: DefinitionalSweep?): IntArray {
    require(support.boolIds.all { it in 0 until problem.numBoolVars } &&
        support.intIds.all { it in 0 until problem.numIntVars }) { "objective support names an unknown variable" }
    val bools = IntHashSet().apply { for (b in support.boolIds) add(b) }
    val ints = IntHashSet().apply { for (i in support.intIds) add(i) }
    sweep?.addInputs(bools, ints)
    val boolIds = bools.toIntArray().apply { sort() }
    val intIds = ints.toIntArray().apply { sort() }
    return IntArray(boolIds.size + intIds.size) {
        if (it < boolIds.size) boolIds[it] else problem.numBoolVars + intIds[it - boolIds.size]
    }
}

// Frees a uniform draw of the variables the score reads; a score does not say which of them would improve it.
private class SupportDraw(private val cone: IntArray) : DestroyOperator {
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
        val empty = FreedVars(emptyIntArray(), emptyIntArray())
        val boolCount = problem.numBoolVars
        val ids = IntArray(cone.size)
        var open = 0
        for (id in cone) {
            if (!visitDestroyEntry(cancellation)) return empty
            val pinned = if (id < boolCount) assumptions.isFrozenBool(id) else assumptions.isFrozenInt(id - boolCount)
            if (!pinned) ids[open++] = id
        }
        val total = boolCount + problem.numIntVars
        val count = minOf((fraction * total).toInt().coerceAtLeast(1), open)
        for (i in 0 until count) {
            if (!visitDestroyEntry(cancellation)) return empty
            val pick = i + rng.nextInt(open - i)
            val id = ids[pick]
            ids[pick] = ids[i]
            ids[i] = id
        }
        val freed = ids.copyOf(count)
        return FreedVars(
            freed.filter { it < boolCount }.toIntArray(),
            freed.filter { it >= boolCount }.map { it - boolCount }.toIntArray(),
        )
    }
}

// Frees a connected co-occurrence cluster grown from one variable the score reads.
private class SupportCluster(private val cone: IntArray) : DestroyOperator {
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
        val empty = FreedVars(emptyIntArray(), emptyIntArray())
        if (cancellation()) return empty
        val projection = if (problem.numFactors == 0) null else {
            LocalSearchProblem.adjacencyOccurrences(problem, cancellation) ?: return empty
        }
        return expandCluster(rng, problem, projection, cone[rng.nextInt(cone.size)], fraction, cancellation)
    }
}
