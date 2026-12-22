package com.eignex.klause.meta.alns

import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchProblem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet
import kotlin.random.Random

// What an Alns needs to minimize an objective known only by its score: the scorer, the values of the points the run
// holds and neighbourhoods drawn from the variables the score reads. The engines are handed the same scorer, so a
// point has one value wherever it was found.
internal class ScoredAlns(
    val objective: Objective,
    problem: BakedProblem,
    sweep: DefinitionalSweep? = null,
) {
    val scorer = ObjectiveScorer.of(objective, problem.semantics)

    // A score can be costly, so points the engines valued and points the run holds are not scored again. Held by
    // identity; an entry that has aged out is valued again. An objective is stable only within one solve, so each run
    // starts empty.
    private val held = arrayOfNulls<Valued>(HELD_POINTS)
    private var nextHeld = 0

    // Without a support naming discrete variables, the support neighbourhoods would repeat the blind ones.
    val destroyOperators: List<DestroyOperator> = run {
        val cone = scorer.support?.let { readVariables(problem, it, sweep) }
        if (cone == null || cone.isEmpty()) listOf(DestroyOperator.Random, DestroyOperator.AdjacencyRelated)
        else listOf(DestroyOperator.Random, SupportDraw(cone), DestroyOperator.AdjacencyRelated, SupportCluster(cone))
    }

    // Called as a search starts; the slices of one search share what it holds.
    fun beginRun() = held.fill(null)

    // The canonical score, infinite when the objective refuses the sample so that a refused point never leads.
    fun score(sample: Sample): ObjectiveScore {
        for (entry in held) if (entry != null && entry.sample === sample) return entry.score
        return (scorer.incumbentScore(sample) ?: ObjectiveScore.NONE).also { hold(sample, it) }
    }

    // Keeps the value an engine gave the point it returned.
    fun hold(result: MinimizeResult) {
        if (result !is MinimizeResult.WithSample) return
        val exact = result.exactObjective
        if (exact != null) hold(result.sample, ObjectiveScore.exact(exact))
        else if (!scorer.exact) hold(result.sample, ObjectiveScore.binary64(result.objective))
    }

    private fun hold(sample: Sample, score: ObjectiveScore) {
        held[nextHeld] = Valued(sample, score)
        nextHeld = (nextHeld + 1) % held.size
    }

    private class Valued(val sample: Sample, val score: ObjectiveScore)

    companion object {
        private const val HELD_POINTS = 4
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
        val empty = FreedVars(emptyIntArray(), emptyIntArray())
        if (cancellation()) return empty
        val projection = if (problem.numFactors == 0) null else {
            LocalSearchProblem.adjacencyOccurrences(problem, cancellation) ?: return empty
        }
        return expandCluster(rng, problem, projection, cone[rng.nextInt(cone.size)], fraction, cancellation)
    }
}
