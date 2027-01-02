package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.RealMoves
import com.eignex.klause.localsearch.ScoredObjectiveGuide
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.util.collections.IntArrayList

/**
 * Feasible continuous manifold-following descent over real columns. Slides one free column (or a
 * random combination of visited free columns) together with every real column determined by active
 * linear equations and [com.eignex.klause.localsearch.ComputedReal] relations, bounded by variable
 * boxes and linear inequalities.
 *
 * [Phase.Feasible] and [Pool.ScoreOnly]: explores continuous ridges once all constraints hold,
 * without interfering with [ScoredObjectiveGuide] (which drives its own manifold moves).
 */
class ContinuousManifoldDescent(
    /** Real columns proposed per pick; `0` uses `LocalSearchTuning.continuousManifoldVarsPerPick`. */
    private val varsPerPick: Int = 0,
) : MoveSource {

    init {
        require(varsPerPick >= 0) { "varsPerPick >= 0, got $varsPerPick" }
    }

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Feasible
    override val pool: Pool = Pool.ScoreOnly

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        if (state.problem.numRealVars == 0) return
        val objective = state.shaping.objective
        if (objective is ScoredObjectiveGuide) return
        val cache = manifoldStateOf(state, objective)
        if (cache.support.isEmpty()) return
        val count = minOf(
            cache.support.size,
            if (varsPerPick > 0) varsPerPick else state.tuning.continuousManifoldVarsPerPick,
        )
        cache.moves.beginPick()
        repeat(count) {
            state.checkScoringWork()
            val idx = cache.cursor % cache.support.size
            cache.cursor = (idx + 1) % cache.support.size
            cache.moves.propose(sink, cache.support[idx])
        }
        cache.moves.proposeTogether(sink)
    }

    private fun manifoldStateOf(state: LocalSearchState, objective: Objective?): ContinuousManifoldState {
        val existing = state.continuousManifoldState as? ContinuousManifoldState
        if (existing != null && existing.objective === objective) return existing
        return ContinuousManifoldState.build(state, objective).also { state.continuousManifoldState = it }
    }

    /** Catalog identity and default-tuned factory. */
    companion object {
        /** Stable catalog identifier (`"continuous-manifold"`). */
        val ID: MoveSourceId = MoveSourceId("continuous-manifold")

        /** Default-configured manifold descent using `LocalSearchTuning.continuousManifoldVarsPerPick`. */
        fun tunedDefault(): ContinuousManifoldDescent = ContinuousManifoldDescent()
    }
}

private class ContinuousManifoldState(
    val objective: Objective?,
    val support: IntArray,
    val moves: RealMoves,
) {
    var cursor: Int = 0

    companion object {
        fun build(state: LocalSearchState, objective: Objective?): ContinuousManifoldState {
            val problem = state.problem
            val selected = IntArrayList()
            val coeffs = (objective as? LinearObjective)?.realCoefficientValues
            if (coeffs != null) {
                val limit = minOf(problem.numRealVars, coeffs.size)
                for (r in 0 until limit) {
                    if (coeffs[r] != 0.0 && coeffs[r].isFinite() && problem.realLower[r] < problem.realUpper[r]) {
                        selected.add(r)
                    }
                }
            }
            // When the objective names a defined real or carries no direct real weights, expose all movable reals
            // so manifold moves can slide free inputs that drive the objective indirectly.
            if (selected.size == 0 || hasOnlyDefined(state, selected)) {
                selected.clear()
                for (r in 0 until problem.numRealVars) {
                    if (problem.realLower[r] < problem.realUpper[r] && state.realDefiningFactor(r) < 0) {
                        selected.add(r)
                    }
                }
            }
            val support = selected.toIntArray()
            return ContinuousManifoldState(objective, support, RealMoves(state, support))
        }

        private fun hasOnlyDefined(state: LocalSearchState, vars: IntArrayList): Boolean {
            for (i in 0 until vars.size) {
                if (state.realDefiningFactor(vars[i]) < 0) return false
            }
            return true
        }
    }
}
