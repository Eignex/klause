package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.FunctionalObjective
import com.eignex.klause.localsearch.LOCAL_SEARCH_OPERATION_BATCH
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OBJECTIVE_SEED_MAX_PROPOSALS
import com.eignex.klause.localsearch.ScoredObjectiveGuide
import com.eignex.klause.localsearch.WeightedClauseScoring
import com.eignex.klause.solver.objective.LinearObjective

/**
 * Objective-direction seed moves. Without it, a fully-satisfied state where no factor proposes a
 * structured move has zero candidates and the strategy returns null, spuriously restarting. This
 * seeds single-variable moves directly on the objective's decision variables:
 *  - [LinearObjective]: a rotating bounded batch of improving steps on nonzero-weight bool and int
 *    variables, each moved in the direction its coefficient says reduces the objective.
 *  - [FunctionalObjective]: Boolean leaf flips and geometric integer steps on a rotating bounded
 *    batch of searchable leaves (±1, ±2, ±4, … up to ±4096, plus the domain endpoints). Its gradient
 *    lives in `deltaIfApplied`, so a spread of jump sizes is seeded and the scoring keeps the best.
 *  - weighted clauses: flips on the source variables that occur in a priced clause.
 *  - an objective known only by its score: flips and geometric steps on the searched variables it may read, real
 *    columns included, which also slide along the rows that hold them.
 *  - other objective shapes: nothing (no per-var direction without inspecting the shape).
 *
 * [Phase.Feasible]: the objective gradient only matters at `cost == 0`.
 */
class ObjectiveSeed : MoveSource {

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Feasible
    override val pool: Pool = Pool.NoiseEligible

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        when (val obj = state.shaping.objective ?: return) {
            is LinearObjective -> generateLinearBatch(state, sink, obj)

            is FunctionalObjective -> generateFunctionalBatch(state, sink, obj)

            is WeightedClauseScoring -> generateWeightedBatch(state, sink, obj.variables)

            is ScoredObjectiveGuide -> generateScoredBatch(state, sink, obj)

            else -> { /* no per-var direction without inspecting the objective shape */ }
        }
    }

    private fun generateLinearBatch(state: LocalSearchState, sink: MoveSink, obj: LinearObjective) {
        val boolVars = state.shaping.objectiveBoolVars
        val intVars = state.shaping.objectiveIntVars
        val size = boolVars.size + intVars.size
        if (size == 0) return
        val boolWeights = obj.boolWeightValues
        val intCoefficients = obj.intCoefficientValues
        var cursor = state.shaping.proposalLeafCursor % size
        var emitted = 0
        var scanned = 0
        while (scanned < size && emitted < OBJECTIVE_SEED_MAX_PROPOSALS) {
            state.checkScoringWork()
            val index = cursor
            cursor = if (cursor + 1 == size) 0 else cursor + 1
            scanned++
            val before = sink.size
            if (index < boolVars.size) {
                val v = boolVars[index]
                val w = boolWeights[v]
                val cur = state.assignment.boolValue(v)
                if ((w > 0L && cur) || (w < 0L && !cur)) {
                    sink.addChannelingBoolFlip(state, v)
                }
            } else {
                val v = intVars[index - boolVars.size]
                val c = intCoefficients[v]
                val cur = state.assignment.intValue(v)
                val d = state.rootDomains[v]
                if (c > 0L && cur > d.min) {
                    sink.addChannelingIntSet(state, v, d.lower(cur))
                } else if (c < 0L && cur < d.max) {
                    sink.addChannelingIntSet(state, v, d.higher(cur))
                }
            }
            if (sink.size > before) emitted++
        }
        state.shaping.proposalLeafCursor = cursor
    }

    private fun generateFunctionalBatch(state: LocalSearchState, sink: MoveSink, obj: FunctionalObjective) {
        val bools = obj.boolLeafVars
        val ints = obj.leafVars
        val size = bools.size + ints.size
        if (size == 0) return
        if (size <= OBJECTIVE_SEED_MAX_PROPOSALS) {
            for (v in bools) sink.addBoolFlip(v)
            for (v in ints) addSteps(state, sink, v)
            return
        }
        var cursor = state.shaping.proposalLeafCursor % size
        var emitted = 0
        var scanned = 0
        while (scanned < size && emitted < OBJECTIVE_SEED_MAX_PROPOSALS) {
            state.checkScoringWork()
            val index = cursor
            cursor = if (cursor + 1 == size) 0 else cursor + 1
            scanned++
            val before = sink.size
            if (index < bools.size) {
                sink.addBoolFlip(bools[index])
            } else {
                addSteps(state, sink, ints[index - bools.size])
            }
            if (sink.size > before) emitted++
        }
        state.shaping.proposalLeafCursor = cursor
    }

    // Pure ±1 steps descend a wide-domain coordinate objective far too slowly.
    private fun addSteps(state: LocalSearchState, sink: MoveSink, v: Int) {
        // The sink would drop a frozen, defined or foreign-owned target only after synthesis.
        if (!sink.allowsInt(v)) return
        val cur = state.assignment.intValue(v)
        val d = state.rootDomains[v]
        val maxStep = state.tuning.objectiveSeedMaxStep.toLong()
        var step = 1L
        while (step <= maxStep) {
            val up = cur + step
            val upOverflow = up < cur
            val down = cur - step
            val downUnderflow = down > cur
            if (!upOverflow && up in d) sink.addChannelingIntSet(state, v, up)
            if (!downUnderflow && down in d) sink.addChannelingIntSet(state, v, down)
            if ((upOverflow || up > d.max) && (downUnderflow || down < d.min)) break
            step = step shl 1
        }
        if (cur != d.min) sink.addChannelingIntSet(state, v, d.min)
        if (cur != d.max) sink.addChannelingIntSet(state, v, d.max)
    }

    // Every proposal costs an objective call, so a wide model proposes a rotating window of its variables per pick.
    private fun generateScoredBatch(state: LocalSearchState, sink: MoveSink, guide: ScoredObjectiveGuide) {
        val bools = guide.boolVars
        val ints = guide.intVars
        val reals = guide.realVars
        val size = bools.size + ints.size + reals.size
        if (reals.isNotEmpty()) guide.realMoves.beginPick()
        repeat(minOf(size, LOCAL_SEARCH_OPERATION_BATCH)) {
            state.checkScoringWork()
            val index = state.shaping.proposalLeafCursor % size
            state.shaping.proposalLeafCursor = (index + 1) % size
            val integer = index - bools.size
            when {
                integer < 0 -> sink.addChannelingBoolFlip(state, bools[index])
                integer < ints.size -> addScoredSteps(state, sink, ints[integer])
                else -> guide.realMoves.propose(sink, reals[integer - ints.size])
            }
        }
        if (reals.isNotEmpty()) guide.realMoves.proposeTogether(sink)
    }

    private fun addScoredSteps(state: LocalSearchState, sink: MoveSink, v: Int) {
        addSteps(state, sink, v)
        if (!sink.allowsInt(v)) return
        // The geometric ladder can step over every neighbour of a value in a domain with holes.
        val cur = state.assignment.intValue(v)
        val d = state.rootDomains[v]
        if (cur < d.max && cur + 1 !in d) sink.addChannelingIntSet(state, v, d.higher(cur))
        if (cur > d.min && cur - 1 !in d) sink.addChannelingIntSet(state, v, d.lower(cur))
    }

    private fun generateWeightedBatch(state: LocalSearchState, sink: MoveSink, variables: IntArray) {
        repeat(minOf(variables.size, LOCAL_SEARCH_OPERATION_BATCH)) {
            state.checkScoringWork()
            val index = state.shaping.proposalLeafCursor % variables.size
            state.shaping.proposalLeafCursor = (index + 1) % variables.size
            sink.addBoolFlip(variables[index])
        }
    }

    /** Catalog identity. */
    companion object {
        /** Catalog id for this source. */
        val ID: MoveSourceId = MoveSourceId("objective-seed")
    }
}
