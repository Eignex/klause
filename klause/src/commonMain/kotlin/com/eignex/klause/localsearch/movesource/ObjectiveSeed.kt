package com.eignex.klause.localsearch.movesource

import com.eignex.klause.factor.arithmetic.LinearInvariant
import com.eignex.klause.factor.circuit.SuccessorCycleInvariant
import com.eignex.klause.factor.global.AllDifferentInvariant
import com.eignex.klause.factor.global.InverseInvariant
import com.eignex.klause.factor.global.SymmetricAllDifferentInvariant
import com.eignex.klause.localsearch.LOCAL_SEARCH_OPERATION_BATCH
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.WeightedClauseScoring
import com.eignex.klause.solver.objective.FunctionalObjective
import com.eignex.klause.solver.objective.LinearObjective

/**
 * Objective-direction seed moves. Without it, a fully-satisfied state where no factor proposes a
 * structured move has zero candidates and the strategy returns null, spuriously restarting. This
 * seeds single-variable moves directly on the objective's decision variables:
 *  - [LinearObjective]: a step to the adjacent domain value of each nonzero-weight int var in the
 *    direction its coefficient says reduces the objective, plus a flip on each nonzero-weight bool.
 *  - [FunctionalObjective]: Boolean leaf flips and geometric integer steps on the searchable leaves
 *    (±1, ±2, ±4, … up to ±4096, plus the domain endpoints). Its gradient lives in `deltaIfApplied`,
 *    so a spread of jump sizes is seeded and the scoring keeps the best.
 *  - weighted clauses: flips on the source variables that occur in a priced clause.
 *  - other objective shapes: nothing (no per-var direction without inspecting the shape).
 *
 * [Phase.Feasible]: the objective gradient only matters at `cost == 0`.
 */
class ObjectiveSeed : MoveSource {

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Feasible
    override val pool: Pool = Pool.NoiseEligible

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        when (val obj = state.shaping.proposalSeeds ?: state.shaping.objective ?: return) {
            is LinearObjective -> generateLinear(state, sink, obj)
            is FunctionalObjective -> generateFunctional(state, sink, obj)
            is WeightedClauseScoring -> generateWeightedBatch(state, sink, obj.variables)
            else -> { /* no per-var direction without inspecting the objective shape */ }
        }
    }

    private fun generateLinear(state: LocalSearchState, sink: MoveSink, obj: LinearObjective) {
        for (v in obj.boolWeightValues.indices) {
            if (obj.boolWeightValues[v] == 0L) continue
            sink.addChannelingBoolFlip(state, v)
        }
        for (v in obj.intCoefficientValues.indices) {
            if (obj.intCoefficientValues[v] == 0L) continue
            val gate = if (state.invariants?.isDefinedInt(v) == true) 0 else singleIntGate(state, v)
            if (gate < 0) continue
            val cur = state.assignment.intValue(v)
            val d = state.rootDomains[v]
            if (obj.intCoefficientValues[v] > 0 && cur > d.min) {
                offerIntTarget(state, sink, v, d.lower(cur), gate)
            }
            if (obj.intCoefficientValues[v] < 0 && cur < d.max) {
                offerIntTarget(state, sink, v, d.higher(cur), gate)
            }
        }
    }

    private fun generateFunctional(state: LocalSearchState, sink: MoveSink, obj: FunctionalObjective) {
        if (state.shaping.boundedProposalLeaves) {
            generateLeafBatch(state, sink, obj)
            return
        }
        for (v in obj.boolLeafVars) sink.addBoolFlip(v)
        // Pure ±1 steps descend a wide-domain coordinate objective far too slowly.
        for (v in obj.leafVars) {
            // The sink would drop a frozen, defined or foreign-owned target only after synthesis.
            if (!sink.allowsInt(v)) continue
            val gate = singleIntGate(state, v)
            if (gate < 0) continue
            val cur = state.assignment.intValue(v)
            val d = state.rootDomains[v]
            if (state.shaping.adjacentProposalSteps) {
                if (cur > d.min) offerIntTarget(state, sink, v, d.lower(cur), gate)
                if (cur < d.max) offerIntTarget(state, sink, v, d.higher(cur), gate)
                continue
            }
            var step = 1
            while (step <= OBJ_SEED_MAX_STEP) {
                val up = cur + step
                val down = cur - step
                if (up in d) offerIntTarget(state, sink, v, up, gate)
                if (down in d) offerIntTarget(state, sink, v, down, gate)
                if (up > d.max && down < d.min) break
                step = step shl 1
            }
            if (cur != d.min) offerIntTarget(state, sink, v, d.min, gate)
            if (cur != d.max) offerIntTarget(state, sink, v, d.max, gate)
        }
    }

    private fun generateWeightedBatch(state: LocalSearchState, sink: MoveSink, variables: IntArray) {
        repeat(minOf(variables.size, LOCAL_SEARCH_OPERATION_BATCH)) {
            state.checkScoringWork()
            val index = state.shaping.proposalLeafCursor % variables.size
            state.shaping.proposalLeafCursor = (index + 1) % variables.size
            sink.addBoolFlip(variables[index])
        }
    }

    private fun generateLeafBatch(state: LocalSearchState, sink: MoveSink, objective: FunctionalObjective) {
        val bools = objective.boolLeafVars
        val ints = objective.leafVars
        val count = bools.size + ints.size
        if (count == 0) return
        repeat(minOf(count, LEAVES_PER_PICK)) {
            state.checkScoringWork()
            val before = sink.size
            val index = state.shaping.proposalLeafCursor % count
            // Advance before synthesis so an interrupted expensive leaf cannot starve its successors.
            state.shaping.proposalLeafCursor = (index + 1) % count
            try {
                if (index < bools.size) {
                    sink.addBoolFlip(bools[index])
                } else {
                    generateIntLeaf(state, sink, ints[index - bools.size])
                }
            } finally {
                state.shaping.geometricProposalCandidates += sink.size - before
            }
        }
    }

    private fun generateIntLeaf(state: LocalSearchState, sink: MoveSink, v: Int) {
        if (!sink.allowsInt(v)) return
        val gate = singleIntGate(state, v)
        if (gate < 0) return
        val cur = state.assignment.intValue(v)
        val domain = state.rootDomains[v]
        var step = 1L
        while (step <= OBJ_SEED_MAX_STEP) {
            state.checkScoringWork()
            if (cur <= Long.MAX_VALUE - step && cur + step in domain) {
                offerIntTarget(state, sink, v, cur + step, gate)
            }
            if (cur >= Long.MIN_VALUE + step && cur - step in domain) {
                offerIntTarget(state, sink, v, cur - step, gate)
            }
            step = step shl 1
        }
        if (cur != domain.min) offerIntTarget(state, sink, v, domain.min, gate)
        if (cur != domain.max) offerIntTarget(state, sink, v, domain.max, gate)
    }

    private fun offerIntTarget(state: LocalSearchState, sink: MoveSink, v: Int, target: Long, gate: Int) {
        if (gate == 0 || !isAllDifferentTargetBlocked(state, v, target)) {
            sink.addChannelingIntSet(state, v, target)
        }
    }

    // Returns -1 when any satisfied global forbids every single-variable change on [v],
    // 1 when an unconditional all-different filters occupied targets, or 0 otherwise.
    private fun singleIntGate(state: LocalSearchState, v: Int): Int {
        if (state.cost != 0L) return 0
        val net = state.invariants
        var counterShifted = false
        var blockedAll = false
        var hasAllDifferent = false
        for (fid in state.projection.intOccurrences[v]) {
            when (val factor = state.factors[fid]) {
                is LinearInvariant -> if (factor.channelsIntCounterShift) {
                    counterShifted = true
                    break
                }
                is SuccessorCycleInvariant -> if (factor.blocksSingleIntChange(net)) blockedAll = true
                is InverseInvariant -> if (factor.blocksSingleIntChange(net)) blockedAll = true
                is SymmetricAllDifferentInvariant -> if (factor.blocksSingleIntChange(net)) blockedAll = true
                is AllDifferentInvariant -> if (factor.blocksSingleIntTargets(net)) hasAllDifferent = true
            }
        }
        return when {
            counterShifted -> 0
            blockedAll -> -1
            hasAllDifferent -> 1
            else -> 0
        }
    }

    private fun isAllDifferentTargetBlocked(state: LocalSearchState, v: Int, target: Long): Boolean {
        val net = state.invariants
        for (fid in state.projection.intOccurrences[v]) {
            val factor = state.factors[fid] as? AllDifferentInvariant ?: continue
            if (factor.blocksSingleIntTargets(net) && factor.blocksSingleIntTarget(state, fid, v, target)) {
                return true
            }
        }
        return false
    }

    /** Catalog identity. */
    companion object {
        /** Catalog id for this source. */
        val ID: MoveSourceId = MoveSourceId("objective-seed")

        /** Largest geometric step seeded per leaf var during functional-objective descent. */
        private const val OBJ_SEED_MAX_STEP = 4096
        private const val LEAVES_PER_PICK = 8
    }
}
