package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.VariableJumpInvariant
import com.eignex.klause.localsearch.weightedNetDeltaAt
import com.eignex.util.collections.IntHashSet

/**
 * Feasibility-Jump / ViolationLS candidate generation. Selects hot-spot jumps by the complete
 * weighted violation change of their coordinated assignments. B. Luteberget, G. Sartor, "Feasibility
 * Jump: an LP-free Lagrangian MIP heuristic", Mathematical Programming Computation 15, 2023,
 * https://doi.org/10.1007/s12532-023-00234-8; T. O. Davies, F. Didier, L. Perron, "ViolationLS:
 * Constraint-Based Local Search in CP-SAT", CPAIOR 2024, https://doi.org/10.1007/978-3-031-60597-0_16.
 *
 * Per call it samples up to [candidateVars] distinct variables from currently-violated factors across
 * Boolean, integer, and continuous coordinates and emits the best strictly-improving move for each:
 *  - bool var: searched variables offer a flip; maintained predicates offer inverse repairs.
 *  - int var: small domains are swept exactly; wide or open domains jump to exact breakpoints from
 *    incident linear constraints, plus local boundary probes and fallback samples up to [maxValueTries].
 *  - real var: jumps to exact breakpoints from incident linear constraints and finite bound endpoints.
 *
 * Each candidate is scored against the adaptive per-constraint weights without boxing primitive moves.
 */
class ArgminJump(
    /** Hot-spot variables sampled (and jumped) per [generate] call. */
    private val candidateVars: Int,
    /** Cap on domain values evaluated per int variable when the domain is wider than this. */
    private val maxValueTries: Int = DEFAULT_MAX_VALUE_TRIES,
) : MoveSource {
    init {
        require(candidateVars >= 1) { "candidateVars >= 1, got $candidateVars" }
        require(maxValueTries >= 1) { "maxValueTries >= 1, got $maxValueTries" }
    }

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Any
    override val pool: Pool = Pool.NoiseEligible

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        if (state.violated.isEmpty()) return
        val candidates = state.jumpSink
        candidates.setAssumptions(state.assumptions)
        candidates.setInvariants(state.invariants)
        candidates.setOwners(state.seeding.ownerInt)
        val nBool = state.problem.numBoolVars
        val nInt = state.problem.numIntVars
        val visited = IntHashSet()
        repeat(candidateVars) {
            val fid = state.violated.random(state.rng)
            val scope = state.problem.factors[fid]
            val reals = scope.variables.reals
            val sInt = scope.intVars.size
            val sBool = scope.boolVars.size
            val sReal = reals.size
            val total = sInt + sBool + sReal
            if (total == 0) return@repeat
            val pick = state.rng.nextInt(total)
            candidates.clear()
            when {
                pick < sInt -> {
                    val v = scope.intVars[pick]
                    if (!visited.add(nBool + v)) return@repeat
                    collectIntJumps(state, v, candidates)
                }
                pick < sInt + sBool -> {
                    val v = scope.boolVars[pick - sInt]
                    if (!visited.add(v)) return@repeat
                    candidates.addChannelingBoolFlip(state, v)
                }
                else -> {
                    val r = reals[pick - sInt - sBool]
                    if (!visited.add(nBool + nInt + r)) return@repeat
                    collectRealJumps(state, r, candidates)
                }
            }
            emitBestJump(state, candidates, sink)
        }
    }

    private fun collectIntJumps(state: LocalSearchState, v: Int, candidates: MoveSink) {
        val cur = state.assignment.intValue(v)
        val d = state.rootDomains[v]
        if (d.isFixed && d.min == cur) return
        val few = d.spanOrNull(maxValueTries.toLong())
        if (few != null) {
            for (idx in 0 until few.size) {
                val target = few.valueAt(idx)
                if (target != cur) candidates.addChannelingIntSet(state, v, target)
            }
            return
        }
        val occurrences = state.projection.intOccurrences[v]
        var emittedViolated = 0
        for (fid in occurrences) {
            if (emittedViolated >= maxValueTries) break
            if (!state.violated.contains(fid)) continue
            val jumpable = state.factors[fid] as? VariableJumpInvariant ?: continue
            val before = candidates.size
            jumpable.proposeIntJumps(state, fid, v, candidates)
            if (candidates.size > before) emittedViolated++
        }
        var emittedSatisfied = 0
        for (fid in occurrences) {
            if (emittedSatisfied >= MAX_SATISFIED_BREAKPOINTS) break
            if (state.violated.contains(fid)) continue
            val jumpable = state.factors[fid] as? VariableJumpInvariant ?: continue
            val before = candidates.size
            jumpable.proposeIntJumps(state, fid, v, candidates)
            if (candidates.size > before) emittedSatisfied++
        }
        if (0L != cur && 0L in d) candidates.addChannelingIntSet(state, v, 0L)
        if (cur > d.min) candidates.addChannelingIntSet(state, v, d.lower(cur))
        if (cur < d.max) candidates.addChannelingIntSet(state, v, d.higher(cur))
        if (d.min > BOUND_SENTINEL_MIN && d.min != cur) candidates.addChannelingIntSet(state, v, d.min)
        if (d.max < BOUND_SENTINEL_MAX && d.max != cur) candidates.addChannelingIntSet(state, v, d.max)
        val remaining = minOf(maxValueTries - candidates.size, FALLBACK_RANDOM_TRIES)
        if (remaining > 0) {
            repeat(remaining) {
                val target = state.randomIntValue(v)
                if (target != cur) candidates.addChannelingIntSet(state, v, target)
            }
        }
    }

    private fun collectRealJumps(state: LocalSearchState, r: Int, candidates: MoveSink) {
        val cur = state.assignment.realValue(r)
        val lo = state.problem.realLower[r]
        val hi = state.problem.realUpper[r]
        if (lo == hi && cur == lo) return
        val occurrences = state.projection.realOccurrences[r]
        var emittedViolated = 0
        for (fid in occurrences) {
            if (emittedViolated >= maxValueTries) break
            if (!state.violated.contains(fid)) continue
            val jumpable = state.factors[fid] as? VariableJumpInvariant ?: continue
            val before = candidates.size
            jumpable.proposeRealJumps(state, fid, r, candidates)
            if (candidates.size > before) emittedViolated++
        }
        var emittedSatisfied = 0
        for (fid in occurrences) {
            if (emittedSatisfied >= MAX_SATISFIED_BREAKPOINTS) break
            if (state.violated.contains(fid)) continue
            val jumpable = state.factors[fid] as? VariableJumpInvariant ?: continue
            val before = candidates.size
            jumpable.proposeRealJumps(state, fid, r, candidates)
            if (candidates.size > before) emittedSatisfied++
        }
        if (0.0 in lo..hi && 0.0 != cur) candidates.addRealSet(r, 0.0)
        if (lo.isFinite() && lo != cur) candidates.addRealSet(r, lo)
        if (hi.isFinite() && hi != cur) candidates.addRealSet(r, hi)
    }

    private fun emitBestJump(state: LocalSearchState, candidates: MoveSink, sink: MoveSink) {
        val total = candidates.size
        if (total == 0) return
        var bestIdx = -1
        var bestDelta = 0.0
        var ties = 0
        val primCount = candidates.primitiveCount
        for (i in 0 until total) {
            val delta = if (i < primCount) {
                state.weightedNetDeltaAt(candidates, i)
            } else {
                state.weightedNetDelta(candidates.compoundAt(i))
            }
            if (delta < bestDelta) {
                bestDelta = delta
                bestIdx = i
                ties = 1
            } else if (delta == bestDelta && bestIdx >= 0) {
                ties++
                if (state.rng.nextInt(ties) == 0) bestIdx = i
            }
        }
        if (bestIdx < 0) return
        if (bestIdx < primCount) {
            when {
                candidates.isIntSetAt(bestIdx) -> sink.addIntSet(
                    candidates.varIdAt(bestIdx), candidates.intValueAt(bestIdx),
                )
                candidates.isRealSetAt(bestIdx) -> sink.addRealSet(
                    candidates.varIdAt(bestIdx), candidates.realValueAt(bestIdx),
                )
                else -> sink.addBoolFlip(candidates.varIdAt(bestIdx))
            }
        } else {
            sink.addCompound(candidates.compoundAt(bestIdx).parts)
        }
    }

    /** Catalog identity and defaults. */
    companion object {
        /** Catalog id for this source. */
        val ID: MoveSourceId = MoveSourceId("argmin-jump")

        /** Default cap on domain values evaluated per wide-domain int variable. */
        const val DEFAULT_MAX_VALUE_TRIES: Int = 16

        private const val MAX_SATISFIED_BREAKPOINTS: Int = 8
        private const val FALLBACK_RANDOM_TRIES: Int = 6
        private const val BOUND_SENTINEL_MIN: Long = Long.MIN_VALUE / 2L
        private const val BOUND_SENTINEL_MAX: Long = Long.MAX_VALUE / 2L
    }
}
