package com.eignex.klause.factor.global

import com.eignex.klause.factor.RescoredInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.firstCandidate
import com.eignex.klause.localsearch.randomCandidate

internal class ValuePrecedeChainInvariant(
    values: LongArray,
    xs: IntArray,
    covered: Boolean = false,
) : RescoredInvariant() {

    private val spec = ValuePrecedeChainSpec(values, xs, covered)
    private val uniqueXs = spec.uniqueXs
    private val activeValues = spec.activeValues
    private val forbiddenSet = spec.forbiddenSet
    private val valueToRank = spec.valueToRank
    private val covered = spec.covered
    private val m = activeValues.size

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (spec.unsatisfiable || uniqueXs.isEmpty()) return
        var seen = 0
        var lastAdvance = -1
        var badPos = -1
        var badRank = -1
        var badSeen = 0
        for (i in uniqueXs.indices) {
            state.checkScoringWork()
            val value = state.assignment.intValue(uniqueXs[i])
            if (forbiddenSet.contains(value)) {
                badPos = i
                badRank = -1
                badSeen = seen
                break
            }
            val rank = valueToRank.getOrDefault(value, -1)
            if (rank == seen) {
                seen++
                lastAdvance = i
            } else if (rank > seen) {
                badPos = i
                badRank = rank
                badSeen = seen
                break
            }
        }
        if (badPos >= 0) {
            proposeBadPositionRepairs(state, sink, badPos, badRank, badSeen)
            return
        }
        if (covered && seen < m) {
            val missing = activeValues[seen]
            for (i in (lastAdvance + 1) until uniqueXs.size) {
                state.checkScoringWork()
                val v = uniqueXs[i]
                if (missing in state.rootDomains[v] && state.assignment.intValue(v) != missing) {
                    sink.addChannelingIntSet(state, v, missing)
                    break
                }
            }
        }
    }

    private fun proposeBadPositionRepairs(
        state: LocalSearchState,
        sink: MoveSink,
        badPos: Int,
        badRank: Int,
        badSeen: Int,
    ) {
        val badVar = uniqueXs[badPos]
        val badDom = state.rootDomains[badVar]
        val badVal = state.assignment.intValue(badVar)
        if (badSeen < m) {
            val next = activeValues[badSeen]
            if (next != badVal && next in badDom) {
                sink.addChannelingIntSet(state, badVar, next)
            }
        }
        for (cand in longArrayOf(badDom.min, badDom.max)) {
            if (cand != badVal && !forbiddenSet.contains(cand) && valueToRank.getOrDefault(cand, -1) <= badSeen) {
                sink.addChannelingIntSet(state, badVar, cand)
                break
            }
        }
        if (badRank > badSeen && badSeen < m) {
            val needed = activeValues[badSeen]
            for (i in 0..badPos) {
                state.checkScoringWork()
                val v = uniqueXs[i]
                if (needed in state.rootDomains[v] && state.assignment.intValue(v) != needed) {
                    sink.addChannelingIntSet(state, v, needed)
                    break
                }
            }
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (uniqueXs.isEmpty()) return
        attemptMoves(GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) {
            state.checkScoringWork()
            val i = state.rng.nextInt(uniqueXs.size)
            val v = uniqueXs[i]
            val cur = state.assignment.intValue(v)
            val pick = state.rootDomains[v].randomCandidate(state) { w ->
                w != cur && !forbiddenSet.contains(w) && valueToRank.getOrDefault(w, -1) <= i
            }
            sink.addChannelingIntSet(state, v, pick ?: return@attemptMoves false)
            true
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        if (spec.unsatisfiable) return false
        if (covered) return seedCovered(state)
        var seen = 0
        for (i in uniqueXs.indices) {
            state.checkScoringWork()
            val v = uniqueXs[i]
            if (state.assumptions.isFrozenInt(v)) {
                val cur = state.assignment.intValue(v)
                if (forbiddenSet.contains(cur)) return false
                val rank = valueToRank.getOrDefault(cur, -1)
                if (rank > seen) return false
                if (rank == seen) seen++
                continue
            }
            val limit = seen
            val pick = state.rootDomains[v].firstCandidate(state) { w ->
                !forbiddenSet.contains(w) && valueToRank.getOrDefault(w, -1) <= limit
            } ?: return false
            state.assignment.setInt(v, pick)
            if (valueToRank.getOrDefault(pick, -1) == seen) seen++
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun seedCovered(state: LocalSearchState): Boolean {
        val n = uniqueXs.size
        val minNeed = IntArray(n + 1)
        var b = m
        minNeed[n] = b
        for (i in n - 1 downTo 0) {
            state.checkScoringWork()
            val v = uniqueXs[i]
            if (state.assumptions.isFrozenInt(v)) {
                val cur = state.assignment.intValue(v)
                if (forbiddenSet.contains(cur)) return false
                val rank = valueToRank.getOrDefault(cur, -1)
                if (b > 0 && rank == b - 1) {
                    b--
                } else if (rank > b) {
                    b = rank
                }
            } else if (b > 0 && activeValues[b - 1] in state.rootDomains[v]) {
                b--
            }
            minNeed[i] = b
        }
        if (minNeed[0] > 0) return false
        var seen = 0
        for (i in 0 until n) {
            state.checkScoringWork()
            val v = uniqueXs[i]
            if (state.assumptions.isFrozenInt(v)) {
                val cur = state.assignment.intValue(v)
                val rank = valueToRank.getOrDefault(cur, -1)
                if (rank > seen) return false
                if (rank == seen) seen++
                continue
            }
            val dom = state.rootDomains[v]
            val pick = if (seen < minNeed[i + 1]) {
                val target = activeValues[seen]
                if (target !in dom) return false
                target
            } else if (seen < m && activeValues[seen] in dom) {
                activeValues[seen]
            } else {
                val limit = seen
                dom.firstCandidate(state) { w ->
                    !forbiddenSet.contains(w) && valueToRank.getOrDefault(w, -1) <= limit
                } ?: return false
            }
            state.assignment.setInt(v, pick)
            if (valueToRank.getOrDefault(pick, -1) == seen) seen++
        }
        return seen == m
    }

    // Out-of-order and forbidden occurrences, plus uncovered chain values when `covered` is true.
    override fun score(state: LocalSearchState, changed: Int, value: Long): Int {
        if (spec.unsatisfiable) {
            return compressViolation(maxOf(1L, activeValues.size.toLong()), state.violationSoftCap)
        }
        var seen = 0
        var violations = 0L
        for (i in uniqueXs.indices) {
            val v = if (uniqueXs[i] == changed) value else state.assignment.intValue(uniqueXs[i])
            if (forbiddenSet.contains(v)) {
                violations++
            } else {
                val rank = valueToRank.getOrDefault(v, -1)
                if (rank == seen) {
                    seen++
                } else if (rank > seen) {
                    violations++
                }
            }
        }
        if (covered && seen < m) violations += (m - seen).toLong()
        return compressViolation(violations, state.violationSoftCap)
    }
}
