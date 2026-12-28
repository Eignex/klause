package com.eignex.klause.factor.table

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.table.internals.positionsByVariable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

internal class RegularInvariant(
    private val seq: IntArray,
    private val numStates: Int,
    private val alphabetSize: Int,
    private val transitions: LongArray,
    private val q0: Int,
    private val accepting: IntArray,
) : Invariant {

    private val acceptingSet: IntHashSet = buildAcceptingSet(accepting)

    // A variable repeated across positions falls back to a full DP recompute.
    private val positionsByVar: MutableIntObjectMap<IntArray> = positionsByVariable(seq)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val st = state.refPayload[factorId] as? RegularLsState ?: RegularLsState(seq.size, numStates).also {
            state.refPayload[factorId] = it
        }
        rebuild(state, st)
        state.factorDegree[factorId] = compressViolation(st.distance.toLong(), state.violationSoftCap)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        !regularAccepts(state, seq, q0, transitions, numStates, alphabetSize, acceptingSet)

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val st = state.refPayload[factorId] as? RegularLsState ?: return fullDegree(state)
        return compressViolation(st.distance.toLong(), state.violationSoftCap)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val st = state.refPayload[factorId] as RegularLsState
        val newDist = distanceWith(state, st, intVar, newValue)
        return compressViolation(newDist.toLong(), state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        if (state.assignment.intValue(intVar) == oldValue) return 0
        // Apply runs once per accepted move, so it can afford a full forward/backward rebuild (O(n·Q·Σ)); that
        // keeps the per-candidate delta at O(Q·Σ).
        val before = state.factorDegree[factorId]
        val st = state.refPayload[factorId] as RegularLsState
        rebuild(state, st)
        return compressViolation(st.distance.toLong(), state.violationSoftCap) - before
    }

    private fun fullDegree(state: LocalSearchState): Int = compressViolation(
        acceptDistance { state.assignment.intValue(seq[it]) }.toLong(),
        state.violationSoftCap,
    )

    private fun rebuild(state: LocalSearchState, st: RegularLsState) {
        for (layer in st.forward) layer.fill(seq.size + 1)
        st.forward[0][q0] = 0
        for (i in seq.indices) relaxForward(st.forward[i], st.forward[i + 1], state.assignment.intValue(seq[i]))
        regularBackwardLayers(st.backward, numStates, alphabetSize, transitions, acceptingSet) {
            state.assignment.intValue(seq[it])
        }
        st.distance = acceptingDistance(st.forward[seq.size])
    }

    // Lowers the distances in [next] to the best way over one transition from a state reached in [reached].
    private fun relaxForward(reached: IntArray, next: IntArray, symbol: Long) {
        val inf = seq.size + 1
        for (q in 1..numStates) {
            val base = reached[q]
            if (base >= inf) continue
            for (s in 1..alphabetSize) {
                val nq = regularDelta(transitions, numStates, alphabetSize, q, s.toLong())
                if (nq == 0) continue
                val cost = base + (if (s.toLong() == symbol) 0 else 1)
                if (cost < next[nq]) next[nq] = cost
            }
        }
    }

    // Min symbol changes that turn the word `symbolAt` spells into an accepted one, or seq.size + 1.
    private inline fun acceptDistance(symbolAt: (Int) -> Long): Int {
        val inf = seq.size + 1
        var reached = IntArray(numStates + 1) { inf }
        reached[q0] = 0
        for (i in seq.indices) {
            val next = IntArray(numStates + 1) { inf }
            relaxForward(reached, next, symbolAt(i))
            reached = next
        }
        return acceptingDistance(reached)
    }

    private fun distanceWith(state: LocalSearchState, st: RegularLsState, intVar: Int, newValue: Long): Int {
        val positions = positionsByVar[intVar]
        if (positions == null || positions.size != 1) {
            return acceptDistance {
                if (seq[it] == intVar) newValue else state.assignment.intValue(seq[it])
            }
        }
        val p = positions[0]
        val inf = seq.size + 1
        var best = inf
        for (q in 1..numStates) {
            val fq = st.forward[p][q]
            if (fq >= inf) continue
            for (s in 1..alphabetSize) {
                val nq = regularDelta(transitions, numStates, alphabetSize, q, s.toLong())
                if (nq == 0) continue
                val bq = st.backward[p + 1][nq]
                if (bq >= inf) continue
                val cand = fq + (if (s.toLong() == newValue) 0 else 1) + bq
                if (cand < best) best = cand
            }
        }
        return best
    }

    private fun acceptingDistance(last: IntArray): Int {
        var best = seq.size + 1
        for (q in accepting) if (q in 1..numStates && last[q] < best) best = last[q]
        return best
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (seq.isEmpty() || regularAccepts(state, seq, q0, transitions, numStates, alphabetSize, acceptingSet)) return
        val path = IntArray(seq.size + 1)
        path[0] = q0
        for (i in seq.indices) {
            state.checkScoringWork()
            val s = state.assignment.intValue(seq[i])
            val next = regularDelta(transitions, numStates, alphabetSize, path[i], s)
            if (next == 0) {
                forEachAlphabetCandidate(state, state.rootDomains[seq[i]]) { sym ->
                    if (sym != s && regularDelta(transitions, numStates, alphabetSize, path[i], sym) != 0) {
                        sink.addChannelingIntSet(state, seq[i], sym)
                    }
                }
                return
            }
            path[i + 1] = next
        }
        if (path[seq.size] !in acceptingSet) {
            val last = seq.size - 1
            val curLast = state.assignment.intValue(seq[last])
            forEachAlphabetCandidate(state, state.rootDomains[seq[last]]) { sym ->
                val target = regularDelta(transitions, numStates, alphabetSize, path[last], sym)
                if (sym != curLast && target in acceptingSet) sink.addChannelingIntSet(state, seq[last], sym)
            }
        }
    }

    // Only symbols in `1..alphabetSize` have transitions, so restrict wide domains to that range.
    private inline fun forEachAlphabetCandidate(
        state: LocalSearchState,
        domain: IntDomain,
        action: (Long) -> Unit,
    ) {
        val lo = maxOf(domain.min, 1L)
        val hi = minOf(domain.max, alphabetSize.toLong())
        if (lo > hi) return
        val rangeCount = hi - lo + 1L
        if (domain.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null && domain.valueCount <= rangeCount) {
            domain.forEachCandidate(state) { sym -> if (sym in lo..hi) action(sym) }
            return
        }
        if (rangeCount <= DEFAULT_DOMAIN_WALK_CAP) {
            var sym = lo
            while (sym <= hi) {
                state.checkScoringWork()
                if (sym in domain) action(sym)
                sym++
            }
            return
        }
        state.checkScoringWork()
        if (lo in domain) action(lo)
        state.checkScoringWork()
        if (hi in domain) action(hi)
        repeat(state.tuning.wideDomainDraws) {
            state.checkScoringWork()
            val candidate = domain.clamp(state.rng.nextLong(lo, hi + 1L))
            if (candidate in lo..hi) action(candidate)
        }
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val n = seq.size
        val path = IntArray(n + 1)
        path[0] = q0
        for (i in 0 until n) {
            path[i + 1] = regularDelta(transitions, numStates, alphabetSize, path[i], state.assignment.intValue(seq[i]))
            if (path[i + 1] == 0) return
        }
        attemptMoves(AUTOMATON_STRUCTURED_MOVE_CAP, AUTOMATON_MOVE_ATTEMPT_STRIDE) {
            val i = state.rng.nextInt(n)
            val cur = state.assignment.intValue(seq[i])
            val q = path[i]
            val nq = path[i + 1]
            val d = state.rootDomains[seq[i]]
            var pick = -1
            var seen = 0
            for (s in 1..alphabetSize) {
                state.checkScoringWork()
                if (s.toLong() == cur || s.toLong() !in d ||
                    regularDelta(transitions, numStates, alphabetSize, q, s.toLong()) != nq
                ) {
                    continue
                }
                seen++
                if (state.rng.nextInt(seen) == 0) pick = s
            }
            if (pick == -1) return@attemptMoves false
            sink.addChannelingIntSet(state, seq[i], pick.toLong())
            true
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        val n = seq.size
        val fwd = Array(n + 1) { BooleanArray(numStates + 1) }
        fwd[0][q0] = true
        for (i in 0 until n) {
            for (q in 1..numStates) {
                if (!fwd[i][q]) continue
                for (s in 1..alphabetSize) {
                    if (!regularSymbolAllowed(state, seq, i, s)) continue
                    val nq = regularDelta(transitions, numStates, alphabetSize, q, s.toLong())
                    if (nq != 0) fwd[i + 1][nq] = true
                }
            }
        }
        var target = -1
        for (q in accepting) {
            if (q in 1..numStates && fwd[n][q]) {
                target = q
                break
            }
        }
        if (target == -1) return false
        val chosen = IntArray(n)
        var t = target
        for (i in n - 1 downTo 0) {
            var fq = -1
            var fs = -1
            outer@ for (q in 1..numStates) {
                if (!fwd[i][q]) continue
                for (s in 1..alphabetSize) {
                    if (!regularSymbolAllowed(state, seq, i, s)) continue
                    if (regularDelta(transitions, numStates, alphabetSize, q, s.toLong()) == t) {
                        fq = q
                        fs = s
                        break@outer
                    }
                }
            }
            if (fq == -1) return false
            chosen[i] = fs
            t = fq
        }
        for (i in 0 until n) {
            if (!state.assumptions.isFrozenInt(seq[i])) state.assignment.setInt(seq[i], chosen[i].toLong())
        }
        return true
    }
}

internal fun buildAcceptingSet(accepting: IntArray): IntHashSet {
    val s = IntHashSet(accepting.size)
    for (q in accepting) s.add(q)
    return s
}

internal fun regularDelta(transitions: LongArray, numStates: Int, alphabetSize: Int, stateQ: Int, symbol: Long): Int {
    if (stateQ < 1 || stateQ > numStates) return 0
    if (symbol < 1 || symbol > alphabetSize) return 0
    return transitions[(stateQ - 1) * alphabetSize + (symbol - 1).toInt()].toInt()
}

internal fun regularAccepts(
    state: LocalSearchState,
    seq: IntArray,
    q0: Int,
    transitions: LongArray,
    numStates: Int,
    alphabetSize: Int,
    acceptingSet: IntHashSet,
): Boolean {
    var q = q0
    for (i in seq.indices) {
        q = regularDelta(transitions, numStates, alphabetSize, q, state.assignment.intValue(seq[i]))
        if (q == 0) return false
    }
    return q in acceptingSet
}

internal fun regularSymbolAllowed(state: LocalSearchState, seq: IntArray, i: Int, s: Int): Boolean {
    val v = seq[i]
    return if (state.assumptions.isFrozenInt(v)) {
        state.assignment.intValue(v) == s.toLong()
    } else {
        s.toLong() in state.rootDomains[v]
    }
}

// Kept so a single-symbol move recombines one column in O(Q·Σ) instead of resweeping the DP.
private class RegularLsState(n: Int, numStates: Int) {
    // `forward(i)(q)`: min symbol changes over positions `0 until i` to reach `q` from `q0`.
    val forward = Array(n + 1) { IntArray(numStates + 1) }
    val backward = Array(n + 1) { IntArray(numStates + 1) }
    var distance = 0
}

// `backward(i)(q)`: min symbol changes over positions `i until n` to drive `q` to an accepting state.
private inline fun regularBackwardLayers(
    bwd: Array<IntArray>,
    numStates: Int,
    alphabetSize: Int,
    transitions: LongArray,
    acceptingSet: IntHashSet,
    getSym: (Int) -> Long,
) {
    val n = bwd.lastIndex
    val inf = n + 1
    for (layer in bwd) layer.fill(inf)
    for (q in 1..numStates) if (q in acceptingSet) bwd[n][q] = 0
    for (i in n - 1 downTo 0) {
        val cur = getSym(i)
        for (q in 1..numStates) {
            var best = inf
            for (s in 1..alphabetSize) {
                val nq = regularDelta(transitions, numStates, alphabetSize, q, s.toLong())
                if (nq == 0) continue
                val c = (if (s.toLong() == cur) 0 else 1) + bwd[i + 1][nq]
                if (c < best) best = c
            }
            bwd[i][q] = best
        }
    }
}
