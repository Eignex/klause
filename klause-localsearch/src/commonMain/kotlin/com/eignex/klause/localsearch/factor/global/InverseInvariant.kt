package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.GLOBAL_MOVE_ATTEMPT_STRIDE
import com.eignex.klause.factor.global.GLOBAL_STRUCTURED_MOVE_CAP
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.factor.CountedInvariant
import com.eignex.klause.localsearch.factor.violationChange
import com.eignex.klause.solution.Move

internal class InverseInvariant(
    private val f: IntArray,
    private val g: IntArray,
    private val fOffset: Int,
    private val gOffset: Int,
) : CountedInvariant() {

    // f and g are the same list, so the constraint is the involution `f(f(x)) = x` and the generic
    // channel swap would write the shared variables twice.
    private val selfInverse: Boolean = fOffset == gOffset && f.contentEquals(g)

    private fun fValueToGIndex(j: Long): Long = j - gOffset

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.intPayload[factorId] = countBrokenPairs(state)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val current = state.assignment.intValue(intVar)
        if (current == newValue) return 0
        val after = simulateViolations(state, intVar, newValue)
        return state.violationChange(before = state.intPayload[factorId].toLong(), after = after.toLong())
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        state.intPayload[factorId] = countBrokenPairs(state)
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        for (i in f.indices) {
            val j = state.assignment.intValue(f[i])
            val gIdx = fValueToGIndex(j)
            if (gIdx !in g.indices) {
                val d = state.rootDomains[f[i]]
                val mid = ((d.min + d.max) / 2)
                if (mid in d && mid != j) sink.addChannelingIntSet(state, f[i], mid)
                return
            }
            val gVal = state.assignment.intValue(g[gIdx.toInt()])
            val fBack = i.toLong() + fOffset
            if (gVal != fBack) {
                val gd = state.rootDomains[g[gIdx.toInt()]]
                if (fBack in gd && fBack != gVal) sink.addChannelingIntSet(state, g[gIdx.toInt()], fBack)
                val gFwd = gVal - fOffset
                if (gFwd in 0 until g.size) {
                    val targetFwd = gFwd + gOffset
                    val fd = state.rootDomains[f[i]]
                    if (targetFwd in fd && targetFwd != j) sink.addChannelingIntSet(state, f[i], targetFwd)
                }
                val fd = state.rootDomains[f[i]]
                for (jPrime in g.indices) {
                    if (state.assignment.intValue(g[jPrime]) == fBack) {
                        val tgt = jPrime.toLong() + gOffset
                        if (tgt in fd && tgt != j) {
                            sink.addChannelingIntSet(state, f[i], tgt)
                            break
                        }
                    }
                }
                return
            }
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (selfInverse) {
            proposeInvolutionMoves(state, sink)
            return
        }
        val n = f.size
        if (n < 2) return
        attemptMoves(GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) {
            val i1 = state.rng.nextInt(n)
            val i2 = state.rng.nextInt(n)
            if (i1 == i2) return@attemptMoves false
            val a = state.assignment.intValue(f[i1])
            val b = state.assignment.intValue(f[i2])
            if (a == b) return@attemptMoves false
            val gIdxA = fValueToGIndex(a)
            val gIdxB = fValueToGIndex(b)
            if (gIdxA !in g.indices || gIdxB !in g.indices) return@attemptMoves false
            val gA = g[gIdxA.toInt()]
            val gB = g[gIdxB.toInt()]
            val newGA = i2.toLong() + fOffset
            val newGB = i1.toLong() + fOffset
            if (b !in state.rootDomains[f[i1]]) return@attemptMoves false
            if (a !in state.rootDomains[f[i2]]) return@attemptMoves false
            if (newGA !in state.rootDomains[gA]) return@attemptMoves false
            if (newGB !in state.rootDomains[gB]) return@attemptMoves false
            sink.addCompound(
                listOf(
                    Move.IntSet(f[i1], b),
                    Move.IntSet(f[i2], a),
                    Move.IntSet(gA, newGA),
                    Move.IntSet(gB, newGB),
                ),
            )
            true
        }
    }

    // Each move recombines the pairing into another involution: transpose two fixed points, split a
    // transposition, or recombine two transpositions `(a,a'), (b,b') -> (a,b), (a',b')`.
    private fun proposeInvolutionMoves(state: LocalSearchState, sink: MoveSink) {
        val n = f.size
        if (n < 2) return
        attemptMoves(GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) {
            val a = state.rng.nextInt(n)
            val paLong = state.assignment.intValue(f[a]) - gOffset
            val b = state.rng.nextInt(n)
            val pbLong = state.assignment.intValue(f[b]) - gOffset
            if (paLong !in 0 until n || pbLong !in 0 until n) return@attemptMoves false
            val pa = paLong.toInt()
            val pb = pbLong.toInt()
            when {
                pa == a && pb == b && a != b -> emitInvolution(state, sink, intArrayOf(a, b), intArrayOf(b, a))

                pa != a && pb != b && b != a && b != pa && pb != a && pb != pa ->
                    emitInvolution(state, sink, intArrayOf(a, b, pa, pb), intArrayOf(b, a, pb, pa))

                pa != a -> emitInvolution(state, sink, intArrayOf(a, pa), intArrayOf(a, pa))

                else -> false
            }
        }
    }

    private fun emitInvolution(state: LocalSearchState, sink: MoveSink, indices: IntArray, targets: IntArray): Boolean {
        val parts = ArrayList<Move>(indices.size)
        for (k in indices.indices) {
            val v = f[indices[k]]
            val value = targets[k].toLong() + gOffset
            if (value !in state.rootDomains[v]) return false
            parts.add(Move.IntSet(v, value))
        }
        sink.addCompound(parts)
        return true
    }

    private fun countBrokenPairs(state: LocalSearchState): Int = simulateViolations(state, intVar = -1, newValue = 0L)

    private fun simulateViolations(state: LocalSearchState, intVar: Int, newValue: Long): Int =
        brokenPairs(state, f, g, fOffset, gOffset, intVar, newValue) +
            brokenPairs(state, g, f, gOffset, fOffset, intVar, newValue)
}

// The entries of `from` that `to` does not map back, with `intVar` read as `newValue`.
internal fun brokenPairs(
    state: LocalSearchState, from: IntArray, to: IntArray, fromOffset: Int, toOffset: Int,
    intVar: Int, newValue: Long,
): Int {
    var bad = 0
    for (i in from.indices) {
        val j = if (from[i] == intVar) newValue else state.assignment.intValue(from[i])
        val target = j - toOffset
        if (target !in to.indices) {
            bad++
            continue
        }
        val back = to[target.toInt()]
        val backValue = if (back == intVar) newValue else state.assignment.intValue(back)
        if (backValue != i.toLong() + fromOffset) bad++
    }
    return bad
}
