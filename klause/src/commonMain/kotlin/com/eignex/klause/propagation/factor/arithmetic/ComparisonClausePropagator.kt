package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.excludeIntValueImpl
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.tightenIntMaxImpl
import com.eignex.klause.propagation.tightenIntMinImpl

// Literal truth is read from live domains. Wakes on any change, since `=`/`≠` literals flip on interior removals.
// Keeps two persistent watch indices `(w0, w1)` so non-falsifying wakes finish in O(1) without trailing watches.
internal class ComparisonClausePropagator(
    private val vars: IntArray,
    private val ops: Array<LinearOp>,
    private val consts: LongArray,
) : Propagator {

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val scan = state.refPayload[factorId] as? Scan ?: Scan().also { state.refPayload[factorId] = it }
        scan.conflict = null
        val result = try {
            advance(state, factorId, scan)
        } catch (interrupted: FinitePropagationInterrupted) {
            scan.park(state)
            throw interrupted
        }
        scan.clearProgress()
        return result
    }

    @Suppress("ReturnCount")
    private fun advance(state: PropagationState, factorId: Int, scan: Scan): Boolean {
        if (vars.size == 1) {
            if (scan.phase == PHASE_WATCHES) {
                state.checkFiniteWork()
                when (status(state, 0)) {
                    ENTAILED -> return true
                    UNDECIDED -> scan.undecided = 0
                    else -> scan.undecided = -1
                }
                scan.phase = PHASE_REASON
            }
            return finish(state, factorId, scan)
        }
        if (scan.phase == PHASE_WATCHES) {
            if (checkWatches(state, scan)) return true
        } else if (scan.undecided >= 0) {
            // Narrowing preserves every false comparison. Only the surviving open literal can change while queued.
            when (status(state, scan.undecided)) {
                ENTAILED -> {
                    promoteEntailedWatch(scan, scan.undecided)
                    return true
                }

                FALSIFIED -> {
                    scan.undecided = -1
                    scan.reason = null
                    scan.written = 0
                    scan.phase = PHASE_SCAN
                }
            }
        }
        if (scan.phase == PHASE_SCAN && scanRemaining(state, scan)) return true
        return finish(state, factorId, scan)
    }

    @Suppress("ReturnCount")
    private fun checkWatches(state: PropagationState, scan: Scan): Boolean {
        state.checkFiniteWork()
        val s0 = status(state, scan.w0)
        if (s0 == ENTAILED) return true
        state.checkFiniteWork()
        val s1 = status(state, scan.w1)
        if (s1 == ENTAILED) {
            val tmp = scan.w0
            scan.w0 = scan.w1
            scan.w1 = tmp
            return true
        }
        if (s0 == UNDECIDED && s1 == UNDECIDED) return true
        scan.undecided = when {
            s0 == UNDECIDED -> scan.w0
            s1 == UNDECIDED -> scan.w1
            else -> -1
        }
        scan.next = 0
        scan.phase = PHASE_SCAN
        return false
    }

    @Suppress("ReturnCount")
    private fun scanRemaining(state: PropagationState, scan: Scan): Boolean {
        while (scan.next < vars.size) {
            val i = scan.next
            if (i == scan.w0 || i == scan.w1) {
                scan.next = i + 1
                continue
            }
            state.checkFiniteWork()
            scan.next = i + 1
            when (status(state, i)) {
                ENTAILED -> {
                    promoteEntailedWatch(scan, i)
                    return true
                }

                UNDECIDED -> {
                    if (scan.undecided >= 0) {
                        scan.w0 = scan.undecided
                        scan.w1 = i
                        return true
                    }
                    scan.undecided = i
                }
            }
        }
        scan.phase = PHASE_REASON
        return false
    }

    private fun promoteEntailedWatch(scan: Scan, entailed: Int) {
        if (scan.w0 == entailed) return
        if (scan.w1 == entailed) {
            scan.w1 = scan.w0
        }
        scan.w0 = entailed
    }

    @Suppress("ReturnCount")
    private fun finish(state: PropagationState, factorId: Int, scan: Scan): Boolean {
        val k = scan.undecided
        if (k >= 0) {
            val reason = when {
                !state.trackExplanations -> null
                state.currentLevel > 0 && state.undoLogging && factorId in 0 until state.totalFactorCount ->
                    state.lazyReason(intArrayOf(k), factorId)
                else -> buildReason(state, scan, k)
            }
            return enforce(state, k, reason)
        }
        if (!state.trackExplanations) return false
        val reason = buildReason(state, scan, -1)
        scan.park(state)
        scan.conflict = reason
        return false
    }

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        val skip = payload[0]
        val out = IntArray(vars.size - 1)
        var j = 0
        for (i in vars.indices) {
            if (i == skip) continue
            state.checkFiniteWork()
            out[j++] = falsifier(state, i)
        }
        return out
    }

    private fun buildReason(state: PropagationState, scan: Scan, skip: Int): IntArray {
        val size = if (skip < 0) vars.size else vars.size - 1
        val reason = scan.reason ?: IntArray(size).also { scan.reason = it }
        while (scan.written < reason.size) {
            state.checkFiniteWork()
            val i = scan.written
            reason[i] = falsifier(state, if (skip >= 0 && i >= skip) i + 1 else i)
            scan.written++
        }
        return reason
    }

    private fun enforce(state: PropagationState, k: Int, ant: IntArray?): Boolean {
        val v = vars[k]
        val c = consts[k]
        return when (ops[k]) {
            LinearOp.LE -> state.tightenIntMaxImpl(v, c, ant)
            LinearOp.GE -> state.tightenIntMinImpl(v, c, ant)
            LinearOp.EQ -> state.tightenIntMinImpl(v, c, ant) && state.tightenIntMaxImpl(v, c, ant)
            LinearOp.NE -> state.excludeIntValueImpl(v, c, ant)
        }
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        (state.refPayload[factorId] as? Scan)?.conflict

    private class Scan : Trailed {
        var w0 = 0
        var w1 = 1
        var phase = PHASE_WATCHES
        var next = 0
        var undecided = -1
        var reason: IntArray? = null
        var written = 0
        var conflict: IntArray? = null
        private var parked = false

        // Undo can widen domains. Invalidate the cursor without trailing the reason array or watch indices.
        fun park(state: PropagationState) {
            if (!parked && state.undoLogging) state.logReversible(this)
            parked = true
        }

        fun clearProgress() {
            phase = PHASE_WATCHES
            next = 0
            undecided = -1
            reason = null
            written = 0
            parked = false
        }

        override fun restore() {
            clearProgress()
            conflict = null
        }
    }

    // The negation of the domain fact that falsifies literal `i`, hence currently false.
    private fun falsifier(state: PropagationState, i: Int): Int {
        val v = vars[i]
        val c = consts[i]
        return when (ops[i]) {
            LinearOp.LE -> Lit.make(state.atomVarGe(v, c + 1), false)
            LinearOp.GE -> Lit.make(state.atomVarLe(v, c - 1), false)
            LinearOp.EQ -> Lit.make(state.atomVarEq(v, c), true)
            LinearOp.NE -> Lit.make(state.atomVarEq(v, c), false)
        }
    }

    private fun status(state: PropagationState, i: Int): Int {
        val d = state.intDomains[vars[i]]
        val c = consts[i]
        return when (ops[i]) {
            LinearOp.LE -> if (d.max <= c) {
                ENTAILED
            } else if (d.min > c) {
                FALSIFIED
            } else {
                UNDECIDED
            }

            LinearOp.GE -> if (d.min >= c) {
                ENTAILED
            } else if (d.max < c) {
                FALSIFIED
            } else {
                UNDECIDED
            }

            LinearOp.EQ -> if (d.min == c && d.max == c) {
                ENTAILED
            } else if (c !in d) {
                FALSIFIED
            } else {
                UNDECIDED
            }

            LinearOp.NE -> if (c !in d) {
                ENTAILED
            } else if (d.min == c && d.max == c) {
                FALSIFIED
            } else {
                UNDECIDED
            }
        }
    }

    private companion object {
        const val ENTAILED = 0
        const val FALSIFIED = 1
        const val UNDECIDED = 2
        const val PHASE_WATCHES = 0
        const val PHASE_SCAN = 1
        const val PHASE_REASON = 2
    }
}
