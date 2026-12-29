package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.excludeIntValueImpl
import com.eignex.klause.propagation.tightenIntMaxImpl
import com.eignex.klause.propagation.tightenIntMinImpl

// Literal truth is read from live domains. Wakes on any change, since `=`/`≠` literals flip on interior removals.
internal class ComparisonClausePropagator(
    private val vars: IntArray,
    private val ops: Array<LinearOp>,
    private val consts: LongArray,
) : Propagator {

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val scan = state.refPayload[factorId] as? Scan ?: Scan().also { state.refPayload[factorId] = it }
        scan.conflict = null
        val result = try {
            advance(state, scan)
        } catch (interrupted: FinitePropagationInterrupted) {
            scan.park(state)
            throw interrupted
        }
        scan.clearProgress()
        return result
    }

    private fun advance(state: PropagationState, scan: Scan): Boolean {
        // Narrowing preserves every false comparison. Only the open one can change while queued.
        if (scan.undecided >= 0) {
            when (status(state, scan.undecided)) {
                ENTAILED -> return true

                FALSIFIED -> {
                    scan.undecided = -1
                    scan.reason = null
                    scan.written = 0
                }
            }
        }
        while (scan.next < vars.size) {
            state.checkFiniteWork()
            val i = scan.next++
            when (status(state, i)) {
                ENTAILED -> return true

                UNDECIDED -> {
                    if (scan.undecided >= 0) return true
                    scan.undecided = i
                }
            }
        }
        val k = scan.undecided
        val reason = buildReason(state, scan, k)
        if (k >= 0) return enforce(state, k, reason)
        scan.park(state)
        scan.conflict = reason
        return false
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

    private fun enforce(state: PropagationState, k: Int, ant: IntArray): Boolean {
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
        var next = 0
        var undecided = -1
        var reason: IntArray? = null
        var written = 0
        var conflict: IntArray? = null
        private var parked = false

        // Undo can widen domains. Invalidate the cursor without trailing the reason array.
        fun park(state: PropagationState) {
            if (!parked && state.undoLogging) state.logReversible(this)
            parked = true
        }

        fun clearProgress() {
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
    }
}
