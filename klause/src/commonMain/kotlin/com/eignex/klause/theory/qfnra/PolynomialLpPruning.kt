package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.EnvelopeInterval
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

internal sealed interface PolynomialLpStep {
    data object Pending : PolynomialLpStep
    data object Unavailable : PolynomialLpStep
    data object Refuted : PolynomialLpStep
    class Proposal(val point: List<BigFraction>) : PolynomialLpStep
}

// Closed bisection children cover their parent's source-proved box. Their envelopes stay node-local.
internal class PolynomialLpPruning(
    private val atoms: List<PolynomialAtom>,
    private val variables: Int,
    private val arithmetic: PolynomialArithmetic,
    private val work: QfNraWork,
) : AutoCloseable {
    private val pending = ArrayDeque<Map<Int, EnvelopeInterval>>().apply { addLast(emptyMap()) }
    private var windows: Map<Int, EnvelopeInterval> = emptyMap()
    private var current: PolynomialLpRelaxation? = null
    private var proposed: List<BigFraction>? = null
    private var closed = false
    private var tightened = false

    fun advance(allowance: Long): PolynomialLpStep = work.envelope(allowance, ::advanceAdmitted) ?: unavailable()

    fun centeredWitness(
        accepted: QfNraAssignment,
        allowance: Long,
        witnessCheck: (List<BigFraction>) -> QfNraAssignment?,
    ): QfNraAssignment {
        val point = checkNotNull(proposed)
        val relaxation = checkNotNull(current)
        return try {
            work.envelope(allowance) {
                val centered = relaxation.center(point) { work.envelopeQueries++ }
                if (centered === point) accepted else witnessCheck(centered) ?: accepted
            } ?: accepted
        } finally {
            close()
        }
    }

    private fun advanceAdmitted(): PolynomialLpStep {
        check(!closed)
        val relaxation = current ?: run {
            if (pending.isEmpty()) return PolynomialLpStep.Refuted
            windows = pending.removeLast()
            PolynomialLpRelaxation.prepare(atoms, variables, arithmetic, work, windows)
                ?.also { current = it } ?: return unavailable()
        }
        val point = proposed ?: return propose(relaxation)
        proposed = null
        if (relaxation.refine(point)) {
            work.envelopeRefinements++
            return PolynomialLpStep.Pending
        }
        if (!tightened) {
            tightened = true
            val tightening = relaxation.tightenSquares { work.envelopeQueries++ }
            if (tightening.infeasible) {
                work.envelopeRefutations++
                retire()
                return if (pending.isEmpty()) PolynomialLpStep.Refuted else PolynomialLpStep.Pending
            }
            if (tightening.changed) return PolynomialLpStep.Pending
        }
        val (variable, middle) = relaxation.split(point) ?: return unavailable()
        arithmetic.step()
        if (middle.num.magnitudeBitLength() > 4096 || middle.den.magnitudeBitLength() > 4096) return unavailable()
        val interval = windows[variable] ?: EnvelopeInterval()
        arithmetic.matrixCells(1, pending.sumOf { it.size.toLong() } + 2L * windows.size + 2)
        pending.addLast(windows + (variable to interval.copy(lower = middle)))
        pending.addLast(windows + (variable to interval.copy(upper = middle)))
        retire()
        return PolynomialLpStep.Pending
    }

    private fun propose(relaxation: PolynomialLpRelaxation): PolynomialLpStep {
        arithmetic.step()
        val solved = relaxation.solve()
        work.envelopeQueries++
        if (solved?.verdict == LpVerdict.INFEASIBLE) {
            work.envelopeRefutations++
            retire()
            return if (pending.isEmpty()) PolynomialLpStep.Refuted else PolynomialLpStep.Pending
        }
        val point = solved?.exactPrimal ?: return unavailable()
        proposed = point
        return PolynomialLpStep.Proposal(point)
    }

    private fun unavailable(): PolynomialLpStep {
        close()
        return PolynomialLpStep.Unavailable
    }

    private fun retire() {
        current?.close()
        current = null
        proposed = null
        tightened = false
    }

    override fun close() {
        retire()
        pending.clear()
        closed = true
    }
}
