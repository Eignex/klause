package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.reasonOf
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class WideLinearPropagatorTest {

    private val w = parseBigInt("18446744073709551616")

    private fun problem(factor: Factor, xHi: Long = 5, yHi: Long = 5) = Problem(
        numBoolVars = 0,
        numIntVars = 2,
        intDomains = arrayOf(IntDomain(0, xHi), IntDomain(0, yHi)),
        factors = arrayOf(factor),
    )

    @Test
    fun `a wide coefficient should tighten a variable domain`() {
        val row = Linear(intArrayOf(0, 1), arrayOf(w, w), LinearOp.LE, w * bigIntOf(2))
        val s = PropagationSession(problem(row))
        assertTrue(s.pinInt(1, 1) !is PropagationResult.Unsat)
        assertEquals(1L, s.intDomain(0).max)
    }

    @Test
    fun `wide linear deductions should be implied by their reasons under carved holes`() {
        for (op in listOf(LinearOp.LE, LinearOp.EQ, LinearOp.GE)) {
            val problem = Problem(
                numBoolVars = 0,
                numIntVars = 3,
                intDomains = Array(3) { IntDomain(0, 3) },
                factors = arrayOf<Factor>(Linear(intArrayOf(0, 1, 2), arrayOf(w, -w, w), op, w)),
            )
            val deduction = PropagationReasonOracle.assertReasonsImply(problem, "wide-linear-$op-deduction") { state ->
                when (op) {
                    LinearOp.LE, LinearOp.EQ ->
                        state.tightenIntMin(0, 2L) && state.excludeIntValue(1, 2L) && state.tightenIntMax(2, 1L)
                    LinearOp.GE ->
                        state.tightenIntMax(0, 1L) && state.excludeIntValue(1, 2L) && state.tightenIntMax(2, 1L)
                    LinearOp.NE -> error("unexpected")
                }
            }
            assertEquals(Outcome.DEDUCTION, deduction, "$op deduction")

            val conflict = PropagationReasonOracle.assertReasonsImply(problem, "wide-linear-$op-conflict") { state ->
                when (op) {
                    LinearOp.LE, LinearOp.EQ ->
                        state.tightenIntMin(0, 2L) && state.tightenIntMax(1, 0L) && state.excludeIntValue(2, 1L)
                    LinearOp.GE ->
                        state.tightenIntMax(0, 0L) && state.tightenIntMin(1, 1L) && state.tightenIntMax(2, 0L)
                    LinearOp.NE -> error("unexpected")
                }
            }
            assertEquals(Outcome.CONFLICT, conflict, "$op conflict")
        }
    }

    @Test
    fun `wide linear not-equal deductions should be implied by their reasons once all but one term is fixed`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 3) },
            factors = arrayOf<Factor>(Linear(intArrayOf(0, 1, 2), arrayOf(w, -w, w), LinearOp.NE, w)),
        )
        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "wide-linear-NE-deduction") { state ->
            state.setInt(0, 2L) && state.setInt(1, 1L) && state.excludeIntValue(2, 2L)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "wide-linear-NE-conflict") { state ->
            state.setInt(0, 2L) && state.setInt(1, 1L) && state.setInt(2, 0L)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `a wide bound should cite only the side of the sum it reads`() {
        val row = Linear(intArrayOf(0, 1), arrayOf(w, w), LinearOp.LE, w * bigIntOf(5L))
        val problem = problem(row, xHi = 9, yHi = 9)
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        state.currentLevel = 1
        check(state.tightenIntMin(0, 3) && state.tightenIntMax(0, 4))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.reasonOf(state.intMaxAntecedents[1])!!.map { lit ->
            val atom = Lit.variable(lit) - problem.numBoolVars
            Triple(state.atoms.intVar[atom], state.atoms.kind[atom], state.atoms.threshold[atom])
        }
        assertEquals(listOf(Triple(0, AtomKind.GE, 3L)), cited)
    }
}
