package com.eignex.klause.factor

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReifiedFactorTest {
    @Test
    fun `reified filtering should retain every independently satisfying assignment`() {
        forEachCase(cases()) { label, problem, degree ->
            FactorPropagationOracle.assertSound(problem, label) { degree(it) == 0 }
        }
    }

    @Test
    fun `complete reified CP checks should agree with both truth directions`() {
        forEachCase(cases()) { label, problem, degree ->
            FactorPropagationOracle.assertCompleteChecks(problem, label) { degree(it) == 0 }
        }
    }

    @Test
    fun `reified move scores should agree with independent source degrees`() {
        forEachCase(cases()) { label, problem, degree ->
            FactorPropagationOracle.assertMoveScoring(problem, label, degree)
        }
    }

    @Test
    fun `reified LP rows should retain every independently satisfying assignment`() {
        forEachCase(cases()) { label, problem, degree ->
            val relaxation = CpToLpRelaxation(problem, null).build(RootDomains(problem))
            val model = relaxation.model
            assertTrue(model.m > 0, "$label: reification rows must be exercised")
            assertTrue(relaxation.colVarId.all { it >= 0 }, "$label: source-backed columns")
            val witnesses = FactorPropagationOracle.sourceAssignments(problem).filter { degree(it) == 0 }.toList()
            val aux = if (problem.numBoolVars == 1) 0 else 2
            assertTrue(witnesses.any { it.bools[aux] }, "$label: true witnesses")
            assertTrue(witnesses.any { !it.bools[aux] }, "$label: false witnesses")
            for (sample in witnesses) {
                val point = LongArray(model.n) { col ->
                    val v = relaxation.colVarId[col]
                    val value = if (relaxation.colIsBool[col]) {
                        if (sample.bools[v]) 1L else 0L
                    } else {
                        sample.ints[v]
                    }
                    value - model.loShift[col]
                }
                val sums = LongArray(model.m)
                for (col in point.indices) {
                    if (model.hasLower[col]) {
                        assertTrue(point[col] >= model.lower[col], "$label: column lower bound")
                    }
                    if (model.hasUpper[col]) assertTrue(point[col] <= model.upper[col])
                    model.forEachInColumn(col) { row, coefficient -> sums[row] += coefficient * point[col] }
                }
                for (row in sums.indices) {
                    val slack = model.rhs[row] - sums[row]
                    assertTrue(slack >= 0, "$label: row $row lower slack")
                    if (model.hasUpper[model.n + row]) {
                        assertTrue(slack <= model.upper[model.n + row], "$label: row $row upper slack")
                    }
                }
            }
        }
    }

    @Test
    fun `reified circuits should be refuted by a closed cycle that omits a required node`() {
        fun refute(sub: Boolean, narrow: (PropagationState) -> Boolean): PropagationReasonOracle.Outcome {
            val factor = Reified(0, Circuit(intArrayOf(0, 1, 2, 3), subcircuit = sub))
            val problem = Problem(1, 4, Array(4) { IntDomain(0, 3) }, arrayOf<Factor>(factor))
            return PropagationReasonOracle.assertReasonsImply(problem, "reified-circuit sub=$sub") { state ->
                state.setInt(0, 1L) && state.setInt(1, 0L) && narrow(state)
            }
        }

        assertEquals(PropagationReasonOracle.Outcome.DEDUCTION, refute(sub = false) { true })
        assertEquals(PropagationReasonOracle.Outcome.UNCHANGED, refute(sub = true) { true })
        assertEquals(PropagationReasonOracle.Outcome.DEDUCTION, refute(sub = true) { it.excludeIntValue(2, 2L) })
    }

    @Test
    fun `reified generic discrete body should enforce both directions at a pinned leaf`() {
        val problem = Problem(
            1,
            3,
            Array(3) { IntDomain(0, 2) },
            arrayOf<Factor>(Reified(0, AllDifferent(intArrayOf(0, 1, 2)))),
        )
        val intKeys = intArrayOf(0, 1, 2)
        val cases = listOf(
            Triple(longArrayOf(0, 1, 2), true, true),
            Triple(longArrayOf(0, 1, 2), false, null),
            Triple(longArrayOf(0, 1, 2), null, true),
            Triple(longArrayOf(0, 0, 1), false, false),
            Triple(longArrayOf(0, 0, 1), true, null),
            Triple(longArrayOf(0, 0, 1), null, false),
        )
        for ((ints, aux, expectedAux) in cases) {
            val assumptions = if (aux == null) {
                Assumptions(IntArray(0), BooleanArray(0), intKeys, ints)
            } else {
                Assumptions(intArrayOf(0), booleanArrayOf(aux), intKeys, ints)
            }
            val state = PropagationState(problem, assumptions, nativeSat = false)
            val conflict = state.runToFixpoint(allFactors = true)
            if (expectedAux == null) {
                assertNotNull(conflict)
            } else {
                assertNull(conflict)
                assertEquals(expectedAux, state.boolValues[0])
            }
        }
    }

    @Test
    fun `reified generic leaf check should propagate nested cancellation to the owning state`() {
        val problem = Problem(
            1,
            3,
            Array(3) { IntDomain(0, 2) },
            arrayOf<Factor>(Reified(0, AllDifferent(intArrayOf(0, 1, 2)))),
        )
        val state = PropagationState(
            problem,
            Assumptions(intArrayOf(0), booleanArrayOf(true), intArrayOf(0, 1, 2), longArrayOf(0, 0, 1)),
            nativeSat = false,
        )
        var polls = 0

        assertNull(state.runToFixpoint(allFactors = true, cancellation = ExecutionControl { ++polls >= 2 }))
        assertTrue(state.runCancelled)

        state.runCancelled = false
        assertNotNull(state.runToFixpoint(allFactors = false, initialFactor = 0))
    }

    private fun cases(): Map<String, List<Pair<Problem, (Sample) -> Int>>> = linkedMapOf(
        "cardinality" to cardinalityCases(),
        "pseudoBoolean" to pseudoBooleanCases(),
        "linear" to linearCases(),
    )

    private fun cardinalityCases(): List<Pair<Problem, (Sample) -> Int>> =
        listOf(0 to 1, 1 to 2, 2 to 2).map { (lo, hi) ->
            val factor = ReifiedCardinality(2, signedLiterals(), lo, hi)
            Problem(3, 0, emptyArray(), arrayOf<Factor>(factor)) to { s: Sample ->
                val count = (if (s.bools[0]) 2 else 0) + if (!s.bools[1]) 1 else 0
                val residual = maxOf(0, lo - count, count - hi)
                reifiedDegree(s.bools[2], residual)
            }
        }

    private fun pseudoBooleanCases(): List<Pair<Problem, (Sample) -> Int>> = PbOp.entries.map { op ->
        val factor = ReifiedPseudoBoolean(2, longArrayOf(2, 3, 1), signedLiterals(), op, 3)
        Problem(3, 0, emptyArray(), arrayOf<Factor>(factor)) to { s: Sample ->
            val sum = (if (s.bools[0]) 3 else 0) + if (!s.bools[1]) 3 else 0
            val residual = when (op) {
                PbOp.LE -> maxOf(0, sum - 3)
                PbOp.GE -> maxOf(0, 3 - sum)
                PbOp.EQ -> abs(sum - 3)
            }
            reifiedDegree(s.bools[2], residual)
        }
    }

    private fun linearCases(): List<Pair<Problem, (Sample) -> Int>> = LinearOp.entries.map { op ->
        val factor = Linear.reified(Lit.make(0, true), intArrayOf(2, -1, 1), intArrayOf(0, 1, 0), op, 1)
        Problem(1, 2, Array(2) { IntDomain(-1, 1) }, arrayOf<Factor>(factor)) to { s: Sample ->
            val sum = 3 * s.ints[0].toInt() - s.ints[1].toInt()
            val residual = when (op) {
                LinearOp.LE -> maxOf(0, sum - 1)
                LinearOp.GE -> maxOf(0, 1 - sum)
                LinearOp.EQ -> abs(sum - 1)
                LinearOp.NE -> if (sum == 1) 1 else 0
            }
            reifiedDegree(s.bools[0], residual)
        }
    }

    private fun reifiedDegree(holds: Boolean, residual: Int): Int = when {
        holds -> residual
        residual == 0 -> 1
        else -> 0
    }

    private fun signedLiterals(): IntArray = intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(0, true))
}
