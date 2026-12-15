package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.PropagationCapability
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class MidlifeFactorsTest {

    // Fresh array per call: Problem construction folds root deductions into the domains it is given.
    private fun domains() = arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10))

    private fun leq(coeffs: IntArray, vars: IntArray, bound: Int) = Linear(coeffs, vars, LinearOp.LE, bound)

    private fun intBounds(state: PropagationState) =
        (0 until state.problem.numIntVars).map { state.intDomains[it].min to state.intDomains[it].max }

    private fun freshBounds(factors: List<Factor>): List<Pair<Long, Long>> {
        val state = PropagationState(Problem(0, 3, domains(), factors), Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        return intBounds(state)
    }

    @Test
    fun `a chain of mid-life factors should propagate transitively like a fresh build`() {
        val base = leq(intArrayOf(1), intArrayOf(0), 5) // x0 <= 5
        val g = leq(intArrayOf(1, -1), intArrayOf(1, 0), 0) // x1 <= x0
        val h = leq(intArrayOf(1, -1), intArrayOf(2, 1), 0) // x2 <= x1

        val state = PropagationState(Problem(0, 3, domains(), listOf(base)), Assumptions.None, incremental = true)
        assertNull(state.runToFixpoint(allFactors = true))
        state.addMidlifeFactor(g)
        state.addMidlifeFactor(h)
        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(freshBounds(listOf(base, g, h)), intBounds(state))
        assertEquals(5, state.intDomains[2].max)
    }

    @Test
    fun `a tombstoned mid-life factor should not propagate`() {
        val added = leq(intArrayOf(1), intArrayOf(0), 5) // x0 <= 5, never allowed to fire

        val state = PropagationState(Problem(0, 3, domains(), emptyList()), Assumptions.None, incremental = true)
        assertNull(state.runToFixpoint(allFactors = true))
        val fid = state.addMidlifeFactor(added)
        state.tombstoneFactor(fid)
        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(freshBounds(emptyList()), intBounds(state))
        assertEquals(10, state.intDomains[0].max)
    }

    @Test
    fun `a delegated pseudo Boolean propagator should enforce its appended row`() {
        val source = Problem(1, 0, emptyArray(), emptyList())
        val providers = FactorProjectionProviders(propagation = PropagationProjectionProvider {
            PropagationProjection(PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.EXACT) { view ->
                PropagationProblem(Problem(1, 0, emptyArray(), listOf(view))).propagators.single()
            }
        })
        val state = PropagationState(PropagationProblem(source, providers.prepare(source)),
            Assumptions.None, incremental = true)
        val factor = PseudoBoolean(longArrayOf(2L), intArrayOf(0), PbOp.GE, 2L)

        state.addMidlifeFactor(factor)
        state.runToFixpoint(allFactors = true)

        assertEquals(true, state.boolValues[0])
    }
}
