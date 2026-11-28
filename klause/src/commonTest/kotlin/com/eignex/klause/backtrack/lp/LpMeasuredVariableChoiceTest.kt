package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.LpMeasuredBranching
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpDirectionalProbeSolver
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class LpMeasuredVariableChoiceTest {
    @Test
    fun `applied and withheld commitments pay for the same completed probe`() {
        val builder = LpBuilder()
        repeat(2) { builder.addVar(0, 1, cost = 1L) }
        val state = LpExactState(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val model = assertNotNull(state.ownerWorkingModel())
        val relaxation = LpRelaxation(model, intArrayOf(0, 1), BooleanArray(2), 0L, intArrayOf(0, 1), IntArray(0))
        val session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 1) }, emptyArray()))
        val probe = LpDirectionalProbeSolver { _, columns, splits, _, _, observe ->
            assertContentEquals(intArrayOf(0, 1), columns)
            assertContentEquals(longArrayOf(0, 0), splits)
            observe(LpProbeMetrics(20L, 30L, 4))
            listOf(LpDirectionalGain(1.0, 1.0), LpDirectionalGain(2.0, 2.0))
        }
        val charges = ArrayList<List<Long>>()
        for ((mode, expected) in listOf(LpMeasuredBranching.WITHHELD to 0, LpMeasuredBranching.APPLIED to 1)) {
            val costs = ArrayList<Long>()
            val stats = LpStatsSink()
            val choice = LpMeasuredVariableChoice(LpHints(2, 0), mode, stats, costs::add)
            choice.record(relaxation, doubleArrayOf(0.5, 0.5), DoubleArray(0))
            choice.recordObjective(relaxation, 1.0)

            val picked = choice.choose(session, VarRef.IntVar(0), 10_000L, ExecutionControl.Never, probe)
            choice.branch(picked)
            choice.commit(SearchDecision.IntAtMost(expected, 0), ExecutionControl.Never)

            assertEquals(VarRef.IntVar(expected), picked)
            assertEquals(1L, stats.directionalBranchCount("MEASURED_PROBE_COMPLETE"))
            val applied = mode == LpMeasuredBranching.APPLIED
            assertEquals(if (applied) 1L else 0L, stats.directionalBranchCount("MEASURED_VARIABLE_COMMIT_CHANGED"))
            assertEquals(if (applied) 0L else 1L,
                stats.directionalBranchCount("MEASURED_VARIABLE_COMMIT_WITHHELD_CHANGED"))
            charges.add(costs)
        }
        assertEquals(charges[0], charges[1])
    }
}
