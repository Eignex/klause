package com.eignex.klause.lp.backtrack

import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.bounding.LpEffort
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.stats.SolveStatsSink
import kotlin.test.Test
import kotlin.test.assertEquals

class LpHintsTest {
    private fun recordedHints(lpValue: Double): LpHints {
        val builder = LpBuilder()
        val column = builder.addVar(0, 10, cost = 1L)
        builder.addRow(intArrayOf(column), longArrayOf(1L), Relation.LE, 10L)
        val relaxation = LpRelaxation(builder.build(Sense.MINIMIZE), intArrayOf(0), booleanArrayOf(false),
            0L, intArrayOf(column), IntArray(0))
        val hints = LpHints(numIntVars = 1, numBoolVars = 0)
        hints.record(relaxation, doubleArrayOf(lpValue), DoubleArray(relaxation.model.m))
        return hints
    }

    @Test
    fun `the latest fractional point guides branching across nodes`() {
        val problem = intColumns(IntDomain(0, 10))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val hints = recordedHints(3.7)
        hints.beginNode(depth = 1, bound = 0.0)

        LpEngine(problem, objective, LpParams(), SolveStatsSink("branch-guidance")).use { engine ->
            assertEquals(VarRef.IntVar(0), engine.lpBranchPick(PropagationSession(problem), hints))
        }
    }

    @Test
    fun `a fractional lp value should put the floor split first`() {
        val ordered = recordedHints(3.7).order(VarRef.IntVar(0), (0L..10L).asSequence())
        assertEquals(3L, ordered.first())
    }

    @Test
    fun `an integral lp value should put the nearest value first`() {
        val ordered = recordedHints(4.0).order(VarRef.IntVar(0), (0L..10L).asSequence())
        assertEquals(4L, ordered.first())
    }

    @Test
    fun `clearing hints should restore the configured value order`() {
        val hints = recordedHints(3.7)

        hints.clear()

        assertEquals(listOf(5L, 6L, 7L), hints.order(VarRef.IntVar(0), sequenceOf(5L, 6L, 7L)).toList())
    }

    @Test
    fun `component values should order the selected variable through its structural column`() {
        val hints = componentValueHints()

        assertEquals(3L, hints.order(VarRef.IntVar(0), sequenceOf(0L, 1L)).first())
        assertEquals(1L, hints.order(VarRef.Bool(0), sequenceOf(0L, 1L)).first())
    }

    @Test
    fun `resetting the search scope discards the component value point`() {
        val hints = componentValueHints()

        hints.resetScope()

        assertEquals(0L, hints.order(VarRef.IntVar(0), sequenceOf(0L, 1L)).first())
    }

    private fun componentValueHints(): LpHints {
        val builder = LpBuilder()
        builder.addVar(0, 1, cost = 1L)
        builder.addVar(0, 10, cost = 4L)
        val relaxation = LpRelaxation(builder.build(Sense.MINIMIZE), intArrayOf(0, 0),
            booleanArrayOf(true, false), 0L, intArrayOf(1), intArrayOf(0))
        val hints = LpHints(numIntVars = 1, numBoolVars = 1)
        hints.recordComponentValues(relaxation, doubleArrayOf(1.0, 3.75))
        return hints
    }

    @Test
    fun `the branch score should score fractionality on a real row variable`() {
        val b = LpBuilder()
        val x = b.addVar(0, 10, cost = 0)
        b.addRealRow(intArrayOf(x), doubleArrayOf(0.5), Relation.LE, 3.0)
        val relaxation = LpRelaxation(
            model = b.build(Sense.MINIMIZE),
            colVarId = intArrayOf(0),
            colIsBool = booleanArrayOf(false),
            objectiveConstant = 0L,
            intColOf = intArrayOf(x),
            boolColOf = IntArray(0),
        )
        val hints = LpHints(numIntVars = 1, numBoolVars = 0)

        hints.record(relaxation, doubleArrayOf(3.5), doubleArrayOf(-4.0))

        assertEquals(0.5, hints.branchScore(VarRef.IntVar(0)), 1e-6)
    }

    @Test
    fun `primitive branch scores keep boolean and integer coordinates distinct`() {
        val builder = LpBuilder()
        builder.addVar(0, 1, cost = 1L)
        builder.addVar(0, 10, cost = 4L)
        val relaxation = LpRelaxation(builder.build(Sense.MINIMIZE), intArrayOf(0, 0),
            booleanArrayOf(true, false), 0L, intArrayOf(1), intArrayOf(0))
        val hints = LpHints(numIntVars = 1, numBoolVars = 1)

        hints.record(relaxation, doubleArrayOf(0.25, 3.5), DoubleArray(0))

        assertEquals(0.25, hints.branchScore(0, isBool = true), 1e-6)
        assertEquals(0.5, hints.branchScore(0, isBool = false), 1e-6)
    }

    @Test
    fun `lp tree branching scores variables by observed objective gains and orders toward the lower gain child`() {
        val problem = intColumns(IntDomain(0, 5), IntDomain(0, 5))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L))
        val builder = LpBuilder()
        val c0 = builder.addVar(0, 5, cost = 1L)
        val c1 = builder.addVar(0, 5, cost = 1L)
        val relaxation = LpRelaxation(
            builder.build(Sense.MINIMIZE), intArrayOf(0, 1), booleanArrayOf(false, false), 0L, intArrayOf(c0, c1),
            IntArray(0),
        )
        val hints = LpHints(numIntVars = 2, numBoolVars = 0)
        val primal = doubleArrayOf(0.5, 0.5)
        fun observe(v: Int, downObj: Double, upObj: Double) {
            hints.beginNode(0)
            hints.record(relaxation, primal, DoubleArray(0))
            hints.recordObjective(relaxation, 10.0)
            hints.branch(VarRef.IntVar(v))
            hints.commit(SearchDecision.IntAtMost(v, 0L), 1)
            hints.beginNode(1)
            hints.recordObjective(relaxation, downObj)
            hints.commit(SearchDecision.IntAtLeast(v, 1L), 1)
            hints.beginNode(1)
            hints.recordObjective(relaxation, upObj)
        }
        observe(0, downObj = 10.5, upObj = 15.0)
        observe(1, downObj = 20.0, upObj = 18.0)

        hints.beginNode(0)
        hints.record(relaxation, primal, DoubleArray(0))
        val params = LpParams().withTuning(LpTuning(bounding = LpBoundingTuning(ladderFloor = LpEffort.BOUND)))
        LpEngine(problem, objective, params, SolveStatsSink("lp-tree-branch")).use { engine ->
            assertEquals(VarRef.IntVar(1), engine.lpBranchPick(PropagationSession(problem), hints))
            val alts = listOf(SearchDecision.IntAtMost(1, 0L), SearchDecision.IntAtLeast(1, 1L))
            assertEquals(alts.asReversed(), hints.orderCheckedHistory(engine, VarRef.IntVar(1), alts))
        }
    }
}
