package com.eignex.klause.lp.cut

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.harvestRootRelaxation
import com.eignex.klause.lp.bounding.rootLpRelaxationBound
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SchedulingCompletionSeparatorTest {
    @Test
    fun `automatic cuts raise the checked root bound without a makespan row`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1_000_000) }, listOf(
            Cumulative.unary(intArrayOf(0, 1, 2), longArrayOf(1, 1, 1)),
        ))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        LpEngine(problem, objective, LpParams(lpConfig = LpConfig.AGGRESSIVE),
            SolveStatsSink("scheduling-completion")).use { engine ->
            val relaxer = assertNotNull(engine.harvestRootRelaxation(ExecutionControl.Never))
            val bound = engine.rootLpRelaxationBound(relaxer, engine.lpGlobalCuts)

            assertEquals(3.0, bound)
        }
    }

    @Test
    fun `an interrupted root query without retained cuts keeps the checked pre-cut bound`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(10, 1_000_000) }, listOf(
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2)),
        ))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        LpEngine(problem, objective, LpParams(lpConfig = LpConfig.AGGRESSIVE),
            SolveStatsSink("scheduling-pre-cut-root-bound")).use { engine ->
            val relaxer = assertNotNull(engine.harvestRootRelaxation(ExecutionControl.Never))
            val cancelled = ExecutionControl { true }

            val bound = engine.rootLpRelaxationBound(relaxer, emptyList(), cancelled)

            assertEquals(20.0, bound)
        }
    }

    @Test
    fun `an open source root query keeps its source bounds when given a scheduling cut`() {
        val domain = IntDomain(0, 1_000_000)
        val problem = Problem(0, 5, arrayOf(domain, domain, IntDomain(0, 0), domain, domain), arrayOf(
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 10),
            Cumulative.unary(intArrayOf(3, 4), longArrayOf(2, 2)),
        ), openIntHi = booleanArrayOf(false, false, true, false, false))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 0, 1, 1))
        val plan = LpPlan(bounding = true, cuts = true, componentOwnership = true, gomory = false, mir = false)
        LpEngine(problem, objective, LpParams(lpPlan = plan),
            SolveStatsSink("open-scheduling-root-bound")).use { engine ->
            val relaxer = assertNotNull(engine.harvestRootRelaxation(ExecutionControl.Never))
            val session = PropagationSession(problem)
            val box = relaxer.build(session)
            val point = DoubleArray(box.model.n) { session.intDomain(box.colVarId[it]).min.toDouble() }
            val cut = SchedulingCompletionSeparator(intArrayOf(1)).separate(CutContext(problem, box, point, session))
                .single()

            val bound = engine.rootLpRelaxationBound(relaxer, listOf(cut))

            assertEquals(0.0, bound)
        }
    }

    @Test
    fun `a scheduling resource keeps ordinary mixed cut admission on an open source`() {
        val domains = Array(7) { if (it == 2) IntDomain(0, 0) else IntDomain(0, 1_000_000) }
        val problem = Problem(0, 7, domains, arrayOf(
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 10),
            Linear(intArrayOf(2, 1), intArrayOf(5, 6), LinearOp.GE, 3),
            Cumulative.unary(intArrayOf(3, 4), longArrayOf(2, 2)),
        ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
            openIntHi = BooleanArray(7) { it == 2 })
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 0, 1, 1, 1, 1),
            realCoefficients = doubleArrayOf(1.0))
        val plan = LpPlan(componentOwnership = true)
        LpEngine(problem, objective, LpParams(lpPlan = plan, lpConfig = LpConfig.AGGRESSIVE),
            SolveStatsSink("open-mixed-scheduling-root-bound")).use { engine ->
            val relaxer = assertNotNull(engine.harvestRootRelaxation(ExecutionControl.Never))

            val bound = engine.rootLpRelaxationBound(relaxer, engine.lpGlobalCuts)

            assertEquals(1.5, bound)
        }
    }

    @Test
    fun `root completion rows stay within the tableau ceiling`() {
        val settings = KlauseConfig.DEFAULT.copy(lpMaxTableauCells = 6, lpCeilingTableauCells = 6).problemSettings()
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1_000_000) }, listOf(
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2)),
            Cumulative.unary(intArrayOf(2, 3), longArrayOf(2, 2)),
        ), settings = settings)
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1))
        val stats = SolveStatsSink("scheduling-root-row-allowance")
        LpEngine(problem, objective, LpParams(lpConfig = LpConfig.AGGRESSIVE), stats).use { engine ->
            val relaxer = assertNotNull(engine.harvestRootRelaxation(ExecutionControl.Never))
            val harvestPasses = stats.snapshot().lp.rootPasses.sum
            val bound = engine.rootLpRelaxationBound(relaxer, engine.lpGlobalCuts)

            assertEquals(2.0, harvestPasses)
            assertEquals(2.0, bound)
        }
    }

    @Test
    fun `an isolated scheduling resource needs two carried starts to open the LP`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1_000_000) }, listOf(
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2)),
        ))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 0))
        val plan = LpAutoConfig.resolve(problem, LpConfig.AGGRESSIVE)
        LpEngine(problem, objective, LpParams(lpPlan = plan),
            SolveStatsSink("scheduling-admission")).use { engine ->
            assertNull(engine.harvestRootRelaxation(ExecutionControl.Never))
        }
    }

    @Test
    fun `a resolved plan keeps scheduling cuts disabled`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1_000_000) }, listOf(
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 10),
        ))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val plan = LpAutoConfig.resolve(problem, LpConfig.parse("aggressive,-scheduling-completion"))
        LpEngine(problem, objective, LpParams(lpPlan = plan), SolveStatsSink("disabled-scheduling-cut")).use { engine ->
            val relaxer = assertNotNull(engine.harvestRootRelaxation(ExecutionControl.Never))
            val bound = engine.rootLpRelaxationBound(relaxer, engine.lpGlobalCuts)

            assertEquals(0.0, bound)
        }
    }

    @Test
    fun `a later release exposes a violated strict subset`() {
        val problem = Problem(0, 3, arrayOf(IntDomain(0, 100), IntDomain(20, 100), IntDomain(20, 100)), listOf(
            Cumulative.unary(intArrayOf(0, 1, 2), longArrayOf(2, 2, 2)),
        ))
        val session = PropagationSession(problem)
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val relaxation = CpToLpRelaxation(problem, objective).build(session)
        val values = doubleArrayOf(7.5, 20.25, 20.5)
        val primal = DoubleArray(relaxation.model.n) { values[relaxation.colVarId[it]] }

        val cut = SchedulingCompletionSeparator(intArrayOf(0)).separate(
            CutContext(problem, relaxation, primal, session),
        ).single()
        val mapped = assertNotNull(SharedCut.fromCut(cut, relaxation)?.toCut(relaxation))

        assertEquals(42L, mapped.rhs)
        assertEquals(setOf(1, 2), mapped.cols.map { relaxation.colVarId[it] }.toSet())
    }

    @Test
    fun `a cumulative cut uses capacity and the minimum energy of each selected job`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(-10, 100) }, listOf(
            Cumulative(intArrayOf(0, 1, 2), longArrayOf(2, 2, 2), longArrayOf(1, 2, 2), capacity = 3L),
        ))
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1, 1, 1)))
            .build(session)
        val primal = DoubleArray(relaxation.model.n) { -9.75 }

        val cut = SchedulingCompletionSeparator(intArrayOf(0)).separate(
            CutContext(problem, relaxation, primal, session),
        ).single()

        assertEquals(mapOf(0 to 1L, 1 to 2L, 2 to 2L), cut.cols.indices.associate {
            relaxation.colVarId[cut.cols[it]] to cut.coeffs[it]
        })
        assertEquals(-46L, cut.rhs)
    }

    @Test
    fun `cut using a pinned task retracts when presence is undone`() {
        val presence = Lit.make(0, positive = false)
        val problem = Problem(1, 2, Array(2) { IntDomain(0, 100) }, listOf(
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2), intArrayOf(presence, presence)),
        ))
        val session = PropagationSession(problem)
        val relaxer = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1, 1)))
        val root = relaxer.build(session)
        session.pinBool(0, false)
        val node = relaxer.build(session)
        val cut = SchedulingCompletionSeparator(intArrayOf(0)).separate(
            CutContext(problem, node, DoubleArray(node.model.n), session),
        ).single()

        val source = assertNotNull(SourceCut.fromCut(cut, node).orNull())

        assertFalse(cut.global)
        assertEquals(presence, cut.provenance?.facts?.map { it.premise }?.filterIsInstance<CutPremise.Literal>()
            ?.single()?.literal)
        assertNotNull(source.toCut(assertNotNull(node.sourceMap).withCpBounds(node.model, session)).orNull())
        session.popLast()
        assertNull(source.toCut(assertNotNull(root.sourceMap)).orNull())
    }

    @Test
    fun `variable duration end cut retracts when its capacity ceiling is undone`() {
        val problem = Problem(0, 7, arrayOf(
            IntDomain(0, 100), IntDomain(0, 100), IntDomain(2, 10), IntDomain(2, 10),
            IntDomain(2, 3), IntDomain(2, 3), IntDomain(2, 4),
        ), listOf(Cumulative(intArrayOf(0, 1), longArrayOf(10, 10), longArrayOf(3, 3), capacity = 4L,
            durationVars = intArrayOf(2, 3), resourceVars = intArrayOf(4, 5), capacityVar = 6)))
        val session = PropagationSession(problem)
        val relaxer = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1, 1, 1, 1)))
        val root = relaxer.build(session)
        session.pinIntAtMost(6, 3L)
        val node = relaxer.build(session)
        val primal = DoubleArray(node.model.n) { session.intDomain(node.colVarId[it]).min.toDouble() }

        val cut = SchedulingCompletionSeparator(intArrayOf(0)).separate(CutContext(problem, node, primal, session))
            .single()
        val source = assertNotNull(SourceCut.fromCut(cut, node).orNull())

        assertEquals(5L, cut.rhs)
        assertEquals(setOf(0, 1, 2, 3), cut.cols.map { node.colVarId[it] }.toSet())
        assertNotNull(source.toCut(assertNotNull(node.sourceMap).withCpBounds(node.model, session)).orNull())
        session.popLast()
        assertNull(source.toCut(assertNotNull(root.sourceMap)).orNull())
    }

    @Test
    fun `a global cut uses the declared capacity above the finite search box`() {
        val start = IntDomain(0, 100)
        val problem = Problem(0, 3, arrayOf(start, start, IntDomain(0, 2)), arrayOf(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), capacity = 2L, capacityVar = 2),
        ), openIntLo = booleanArrayOf(false, false, true)).withIntDomains(arrayOf(start, start, IntDomain(1, 1)))
        val session = PropagationSession(problem)
        val relaxer = CpToLpRelaxation(problem, LinearObjective(intCoefficients = longArrayOf(1, 1, 0)))
        val relaxation = relaxer.build(session)
        val primal = DoubleArray(relaxation.model.n) { if (relaxation.colVarId[it] == 2) 1.0 else 0.0 }

        val cuts = SchedulingCompletionSeparator(intArrayOf(0)).separate(
            CutContext(problem, relaxation, primal, session),
        )

        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `a sparse scheduling cut maps when the LP column count exceeds its proof allowance`() {
        val problem = Problem(0, 20, Array(20) { IntDomain(0, 100) }, listOf(
            Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2)),
        ))
        val session = PropagationSession(problem)
        val relaxer = CpToLpRelaxation(problem, LinearObjective(intCoefficients = LongArray(20) { 1L }))
        val relaxation = relaxer.build(session)
        val cut = SchedulingCompletionSeparator(intArrayOf(0)).separate(
            CutContext(problem, relaxation, DoubleArray(relaxation.model.n), session),
        ).single()

        val source = assertNotNull(SourceCut.fromCut(cut, relaxation, CutMappingLimits(terms = 12)).orNull())

        assertEquals(2L, assertNotNull(source.toCut(assertNotNull(relaxation.sourceMap)).orNull()).rhs)
    }
}
