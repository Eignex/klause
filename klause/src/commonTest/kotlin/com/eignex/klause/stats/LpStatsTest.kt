package com.eignex.klause.stats

import com.eignex.klause.lp.engine.ExactBasisDecline
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactBasisPhase
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpStatsTest {
    @Test
    fun `a checked variable commit should survive merging and replacing diagnostics`() {
        val sink = LpStatsSink()
        val before = sink.snapshot()
        sink.observeCheckedVariableCommit()

        val combined = before.mergedWith(sink.snapshot()).withPhases(emptyMap())

        assertFalse(before.scheduling.hasVariableCommit)
        assertTrue(combined.scheduling.hasVariableCommit)
    }

    @Test
    fun `directional branch snapshots retain counts after later observations`() {
        val sink = LpStatsSink()
        sink.observeDirectionalBranch("UP")
        sink.observeDirectionalBranch("UP")
        val before = sink.snapshot()

        sink.observeDirectionalBranch("DOWN")
        sink.observeDirectionalBranch("UP")
        val after = sink.snapshot()

        assertEquals(LpPhaseStats(calls = 2L, outcomes = mapOf("UP" to 2L)),
            before.phases.getValue("DIRECTIONAL_BRANCH_NODE"))
        assertEquals(LpPhaseStats(calls = 4L, outcomes = mapOf("UP" to 3L, "DOWN" to 1L)),
            after.phases.getValue("DIRECTIONAL_BRANCH_NODE"))
    }

    @Test
    fun `template preparation should retain declined work on its owning route`() {
        val sink = LpStatsSink(LpRoute.ROOT)
        sink.observeTemplatePreparation(7L, 11L, prepared = true, factorsReused = 2,
            sourceRebound = true, indexesReused = true, boundsReused = 3,
            componentsReused = 1, componentsDirty = 1, retainedUnits = 17L)
        sink.observeTemplatePreparation(13L, 19L, prepared = false)

        val phase = sink.snapshot().phases.getValue("TEMPLATE_PREPARATION_ROOT")

        assertEquals(LpPhaseStats(calls = 2L, nanos = 20L, work = 30L, outcomes = mapOf(
            "DECLINED" to 1L, "PREPARED" to 1L, "FACTORS_REUSED" to 2L, "SOURCE_REBOUND" to 1L,
            "INDEXES_REUSED" to 1L, "BOUNDS_REUSED" to 3L, "COMPONENTS_REUSED" to 1L,
            "COMPONENTS_DIRTY" to 1L, "RETAINED_UNITS_SUM" to 17L,
        )), phase)
    }

    @Test
    fun `basis verification merge should keep failed work and routes`() {
        val first = LpBasisVerificationStats(
            calls = 1L, factoryCalls = 1L, builds = 2L, restarts = 1L,
            work = mapOf("FACTOR" to 19L), allocation = mapOf("FACTOR" to 29L),
            declines = mapOf("WORK" to 1L), terminalDeclines = mapOf("FACTOR_WORK" to 1L), routes = mapOf("NODE" to 1L),
        )
        val second = LpBasisVerificationStats(
            calls = 1L, eligible = 1L, reuse = 1L, solves = 2L, checks = 3L,
            declines = mapOf("WORK" to 1L), terminalDeclines = mapOf("VERIFICATION_WORK" to 1L),
            work = mapOf("FACTOR" to 0L, "VERIFICATION" to 11L), routes = mapOf("COMPONENT" to 1L),
        )

        val combined = first.mergedWith(second)

        assertEquals(2L, combined.calls)
        assertEquals(2L, combined.builds)
        assertEquals(1L, combined.restarts)
        assertEquals(30L, combined.work.values.sum())
        assertEquals(29L, combined.allocation.values.sum())
        assertEquals(mapOf("WORK" to 2L), combined.declines)
        assertEquals(mapOf("FACTOR_WORK" to 1L, "VERIFICATION_WORK" to 1L), combined.terminalDeclines)
        assertEquals(mapOf("NODE" to 1L, "COMPONENT" to 1L), combined.routes)
    }

    @Test
    fun `basis observer should record the terminal phase with the decline reason`() {
        val sink = LpStatsSink()
        val observer = sink.certificationObserver(LpRoute.NODE)
        val metrics = ExactBasisMetrics(
            eligible = true, factoryCalls = 1, builds = 1, reuse = 0, solves = 0, restarts = 0,
            verificationChecks = 0, maxBits = 1, peakFill = 1, operations = emptyList(),
            decline = ExactBasisDecline.WORK, phase = ExactBasisPhase.FACTOR,
        )

        observer.observeBasisVerification(metrics)
        observer.observeBasisVerification(metrics.copy(phase = ExactBasisPhase.VERIFICATION))

        val stats = sink.snapshot().basisVerification
        assertEquals(mapOf("WORK" to 2L), stats.declines)
        assertEquals(mapOf("FACTOR_WORK" to 1L, "VERIFICATION_WORK" to 1L), stats.terminalDeclines)
    }

    @Test
    fun `component staging attempts should accumulate across observations`() {
        val sink = LpStatsSink()
        val first = LpSolveMetrics(componentScalarStages = 2L, componentRowStages = 3L)
        val copied = first + LpSolveMetrics(componentScalarCopies = 1L)
        val adopted = copied + LpSolveMetrics(componentScalarAdoptions = 1L)
        val total = adopted + LpSolveMetrics(componentJoinStages = 1L)

        sink.observeEngineCost(LpRoute.NODE, first, finished = false)
        sink.observeEngineCost(LpRoute.NODE, copied - first, finished = false)
        sink.observeEngineCost(LpRoute.NODE, adopted - copied, finished = false)
        sink.observeEngineCost(LpRoute.NODE, total - adopted, finished = false)

        val phase = assertNotNull(sink.snapshot().phases["COMPONENT_STAGING_NODE"])
        assertEquals(6L, phase.calls)
        assertEquals(mapOf("SCALAR_ATTEMPT" to 2L, "LOCAL_ROWS_ATTEMPT" to 3L, "JOINED_ATTEMPT" to 1L,
            "SCALAR_COPY" to 1L, "SCALAR_ADOPTED" to 1L), phase.outcomes)
    }

    @Test
    fun `auxiliary routes should accumulate paused deltas without counting extra passes`() {
        val partial = LpSolveMetrics(pivots = 2, workOps = 7, warmAttempts = 1, warmHits = 1,
            initialRefactorizations = 1, warmStartRefactorizations = 2, singularRecoveryRefactorizations = 3,
            updateLimitRefactorizations = 4, backendRequestedRefactorizations = 5,
            reconcileRecoveryRefactorizations = 6, numericalRecoveryRefactorizations = 7,
            primalRefactorizations = 8, singularRefactorizations = 9, smallPivotBails = 10)
        val final = partial + LpSolveMetrics(pivots = 3, workOps = 11, smallPivotBails = 1)
        val expected = LpRouteSolveStats(
            passes = SumResult(1.0), pivots = SumResult(5.0), workOps = SumResult(18.0),
            warmStartAttempts = SumResult(1.0), warmStartHits = SumResult(1.0),
            initialRefactorizations = SumResult(1.0), warmStartRefactorizations = SumResult(2.0),
            singularRecoveryRefactorizations = SumResult(3.0), updateLimitRefactorizations = SumResult(4.0),
            backendRequestedRefactorizations = SumResult(5.0), reconcileRecoveryRefactorizations = SumResult(6.0),
            numericalRecoveryRefactorizations = SumResult(7.0), primalRefactorizations = SumResult(8.0),
            singularRefactorizations = SumResult(9.0), smallPivotBails = SumResult(11.0),
        )
        for (route in listOf(LpRoute.STANDALONE, LpRoute.COMPONENT, LpRoute.ROOT)) {
            val sink = LpStatsSink(route)
            val observer = sink.certificationObserver()
            observer.observeSolveProgress(partial, component = false, finished = false)
            val paused = sink.snapshot()

            observer.observeSolveProgress(final - partial, component = false, finished = true)
            val stats = sink.snapshot()
            val actual = when (route) {
                LpRoute.STANDALONE -> stats.standaloneRoute
                LpRoute.COMPONENT -> stats.componentRoute
                LpRoute.ROOT -> stats.rootRoute
                LpRoute.NODE -> error("node route")
            }

            assertEquals(expected, actual)
            assertEquals(0.0, paused.standalonePasses.sum + paused.componentPasses.sum + paused.rootPasses.sum)
            assertEquals(1.0, stats.standalonePasses.sum + stats.componentPasses.sum + stats.rootPasses.sum)
            assertEquals(5.0, stats.standalonePivots.sum + stats.componentPivots.sum + stats.rootPivots.sum)
            assertEquals(18.0, stats.standaloneWorkOps.sum + stats.componentWorkOps.sum + stats.rootWorkOps.sum)
            assertEquals(0.0, stats.pivots.sum)
            assertEquals(0.0, stats.solves.sum)
        }
    }

    @Test
    fun `standalone allowance should include only components invoked by standalone consumers`() {
        val sink = LpStatsSink()
        val standalone = sink.certificationObserver(LpRoute.STANDALONE)
        standalone.observeSolveProgress(LpSolveMetrics(workOps = 7), component = true, finished = false)
        val paused = sink.snapshot()

        standalone.observeSolveProgress(LpSolveMetrics(workOps = 11), component = true, finished = true)
        standalone.observeSolve(LpSolveMetrics(workOps = 13), component = false)
        sink.certificationObserver(LpRoute.ROOT).observeSolve(LpSolveMetrics(workOps = 17), component = true)
        val stats = sink.snapshot()

        assertEquals(7.0, paused.componentWorkOps.sum)
        assertEquals(0.0, paused.componentPasses.sum)
        assertEquals(31L, sink.standaloneWork)
        assertEquals(13.0, stats.standaloneWorkOps.sum)
        assertEquals(35.0, stats.componentWorkOps.sum)
        assertEquals(stats.componentWorkOps, stats.componentRoute.workOps)
        assertEquals(2.0, stats.componentPasses.sum)
        assertEquals(stats.componentPasses, stats.componentRoute.passes)
    }
}
