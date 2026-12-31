package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.engine.RepairSearchStep
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.meta.alns.AlnsTestFixtures.NoFeasibleLs
import com.eignex.klause.meta.alns.AlnsTestFixtures.SELECT_WEIGHTS
import com.eignex.klause.meta.alns.AlnsTestFixtures.bootstrapAt
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectObjective
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectOptimum
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class AlnsResumableRepairWorkTest {
    @Test
    fun `the outer instruction cap should span retained neighborhood slices`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val allowances = mutableListOf<Long>()
        val alns = Alns(
            inner = bootstrapAt(problem, sample),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator { context ->
                    allowances += context.params.maxFlips
                    context.incumbent
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 8,
            flipsPerIteration = 50,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, maxInstructions = 120)),
        )

        repeat(2) {
            assertNull(handle.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50)) {})
        }
        assertNotNull(handle.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50)) {})

        assertEquals(listOf(50L, 50L, 20L), allowances)
    }

    @Test
    fun `retained repairs should spend one outer solve allowance across slices`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val budget = NodeBudget(100L)
        val alns = Alns(
            inner = bootstrapAt(problem, sample),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(RepairOperator { it.incumbent }),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 8,
            flipsPerIteration = 50,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, nodeBudget = budget)),
        )

        handle.use {
            assertNull(it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50)) {})
            assertNotNull(it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = 50)) {})
        }

        assertEquals(100L, budget.spent)
    }

    @Test
    fun `CP repair should clip its decision budget to the remaining repair allowance`() {
        val sample = selectOptimum()
        val retainedLimits = mutableListOf<Long>()
        var cumulativeNodes = 0L
        val retained = object : RepairSearch {
            override val stats: SolveStats
                get() = SolveStats(search = SearchStats(nodes = SumResult(cumulativeNodes.toDouble())))

            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                retainedLimits += decisionBudget
                cumulativeNodes += minOf(decisionBudget, 400L)
            }

            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long) =
                RepairSearchStep(sample, TerminationReason.BudgetExhausted)
        }
        val context = RepairContext(
            inner = NoFeasibleLs(selectProblem()),
            params = LocalSearchParams(randomSeed = 0L),
            objective = selectObjective,
            pinAssumptions = Assumptions.None,
            incumbent = sample,
            freed = FreedVars(intArrayOf(0), IntArray(0)),
            repairSearch = retained,
            maxRepairDecisions = 500L,
        )
        assertEquals(sample, BacktrackRepair(label = "deep", maxDecisions = 10_000L).repair(context))
        assertTrue(retainedLimits.single() <= 500L)
    }

    @Test
    fun `ALNS should budget subsequent CP repairs by the actual work of earlier ones`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val repairLimits = mutableListOf<Long>()
        val stubBacktrack = object : Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult {
                repairLimits += params.maxDecisions
                return MinimizeResult.BestFound(
                    sample,
                    objective.evaluate(sample),
                    TerminationReason.BudgetExhausted,
                    SolveStats(search = SearchStats(nodes = SumResult(600.0))),
                )
            }
        }
        val calibrated = Alns(
            inner = bootstrapAt(problem, sample),
            backtrack = stubBacktrack,
            backtrackParams = BacktrackParams(randomSeed = 0L),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(BacktrackRepair(label = "deep", maxDecisions = 10_000L)),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 1_000L,
        )
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        val handle = assertIs<InstructionSlicedSearch>(
            calibrated.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal)),
        )
        val incumbents = mutableListOf<Sample>()
        handle.use {
            assertNull(it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1_000L, 800L, 0.8)) { found ->
                incumbents += found.sample
            })
            assertTrue(repairLimits.size >= 2)
            assertTrue(repairLimits.all { limit -> limit <= 1_000L })
            assertTrue(repairLimits.last() < repairLimits.first())
            assertEquals(listOf(suboptimal, sample), incumbents)
        }
    }

    @Test
    fun `zero node cp repairs should account for propagation work within the slice allowance`() {
        val problem = selectProblem()
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        var cpCalls = 0
        val stubBacktrack = object : Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult {
                cpCalls++
                return MinimizeResult.Unknown(
                    TerminationReason.BudgetExhausted,
                    SolveStats(search = SearchStats(propagationWork = SumResult(2_000_000.0))),
                )
            }
        }
        val alns = Alns(
            inner = bootstrapAt(problem, suboptimal),
            backtrack = stubBacktrack,
            backtrackParams = BacktrackParams(randomSeed = 0L),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(BacktrackRepair(label = "deep", maxDecisions = 10_000L)),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 1_000L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal)),
        )
        handle.use {
            assertNull(it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1_000L, 800L, 0.8)) {})
            assertTrue(cpCalls in 1..4, "expected propagation-heavy 0-node repairs to exhaust slice promptly: $cpCalls")
        }
    }

    @Test
    fun `time bounded slice cancelled early should not bill full offered instructions`() {
        val problem = selectProblem()
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        var repairs = 0
        val alns = Alns(
            inner = bootstrapAt(problem, suboptimal),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator {
                    repairs++
                    null
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 10L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal)),
        )
        handle.use {
            assertNull(
                it.runSlice(SliceAllowance(ExecutionControl { repairs >= 1 }, 60_000L, 150_000L, 120_000L, 0.8)) {},
            )
            assertEquals(1, repairs)
            assertTrue(it.work < 150_000L, "early-cancelled wall-clock slice should not bill full offer: ${it.work}")
        }
    }

    @Test
    fun `reproducible backtrack repair should stop its slice when remaining work runs out`() {
        val incumbent = selectOptimum()
        val safetyCap = 100
        var currentWork = 100L
        var observedSliceWork = -1L
        var sliceSteps = 0
        var recordedCpWork = 0L
        var recordedResult: MinimizeResult? = null
        val retained = object : RepairSearch {
            override val work: Long get() = currentWork

            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                currentWork += 10L
                assertFalse(cancellation())
            }

            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long): RepairSearchStep {
                observedSliceWork = work
                while (!cancellation() && sliceSteps < safetyCap) {
                    sliceSteps++
                    currentWork += 10L
                }
                return RepairSearchStep(incumbent, null)
            }
        }
        val context = workScheduledRepair(incumbent, retained) { recordedCpWork += it }
            .copy(recordRepairResult = { recordedResult = it })

        val repaired = BacktrackRepair(label = "deep", maxDecisions = 10_000L).repair(context)

        assertSame(incumbent, repaired)
        assertTrue(observedSliceWork in 1L..40L, "expected bounded repair slice allowance: $observedSliceWork")
        assertTrue(sliceSteps in 1 until safetyCap, "expected repair slice to stop when allowance ran out: $sliceSteps")
        assertTrue(recordedCpWork >= 40L, "expected completed repair work to be preserved: $recordedCpWork")
        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.BestFound>(recordedResult).reason)
    }

    private fun workScheduledRepair(incumbent: Sample, search: RepairSearch, recordCpWork: (Long) -> Unit) =
        RepairContext(
            inner = NoFeasibleLs(selectProblem()),
            params = LocalSearchParams(randomSeed = 0L, cancellation = ExecutionControl.workScheduled()),
            objective = selectObjective,
            pinAssumptions = Assumptions.None,
            incumbent = incumbent,
            freed = FreedVars(intArrayOf(0), IntArray(0)),
            repairSearch = search,
            recordInnerCpWork = recordCpWork,
            maxRepairDecisions = 40L,
        )
}
