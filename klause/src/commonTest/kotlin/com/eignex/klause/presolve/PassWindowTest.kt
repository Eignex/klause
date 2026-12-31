package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PassWindowTest {
    private val source = Problem(5, 0, emptyArray(), listOf(
        clause(pos(0), pos(1)), clause(neg(0), pos(2)), clause(pos(0), pos(1), pos(3)),
        clause(neg(1), pos(4)),
    ))

    @Test
    fun `compacting and pinning a fork should leave the live postings and bounds unchanged`() {
        val matrix = assertNotNull(PresolveMatrixCodec.load(source))
        val cursor = matrix.syncedCursor()
        val fork = assertNotNull(matrix.fork(ExecutionControl.Never))
        fork.tombstone(0)
        fork.pinBool(1, true)
        assertFalse(0 in fork.occurrences.liveBoolSlots(0, fork, ExecutionControl.Never))
        assertTrue(0 in matrix.occurrences.liveBoolSlots(0, matrix, ExecutionControl.Never))
        assertFalse(matrix.columns.isBoolPinned(1))
        assertTrue(matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true))
    }

    @Test
    fun `an earlier subsumption should invalidate later deletions and preserve reconstruction`() {
        val baseline = PresolveConfig.parse("off,+clause-subsume,+bce").withEffort(maxRounds = 1)
        val serial = PresolvePipeline.prepareSource(source, baseline, presolveBudget = PresolveBudget(10_000_000L))
        fun run(width: Int): Long {
            val budget = PresolveBudget(10_000_000L)
            val config = PresolveConfig.parse("off,+clause-subsume,+bce").withEffort(maxRounds = 1)
                .withPassLanes(width)
            val reduced = PresolvePipeline.prepareSource(source, config, presolveBudget = budget)
            assertFalse(reduced.infeasible)
            assertEquals(serial.problem.factors.size, reduced.problem.factors.size)
            assertTrue(reduced.problem.factors.size < source.factors.size)
            val values = booleanArrayOf(true, false, false, false, false)
            assertTrue(clausesHold(reduced.problem.factors, values))
            reduced.rebuild.rebuildInto(values)
            assertTrue(clausesHold(source.factors, values))
            assertTrue(budget.invocations.any { it.matrixAnalysis.values.any { value -> value > 0 } })
            return budget.spent()
        }
        assertEquals(run(2), run(4))
    }

    @Test
    fun `a stopped window should charge the discarded trials and keep the original model`() = executionScope(2) { scope ->
        val matrix = assertNotNull(PresolveMatrixCodec.load(source))
        val budget = PresolveBudget(1_000_000L)
        val passes = listOf(PresolvePass.SUBSUME_CLAUSES, PresolvePass.ELIMINATE_BLOCKED_CLAUSES)
        val group = PassWindow(passes, false, null, budget, scope, PresolveTuning.DEFAULT)
        var polls = 0
        val token = budget.orSpent(ExecutionControl { ++polls >= 2 })
        group.available = budget.remaining()
        val result = group.take(passes.first(), matrix, PresolveContext.EMPTY, token, { true }, { error("published") })
        group.finish()
        assertTrue(assertNotNull(result).interrupted)
        assertTrue(budget.spent() > 0)
        assertEquals(source.factors.size, matrix.liveSlotCount)
    }

    @Test
    fun `a failed join check should discard every trial before the next window`() = executionScope(2) { scope ->
        val matrix = assertNotNull(PresolveMatrixCodec.load(source))
        val budget = PresolveBudget(1_000_000L)
        val passes = listOf(PresolvePass.SUBSUME_CLAUSES, PresolvePass.ELIMINATE_BLOCKED_CLAUSES)
        val group = PassWindow(passes, false, null, budget, scope, PresolveTuning.DEFAULT)
        group.available = budget.remaining()
        var polls = 0
        val token = budget.orSpent(ExecutionControl { if (++polls == 2) throw IllegalArgumentException() else false })
        assertFailsWith<IllegalArgumentException> {
            group.take(passes.first(), matrix, PresolveContext.EMPTY, token, { true }, { error("published") })
        }
        assertTrue(budget.spent() > 0)
        assertEquals(source.factors.size, matrix.liveSlotCount)
        group.available = budget.remaining()
        val retry = group.take(
            passes.first(), matrix, PresolveContext.EMPTY, budget.orSpent(ExecutionControl.Never), { true },
            { assertTrue(it.liveSlotCount < matrix.liveSlotCount) },
        )
        assertTrue(assertNotNull(retry).changed)
        group.finish()
    }

    @Test
    fun `saturated callers should join independent windows before returning`() {
        executionScope(2) { parent ->
            parent.forkJoin(2) {
                val budget = PresolveBudget(10_000_000L)
                val config = PresolveConfig.parse("off,+clause-subsume,+bce").withEffort(maxRounds = 1)
                    .withPassLanes(4, parent)
                val result = PresolvePipeline.prepareSource(source, config, presolveBudget = budget)
                assertTrue(result.problem.factors.size < source.factors.size)
                assertFalse(result.infeasible)
                assertTrue(budget.invocations.any { it.matrixAnalysis.isNotEmpty() })
            }
        }
    }

    @Test
    fun `unfunded replicas should leave the entire grant with the serial pass`() = executionScope(2) { scope ->
        val matrix = assertNotNull(PresolveMatrixCodec.load(source))
        val budget = PresolveBudget(10L)
        val passes = listOf(PresolvePass.SUBSUME_CLAUSES, PresolvePass.ELIMINATE_BLOCKED_CLAUSES)
        val group = PassWindow(passes, false, null, budget, scope, PresolveTuning.DEFAULT)
        group.available = budget.remaining()
        val result = group.take(passes.first(), matrix, PresolveContext.EMPTY, budget.slice(10), { true }, {})
        assertNull(result)
        assertTrue(budget.remaining() == budget.allowance)
    }

    @Test
    fun `one lane and work scheduled solves should stay on the serial path`() {
        for (width in listOf(1, 4)) {
            val config = PresolveConfig.parse("off,+clause-subsume,+bce").withPassLanes(width)
            val budget = PresolveBudget(10_000_000L)
            val stop = if (width == 1) ExecutionControl.Never else ExecutionControl.workScheduled()
            val result = PresolvePipeline.prepareSource(source, config, cancellation = stop, presolveBudget = budget)
            assertFalse(result.infeasible)
            assertTrue(budget.invocations.isNotEmpty())
            assertTrue(budget.invocations.all { it.matrixAnalysis.isEmpty() })
        }
    }

    @Test
    fun `whole bound and hole passes should retain the earlier refutation and account for the retry`() {
        val budget = PresolveBudget(100_000_000L)
        val token = budget.orSpent(ExecutionControl.Never)
        val model = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
        ).bake(token)
        val config = PresolveConfig.parse("off,+probe-int-holes").withPassLanes(2)
        val result = config.withPassScope(token, budget) { scoped ->
            RootBaker.reseed(model, BakeConfig.from(scoped), token, scope = scoped.passScope)
        }
        assertTrue(budget.invocations.any { it.matrixAnalysis.isNotEmpty() })
        assertTrue(budget.invocations.sumOf { it.work } <= budget.spent())
        assertTrue(budget.probeCalls > 0)
        for (v in 0..1) assertEquals(listOf(1L, 2L, 3L), (0L..3L).filter { it in result.rootIntDomain(v) })
    }

    @Test
    fun `finite rounds and LP harvest should share the borrowed lanes`() {
        val model = intProblem(
            arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 3),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 5),
        ).bake()
        val budget = PresolveBudget(100_000_000L)
        executionScope(2) { scope ->
            val config = PresolveConfig.parse("off,+lp-harvest,+dup-columns").withPassLanes(4, scope)
            assertEquals(2, config.passLanes)
            val prepared = PresolvePipeline.prepareSource(model, config, presolveBudget = budget)
            val result = PresolvePipeline.run(prepared, null, config, false)
            assertFalse(result.stats.infeasible)
            assertTrue(result.problem.factors.size < model.factors.size)
        }
        assertTrue(budget.invocations.any { it.pass == "lp-harvest" && it.matrixAnalysis.isNotEmpty() })
        assertTrue(budget.spent() <= budget.allowance)
    }
}
