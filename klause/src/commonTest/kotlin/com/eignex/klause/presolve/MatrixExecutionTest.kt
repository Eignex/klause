package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.linear.LinearSubSumAggregation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MatrixExecutionTest {
    private val tuning = PresolveTuning(matrixMinCandidates = 2, matrixBatchSize = 4)

    @Test
    fun `one lane and work scheduled controls should keep serial execution`() {
        val budget = PresolveBudget(1000)
        MatrixExecution(1).run(budget.slice(1000), tuning, 8) { assertNull(it) }
        val scheduled = budget.orSpent(ExecutionControl.workScheduled())
        MatrixExecution(4).run(scheduled, tuning, 8) { assertNull(it) }
    }

    @Test
    fun `nested grants should admit only a fully funded prefix and charge actual visits`() {
        val budget = PresolveBudget(1000)
        val perItem = 7L
        val token = budget.slice(40) or budget.slice(21)
        executionScope(2) { parent ->
            parent.forkJoin(2) { lane ->
                if (lane == 0) MatrixExecution(4, parent).run(token, tuning, 8) { workers ->
                    val batch = assertNotNull(workers)
                    assertEquals(2, batch.width)
                    val end = batch.prefix(0, 8) { 10L }
                    assertEquals(2, end)
                    assertTrue(batch.analyze(0, end) { _, from, until, meter ->
                        meter.charge((until - from) * perItem)
                    })
                    assertEquals(end * perItem, budget.spent())
                    assertEquals(end, batch.prefix(end, 8) { 10L })
                }
            }
        }
    }

    @Test
    fun `a failed child should settle charged work and discard publication`() {
        val budget = PresolveBudget(1000)
        val token = budget.slice(1000)
        val failure = IllegalStateException()
        val paid = 7L
        val caught = assertFailsWith<IllegalStateException> {
            MatrixExecution(2).run(token, tuning, 4) { workers ->
                val batch = assertNotNull(workers)
                val end = batch.prefix(0, 4) { 10L }
                batch.analyze(0, end) { lane, _, _, meter ->
                    if (lane == 0) {
                        meter.charge(paid)
                        throw failure
                    }
                }
            }
        }
        assertEquals(failure, caught)
        assertEquals(paid, budget.spent())
    }

    @Test
    fun `a stop after the join should retain work without publishing findings`() {
        val budget = PresolveBudget(1000)
        val token = budget.orSpent(ExecutionControl { budget.spent() > 0L })
        MatrixExecution(2).run(token, tuning, 4) { workers ->
            val batch = assertNotNull(workers)
            val end = batch.prefix(0, 4) { 10L }
            assertFalse(batch.analyze(0, end) { _, from, limit, meter ->
                meter.charge((limit - from).toLong())
            })
            assertEquals(end.toLong(), budget.spent())
        }
    }

    @Test
    fun `source preparation should use the solve width and preserve the serial grant`() {
        val clauses = List(48) { i -> clause(pos(2 * i), neg(2 * i + 1)) }
        val problem = Problem(96, 0, emptyArray(), clauses)
        fun run(width: Int): PresolveBudget {
            val budget = PresolveBudget(1000000)
            val config = PresolveConfig.parse("off,+bce").withMatrixLanes(width).withEffort(maxRounds = 1)
            val reduced = PresolvePipeline.prepareSource(problem, config, presolveBudget = budget)
            assertFalse(reduced.infeasible)
            assertTrue(reduced.problem.factors.isEmpty())
            return budget
        }
        val serial = run(1)
        val parallel = run(2)
        assertEquals(serial.spent(), parallel.spent())
        assertTrue(serial.invocations.all { it.matrixAnalysis.isEmpty() })
        assertTrue(parallel.invocations.any { it.matrixAnalysis.values.any { value -> value > 0 } })
    }

    @Test
    fun `earlier deletion should invalidate a later miss and preserve reverse repairs`() {
        val problem = Problem(5, 0, emptyArray(), listOf(
            clause(pos(0), pos(1)), clause(neg(0), pos(2)), clause(pos(3)), clause(pos(4)),
        ))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false, tuning = tuning))
        val budget = PresolveBudget(10000)
        val result = BlockedClauseElimination.eliminateOnMatrix(
            matrix, matrix.newCursor(), setOf(2), budget.slice(10000), execution = MatrixExecution(2),
        )
        assertFalse(result.interrupted)
        assertEquals(0, matrix.liveSlotCount)
        val original = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false, tuning = tuning))
        val serial = PresolveBudget(10000)
        BlockedClauseElimination.eliminateOnMatrix(
            original, original.newCursor(), setOf(2), serial.slice(10000),
        )
        assertEquals(serial.spent(), budget.spent())
        val values = booleanArrayOf(true, false, false, false, false)
        matrix.composedRebuilds().rebuildInto(values)
        assertTrue(clausesHold(problem.factors, values))
        assertFalse(values[2])
    }

    @Test
    fun `a funded prefix should preserve the serial polling point in an interrupted tail`() {
        val eq = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val rows = List(21) { Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12 + it) }
        val problem = Problem(0, 3, Array(3) { IntDomain(-5, 5) }, listOf(eq) + rows)
        fun run(width: Int): Pair<Long, List<Int>> {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false, tuning = tuning))
            val budget = PresolveBudget(155)
            val result = LinearSubSumAggregation.sparsifyOnMatrix(
                matrix, matrix.newCursor(), budget.slice(155), execution = MatrixExecution(width),
            )
            assertTrue(result.interrupted)
            assertTrue(result.changed)
            return budget.spent() to List(matrix.slotCount) { assertNotNull(matrix.rowOrNull(it)).size }
        }
        assertEquals(run(1), run(2))
    }

    @Test
    fun `fixed premise rewrites should match serial coefficients and work across batches and tail`() {
        val eq = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val targets = List(9) { Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12 + it) }
        val problem = Problem(0, 3, Array(3) { IntDomain(-5, 5) }, listOf(eq) + targets)
        fun run(width: Int): Pair<Long, List<String>> {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false, tuning = tuning))
            val budget = PresolveBudget(10000)
            val result = LinearSubSumAggregation.sparsifyOnMatrix(
                matrix, matrix.newCursor(), budget.slice(10000), execution = MatrixExecution(width),
            )
            assertTrue(result.changed)
            assertFalse(result.interrupted)
            return budget.spent() to (0 until matrix.slotCount).map { slot ->
                val row = assertNotNull(matrix.rowOrNull(slot) as? MatrixRow.LongRow)
                row.refs.contentToString() + row.coeffs.contentToString() + row.upper
            }
        }
        assertEquals(run(1), run(2))
    }
}
