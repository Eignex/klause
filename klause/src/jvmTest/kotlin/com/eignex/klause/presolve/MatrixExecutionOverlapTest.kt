package com.eignex.klause.presolve

import com.eignex.util.concurrent.executionScope
import java.util.concurrent.CountDownLatch
import java.util.concurrent.CyclicBarrier
import java.util.concurrent.TimeUnit
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixExecutionOverlapTest {
    private val tuning = PresolveTuning(matrixMinCandidates = 2)

    @Test
    fun `the second chunk can finish before the first without reordering publication`() {
        val budget = PresolveBudget(1000)
        val later = CountDownLatch(1)
        val proposals = IntArray(8)
        MatrixExecution(2).run(budget.slice(1000), tuning, 8) { workers ->
            val batch = assertNotNull(workers)
            val end = batch.prefix(0, 8) { 10L }
            assertTrue(batch.analyze(0, end) { lane, from, limit, meter ->
                if (lane == 0) assertTrue(later.await(5, TimeUnit.SECONDS))
                for (i in from until limit) {
                    meter.charge(1L)
                    proposals[i] = i + 1
                }
                if (lane == 1) later.countDown()
            })
            assertContentEquals(IntArray(8) { it + 1 }, proposals)
        }
        assertEquals(proposals.size.toLong(), budget.spent())
    }

    @Test
    fun `both occupied parent lanes can settle all nested chunks`() {
        val start = CyclicBarrier(2)
        val totals = LongArray(2)
        val candidates = 8
        executionScope(2) { parent ->
            parent.forkJoin(2) { outer ->
                val budget = PresolveBudget(1000)
                start.await(5, TimeUnit.SECONDS)
                MatrixExecution(4, parent).run(budget.slice(1000), tuning, candidates) { workers ->
                    val batch = assertNotNull(workers)
                    val end = batch.prefix(0, candidates) { 10L }
                    assertTrue(batch.analyze(0, end) { _, from, limit, meter ->
                        meter.charge((limit - from).toLong())
                    })
                    totals[outer] = budget.spent()
                }
            }
        }
        assertContentEquals(LongArray(totals.size) { candidates.toLong() }, totals)
    }
}
