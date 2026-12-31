package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.RetainedArithmeticCursor
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue

class QuadraticTraversalCursorTest {
    @Test
    fun `native completion overspend should pause before another finite assignment`() {
        var native = 0L
        val completed = mutableListOf<Long>()
        val cursor = traversal(IntDomain(0, 1), nativeWork = { native }) { sample ->
            sequence {
                native += 10
                completed += sample.intValue(0)
                yield(QuadraticBranchResult.Unknown)
            }
        }

        cursor.use {
            repeat(10) {
                if (completed.isEmpty()) cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 1) { true }
            }
            assertEquals(1, completed.size)
            val before = cursor.work
            assertNull(cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 1) { true })
            assertEquals(before, cursor.work)
            assertEquals(1, completed.size)
            repeat(30) {
                if (!cursor.isDone) cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 1) { true }
            }
        }

        assertTrue(cursor.isDone)
        assertEquals(listOf(0L, 1L), completed.sorted())
        assertEquals(20L, native)
    }

    @Test
    fun `a suspended exact branch should resume before another finite candidate`() {
        var native = 0L
        var opened = 0
        var completed = 0
        val cursor = traversal(nativeWork = { native }) {
            opened++
            sequence {
                native++
                yield(null)
                yield(QuadraticBranchResult.Unknown)
            }
        }
        val publish: (QuadraticBranchResult) -> Boolean = {
            completed++
            true
        }
        cursor.use {
            assertNull(cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 1, onBranch = publish))
            assertEquals(0, completed)
            cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 1, onBranch = publish)
        }

        assertEquals(1, opened)
        assertEquals(1, completed)
    }

    @Test
    fun `a turn that ends inside a branch should keep it for the next turn`() {
        var ended = false
        var opened = 0
        var completed = 0
        val cursor = traversal {
            opened++
            sequence {
                ended = true
                yield(null)
                yield(QuadraticBranchResult.Unknown)
            }
        }
        fun turn() = cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, -1, ExecutionControl { ended }) {
            completed++
            true
        }

        cursor.use {
            assertNull(turn())
            assertEquals(0, completed)
            ended = false
            repeat(10) { if (completed == 0) turn() }
        }

        assertEquals(1, opened)
        assertEquals(1, completed)
    }

    @Test
    fun `closing traversal should discard a pending candidate and reject resumption`() {
        val cursor = traversal(IntDomain(0, 1)) { error("zero slice cannot complete a candidate") }
        assertNull(cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 0) { true })

        cursor.close()
        cursor.close()

        assertFailsWith<IllegalStateException> {
            cursor.advance(ExecutionControl.Never, Long.MAX_VALUE, 1) { true }
        }
    }

    private fun traversal(
        vararg domains: IntDomain,
        nativeWork: () -> Long = { 0 },
        completion: (Sample) -> Sequence<QuadraticBranchResult?>,
    ) = QuadraticTraversalCursor(
        intColumns(*domains).bake(),
        BacktrackParams(randomSeed = 0L),
        SolveStatsSink("quadratic").also { it.start() },
        nativeWork,
    ) { sample, _ -> RetainedArithmeticCursor { completion(sample).iterator() } }
}
