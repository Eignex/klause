package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SourcePresolveOccurrencesTest {
    @Test
    fun `source deltas should select readers in the current dense order`() {
        val source = Problem(
            0, 3, Array(3) { IntDomain(0, 5) },
            listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 3),
            ),
        )
        val occurrences = assertNotNull(SourcePresolveOccurrences.build(source, ExecutionControl.Never))
        assertTrue(occurrences.apply(SourceDelta(droppedIndices = intArrayOf(0)), ExecutionControl.Never))

        assertTrue(occurrences.apply(SourceDelta(droppedIndices = intArrayOf(0)), ExecutionControl.Never))

        assertFalse(occurrences.index.hasOneIntReader(2) {})
    }

    @Test
    fun `a stopped boolean count should leave the next query complete`() {
        val source = Problem(2, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
        val occurrences = assertNotNull(SourcePresolveOccurrences.build(source, ExecutionControl.Never))
        var polls = 0

        val interrupted = ScanMeter(ExecutionControl { ++polls == 2 }).use { occurrences.index.booleanUses(it) }

        assertNull(interrupted)
        assertContentEquals(intArrayOf(1, 1), occurrences.index.booleanUses())
    }
}
