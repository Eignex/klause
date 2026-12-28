package com.eignex.klause.theory.qflra

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.constsOf
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class StaticSourceRowIndexTest {
    private fun activeStop(stopped: () -> Boolean = { false }): LinearOperationCancellation =
        LinearOperationCancellation({ ExecutionControl(stopped) }) { false }.also { it.begin() }

    private fun guardRow(variable: Int, positive: Boolean): LinearRow = TaggedLinearRow(
        intArrayOf(Term.ofLit(Lit.make(variable, positive))),
        IntegerConstants(constsOf(longArrayOf(1L)), 1L),
        LinearOp.GE,
    )

    private fun payloadRow(vararg boolTerms: Pair<Int, Boolean>, bound: Long = 10L): LinearRow {
        val refs = IntArray(1 + boolTerms.size)
        val coeffs = LongArray(1 + boolTerms.size)
        refs[0] = Term.ofIntVar(0)
        coeffs[0] = 1L
        for (i in boolTerms.indices) {
            refs[1 + i] = Term.ofLit(Lit.make(boolTerms[i].first, boolTerms[i].second))
            coeffs[1 + i] = 1L
        }
        return TaggedLinearRow(refs, IntegerConstants(constsOf(coeffs), bound), LinearOp.LE)
    }

    private fun disjunctionFactor(rows: List<LinearRow>) =
        Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0).withLinearForm(LinearForm.Disjunction(rows))

    private fun plainFactor(row: LinearRow) =
        Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0).withRows(row)

    private fun indexedRowsFor(
        index: StaticSourceRowIndex,
        variable: Int,
        starts: IntArray,
        stop: LinearOperationCancellation,
    ): List<Int> {
        val trail = IntArrayList().apply { add(variable) }
        val changed = assertNotNull(
            index.changedSourceRows(0, trail, starts, null, stop, includeRecurring = false),
        )
        return List(changed.size) { changed[it] }
    }

    private fun wideGuardIndex(
        guardCount: Int,
        extraPayloadBooleans: Int = 0,
        duplicateGuardCount: Int = 0,
    ): StaticSourceRowIndex {
        val totalBools = guardCount + extraPayloadBooleans
        val rows = ArrayList<LinearRow>(guardCount + duplicateGuardCount + 1)
        for (variable in 0 until guardCount) {
            rows += guardRow(variable, positive = (variable and 1) == 0)
        }
        for (dup in 0 until duplicateGuardCount) {
            val variable = dup % guardCount
            rows += guardRow(variable, positive = (variable and 1) != 0)
        }
        val payloadTerms = ArrayList<Pair<Int, Boolean>>(extraPayloadBooleans + minOf(8, guardCount))
        for (i in 0 until minOf(8, guardCount)) {
            payloadTerms += (i to true)
        }
        for (extra in 0 until extraPayloadBooleans) {
            payloadTerms += ((guardCount + extra) to false)
        }
        rows += payloadRow(*payloadTerms.toTypedArray())
        val problem = intProblem(
            IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(100L), null, null),
            disjunctionFactor(rows),
            numBoolVars = totalBools,
        )
        val source = legacyExactLiraSource(problem)
        return StaticSourceRowIndex(source.model, source.preparedRows, hasSourceDisjunctions = true)
    }

    @Test
    fun `boolean guarded disjunction deduplicates duplicate and payload overlapping guards in row order`() {
        val beforeFactor = plainFactor(payloadRow(4 to true, bound = 5L))
        val guardedDisjunction = disjunctionFactor(
            listOf(
                guardRow(4, positive = true),
                guardRow(1, positive = false),
                payloadRow(3 to true, 1 to false, bound = 10L),
                guardRow(2, positive = true),
                guardRow(4, positive = false),
                guardRow(3, positive = true),
                guardRow(2, positive = true),
                guardRow(0, positive = false),
            ),
        )
        val secondGuardedDisjunction = disjunctionFactor(
            listOf(
                guardRow(2, positive = false),
                payloadRow(3 to false, bound = 8L),
                guardRow(3, positive = true),
            ),
        )
        val recurringDisjunction = disjunctionFactor(
            listOf(
                TaggedLinearRow(
                    intArrayOf(Term.ofIntVar(0)),
                    IntegerConstants(constsOf(longArrayOf(1L)), 1L),
                    LinearOp.LE,
                ),
                TaggedLinearRow(
                    intArrayOf(Term.ofIntVar(0)),
                    IntegerConstants(constsOf(longArrayOf(1L)), 4L),
                    LinearOp.GE,
                ),
            ),
        )
        val problem = intProblem(
            IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(10L), null, null),
            beforeFactor,
            guardedDisjunction,
            secondGuardedDisjunction,
            recurringDisjunction,
            numBoolVars = 6,
        )
        val source = legacyExactLiraSource(problem)
        val index = StaticSourceRowIndex(source.model, source.preparedRows, hasSourceDisjunctions = true)
        val stop = activeStop()

        assertTrue(index.ensureSourceRowIndex(null, stop))

        val starts = assertNotNull(index.sourceRowBoolStarts)
        assertEquals(2, index.boolGuardedDisjunctions.size)
        assertEquals(3, index.boolGuardedDisjunctions[0].payloadPreparedIndex)
        assertEquals(10, index.boolGuardedDisjunctions[1].payloadPreparedIndex)
        assertContentEquals(intArrayOf(12, 13), index.recurringSourceRows)

        val expectedByBool = listOf(
            listOf(3),
            listOf(3),
            listOf(3, 10),
            listOf(3, 10),
            listOf(0, 3),
            emptyList(),
        )
        for (variable in expectedByBool.indices) {
            assertEquals(
                expectedByBool[variable].size,
                starts[variable + 1] - starts[variable],
                "deduplicated count for b$variable",
            )
            assertEquals(
                expectedByBool[variable],
                indexedRowsFor(index, variable, starts, stop),
                "row order for b$variable",
            )
        }

        index.pendingSourceRows.clear()
        val bools = IntArray(6) { LIRA_UNASSIGNED }
        bools[4] = LIRA_TRUE
        index.markChangedSourceBoolean(4)
        assertContentEquals(
            intArrayOf(0, 3),
            assertNotNull(index.sourceRowsToAssert(false, SearchNode(), bools, null, stop)),
        )

        index.pendingSourceRows.clear()
        bools[2] = LIRA_FALSE
        index.markChangedSourceBoolean(2)
        assertContentEquals(
            intArrayOf(3, 10),
            assertNotNull(index.sourceRowsToAssert(false, SearchNode(), bools, null, stop)),
        )
    }

    @Test
    fun `wide boolean guarded disjunction with duplicate guards and payload booleans indexes in linear work`() {
        val guardCount = 10_000
        val extraPayloadBooleans = 8
        val duplicateGuardCount = 64
        val index = wideGuardIndex(guardCount, extraPayloadBooleans, duplicateGuardCount)
        val stop = activeStop()

        assertTrue(index.ensureSourceRowIndex(null, stop))

        val starts = assertNotNull(index.sourceRowBoolStarts)
        val payloadIndex = index.boolGuardedDisjunctions.single().payloadPreparedIndex
        assertEquals(guardCount + duplicateGuardCount, payloadIndex)
        assertEquals(guardCount + extraPayloadBooleans, starts[guardCount + extraPayloadBooleans])
        for (variable in 0 until guardCount + extraPayloadBooleans) {
            assertEquals(1, starts[variable + 1] - starts[variable])
        }
        for (sample in intArrayOf(0, 7, 63, guardCount / 2, guardCount - 1, guardCount + extraPayloadBooleans - 1)) {
            assertEquals(listOf(payloadIndex), indexedRowsFor(index, sample, starts, stop))
        }
    }

    @Test
    fun `wide boolean guard scan stops on active cancellation poll and recovers on retry`() {
        val guardCount = 10_000
        val index = wideGuardIndex(guardCount)
        var checks = 0
        val stop = activeStop { ++checks >= 3 }

        assertFalse(index.ensureSourceRowIndex(null, stop))
        assertNull(index.sourceRowBoolStarts)

        val freshStop = activeStop()
        assertTrue(index.ensureSourceRowIndex(null, freshStop))
        val starts = assertNotNull(index.sourceRowBoolStarts)
        assertEquals(guardCount, starts[guardCount])
    }

    @Test
    fun `wide boolean guard scan charges visits and stops when work budget is exhausted`() {
        val guardCount = 10_000
        val index = wideGuardIndex(guardCount)
        val budget = ArithmeticBudget(ExecutionControl.Never, limit = 22_000L)
        val stop = LinearOperationCancellation({ budget }) { false }.also { it.begin() }

        assertFalse(index.ensureSourceRowIndex(budget.accounting, stop))
        assertNull(index.sourceRowBoolStarts)
        assertTrue(budget.limitReached)
    }
}
