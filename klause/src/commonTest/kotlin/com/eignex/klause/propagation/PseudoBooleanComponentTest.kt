package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class PseudoBooleanComponentTest {
    @Test
    fun `a row added after the session opened should force the literals it cannot do without`() {
        val rows = PseudoBooleanComponent()
        val session = SearchSession(listOf(rows))
        assertIs<ComponentResult.Consistent>(session.initialize())

        rows.addRow(arrayOf(bigIntOf(4L), BIG_TWO, BIG_ONE), intArrayOf(0, 2, 5), bigIntOf(5L), session)

        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(0))
        assertNull(session.boolValue(1))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertEquals(false, session.boolValue(2))
    }

    @Test
    fun `a row should force again after a retraction that skipped levels it did not see`() {
        val rows = PseudoBooleanComponent()
        val session = SearchSession(listOf(rows))
        assertIs<ComponentResult.Consistent>(session.initialize())
        rows.addRow(arrayOf(BIG_TWO, BIG_ONE, BIG_ONE), intArrayOf(0, 2, 4), BIG_TWO, session)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(20)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertEquals(true, session.boolValue(1))

        session.popTo(1)

        assertNull(session.boolValue(1))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))
        assertEquals(true, session.boolValue(0))
        assertNull(session.boolValue(2))
    }

    @Test
    fun `a refuted row should explain itself with the literals it lost`() {
        val rows = PseudoBooleanComponent()
        val session = SearchSession(listOf(rows))
        assertIs<ComponentResult.Consistent>(session.initialize())
        rows.addRow(arrayOf(BIG_TWO, BIG_ONE, BIG_ONE), intArrayOf(0, 2, 4), BIG_TWO, session)
        rows.addRow(arrayOf(BIG_ONE, BIG_ONE), intArrayOf(3, 5), BIG_ONE, session)

        val result = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(1)))

        assertEquals(setOf(3, 5), result.explanation?.literals?.toSet())
    }

    @Test
    fun `a forced literal should be explained by the literals the row had lost`() {
        val rows = PseudoBooleanComponent()
        val session = SearchSession(listOf(rows))
        assertIs<ComponentResult.Consistent>(session.initialize())
        rows.addRow(arrayOf(BIG_ONE, BIG_ONE, BIG_ONE), intArrayOf(0, 2, 4), BIG_ONE, session)
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(1)))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(3)))

        assertEquals(setOf(0, 2, 4), rows.reasonFor(4)?.literals?.toSet())
    }

    @Test
    fun `a row with weights beyond a machine word should force its heaviest literal`() {
        val rows = PseudoBooleanComponent()
        val session = SearchSession(listOf(rows))
        assertIs<ComponentResult.Consistent>(session.initialize())

        rows.addRow(arrayOf(BIG_ONE shl 90, BIG_ONE shl 89, BIG_ONE), intArrayOf(0, 2, 4), BIG_ONE shl 90, session)

        assertIs<ComponentResult.Consistent>(session.propagate())
        assertEquals(true, session.boolValue(0))
        assertNull(session.boolValue(1))
    }

    @Test
    fun `rows that no assignment satisfies should refute the root of every later check`() {
        val rows = PseudoBooleanComponent()
        val session = SearchSession(listOf(rows))
        assertIs<ComponentResult.Consistent>(session.initialize())
        rows.addRow(arrayOf(BIG_ONE, BIG_ONE), intArrayOf(0, 2), BIG_TWO, session)
        rows.addRow(arrayOf(BIG_ONE, BIG_ONE), intArrayOf(1, 3), BIG_ONE, session)

        repeat(2) { assertIs<ComponentResult.Conflict>(session.propagate()) }
    }
}
