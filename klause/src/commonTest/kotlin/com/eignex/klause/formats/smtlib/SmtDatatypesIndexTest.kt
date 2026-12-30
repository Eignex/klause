package com.eignex.klause.formats.smtlib

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtDatatypesIndexTest {
    @Test
    fun `unindexed operator lookup stays constant as datatype declarations grow`() {
        fun measureMissWork(datatypeCount: Int): Long {
            var work = 0L
            val scope = SmtLibScope(ExecutionControl(accounting = WorkMeter { work += it }))
            val script = buildString {
                for (i in 0 until datatypeCount) {
                    append("(declare-datatype D")
                    append(i)
                    append(" ((c0_")
                    append(i)
                    append(") (c1_")
                    append(i)
                    append(" (s0_")
                    append(i)
                    append(" Int) (s1_")
                    append(i)
                    append(" Bool))))\n")
                }
            }
            for (command in SExprReader(script).readAll()) {
                assertTrue(scope.command(command))
            }
            work = 0L
            assertFalse(scope.datatypes.hasOperator("and"))
            assertNull(scope.datatypes.resolve("and", listOf(SmtSort.Bool, SmtSort.Bool)))
            return work
        }

        assertEquals(measureMissWork(datatypeCount = 1), measureMissWork(datatypeCount = 32))
    }

    @Test
    fun `operator index stays isolated across snapshots and scope removal`() {
        val scope = SmtLibScope(ExecutionControl.Never, trackUndo = true)
        assertTrue(scope.command(SExprReader("(declare-datatype Color ((red) (green)))").readAll().single()))
        val mark = scope.mark()
        assertTrue(scope.command(SExprReader("(declare-datatype Box ((box (item Int))))").readAll().single()))
        val snapshot = scope.datatypes.snapshot(ExecutionControl.Never)

        scope.rollback(mark)

        assertFalse(scope.datatypes.hasOperator("box"))
        assertFalse(scope.datatypes.hasOperator("item"))
        assertNull(scope.datatypes.monomorphicSort("box"))
        assertNull(scope.datatypes.resolve("box", listOf(SmtSort.Int)))
        assertNull(scope.datatypes.resolve("item", listOf(SmtSort.Uninterpreted("Box"))))
        assertEquals(setOf("red", "green"), scope.datatypes.operatorNames)

        assertTrue(snapshot.hasOperator("box"))
        assertTrue(snapshot.hasOperator("item"))
        assertEquals(SmtSort.Uninterpreted("Box"), snapshot.monomorphicSort("box"))
        assertNotNull(snapshot.resolve("box", listOf(SmtSort.Int)))
        assertNotNull(snapshot.resolve("item", listOf(SmtSort.Uninterpreted("Box"))))

        assertTrue(scope.command(SExprReader("(declare-datatype Crate ((box (item Bool))))").readAll().single()))
        assertEquals(SmtSort.Uninterpreted("Crate"), scope.datatypes.monomorphicSort("box"))
        val crateItem = assertNotNull(scope.datatypes.resolve("item", listOf(SmtSort.Uninterpreted("Crate"))))
        assertEquals(SmtSort.Bool, crateItem.result)
        assertEquals(SmtSort.Uninterpreted("Box"), snapshot.monomorphicSort("box"))
        val boxItem = assertNotNull(snapshot.resolve("item", listOf(SmtSort.Uninterpreted("Box"))))
        assertEquals(SmtSort.Int, boxItem.result)
    }
}
