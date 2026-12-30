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
    private fun parseSort(expr: SExpr, parameters: Map<String, SmtSort>): SmtSort = when (expr) {
        is SExpr.Atom -> when (expr.text) {
            "Int" -> SmtSort.Int
            "Bool" -> SmtSort.Bool
            "Real" -> SmtSort.Real
            else -> parameters[expr.text] ?: SmtSort.Uninterpreted(expr.text)
        }
        is SExpr.SList -> {
            val head = (expr.items.first() as SExpr.Atom).text
            SmtSort.Uninterpreted(head, expr.items.drop(1).map { parseSort(it, parameters) })
        }
    }

    private fun declareAll(datatypes: SmtDatatypes, script: String) {
        for (command in SExprReader(script).readAll()) {
            datatypes.declare(command as SExpr.SList, ::parseSort)
        }
    }

    @Test
    fun `unindexed operator lookup stays constant as datatype declarations grow`() {
        fun measureMissWork(datatypeCount: Int): Long {
            var work = 0L
            val datatypes = SmtDatatypes(ExecutionControl(accounting = WorkMeter { work += it }))
            val declarations = buildString {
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
            declareAll(datatypes, declarations)
            work = 0L
            assertFalse(datatypes.hasOperator("and"))
            assertNull(datatypes.resolve("and", listOf(SmtSort.Bool, SmtSort.Bool)))
            return work
        }

        assertEquals(measureMissWork(datatypeCount = 1), measureMissWork(datatypeCount = 32))
    }

    @Test
    fun `operator index stays isolated across snapshots and scope removal`() {
        val datatypes = SmtDatatypes(ExecutionControl.Never)
        declareAll(
            datatypes,
            """
            (declare-datatype Color ((red) (green)))
            (declare-datatype Box ((box (item Int))))
            """.trimIndent(),
        )
        val snapshot = datatypes.snapshot(ExecutionControl.Never)

        datatypes.removeDeclared(listOf("Box"))

        assertFalse(datatypes.hasOperator("box"))
        assertFalse(datatypes.hasOperator("item"))
        assertNull(datatypes.monomorphicSort("box"))
        assertNull(datatypes.resolve("box", listOf(SmtSort.Int)))
        assertNull(datatypes.resolve("item", listOf(SmtSort.Uninterpreted("Box"))))
        assertEquals(setOf("red", "green"), datatypes.operatorNames)

        assertTrue(snapshot.hasOperator("box"))
        assertTrue(snapshot.hasOperator("item"))
        assertEquals(SmtSort.Uninterpreted("Box"), snapshot.monomorphicSort("box"))
        assertNotNull(snapshot.resolve("box", listOf(SmtSort.Int)))
        assertNotNull(snapshot.resolve("item", listOf(SmtSort.Uninterpreted("Box"))))

        declareAll(datatypes, "(declare-datatype Crate ((box (item Bool))))")
        assertEquals(SmtSort.Uninterpreted("Crate"), datatypes.monomorphicSort("box"))
        val crateItem = assertNotNull(datatypes.resolve("item", listOf(SmtSort.Uninterpreted("Crate"))))
        assertEquals(SmtSort.Bool, crateItem.result)
        assertEquals(SmtSort.Uninterpreted("Box"), snapshot.monomorphicSort("box"))
        val boxItem = assertNotNull(snapshot.resolve("item", listOf(SmtSort.Uninterpreted("Box"))))
        assertEquals(SmtSort.Int, boxItem.result)
    }
}
