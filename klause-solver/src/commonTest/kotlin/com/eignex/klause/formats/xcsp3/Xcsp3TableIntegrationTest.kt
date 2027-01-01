package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class Xcsp3TableIntegrationTest {

    @Test
    fun `negative tables should preserve values beyond the 32-bit range`() {
        val source = Xcsp3.parse("""
            <instance type="CSP">
              <variables><var id="x">4294967296..4294967297</var></variables>
              <constraints><extension><list>x</list><conflicts>4294967296</conflicts></extension></constraints>
            </instance>
        """.trimIndent())

        val result = source.problem.bake().solve()

        assertTrue(result is SolveResult.Sat)
        assertEquals(4294967297L, result.assignment.ints[source.intVarNames.getValue("x")])
    }

    @Test
    fun `negative table should forbid intervals at integer limits`() {
        val intervals = listOf(
            "-2147483648..-2147483647" to -2147483648L,
            "2147483646..2147483647" to 2147483647L,
            "${Long.MIN_VALUE}..${Long.MIN_VALUE + 1}" to Long.MIN_VALUE,
            "${Long.MAX_VALUE - 1}..${Long.MAX_VALUE}" to Long.MAX_VALUE,
        )
        for ((interval, value) in intervals) {
            val source = Xcsp3.parse("""
                <instance>
                  <variables><var id="x">$value</var></variables>
                  <constraints><extension><list>x</list><conflicts>$interval</conflicts></extension></constraints>
                </instance>
            """.trimIndent())

            val result = source.problem.bake().solve()

            assertTrue(result is SolveResult.Unsat, interval)
        }
    }

    @Test
    fun `negative table over wide domains should parse compactly without complementation`() {
        val source = Xcsp3.parse("""
            <instance type="CSP">
              <variables>
                <var id="x">0..1000000</var>
                <var id="y">0..1000000</var>
              </variables>
              <constraints>
                <extension>
                  <list>x y</list>
                  <conflicts>(0,0)(500000,500000)</conflicts>
                </extension>
              </constraints>
            </instance>
        """.trimIndent())

        val conflictTables = source.problem.factors.filterIsInstance<ConflictTable>()
        assertEquals(1, conflictTables.size)
        assertEquals(0, source.problem.factors.filterIsInstance<Table>().size)

        val x = source.intVarNames.getValue("x")
        val y = source.intVarNames.getValue("y")
        val baked = source.problem.bake()
        assertIs<SolveResult.Unsat>(baked.solve(x to 0L, y to 0L))
        assertIs<SolveResult.Sat>(baked.solve(x to 0L, y to 1L))
    }

    @Test
    fun `cancelling budgeted conflict table complementation should leave source intact`() {
        val source = Xcsp3.parse("""
            <instance type="CSP">
              <variables>
                <var id="x">0..15</var>
                <var id="y">0..15</var>
              </variables>
              <constraints>
                <extension>
                  <list>x y</list>
                  <conflicts>(0,0)(1,2..4)(*,15)</conflicts>
                </extension>
              </constraints>
            </instance>
        """.trimIndent())

        assertEquals(1, source.problem.factors.filterIsInstance<ConflictTable>().size)

        var polls = 0
        val cancelled = source.problem.structurallyPresolved(ExecutionControl { ++polls > 3 })
        assertEquals(1, source.problem.factors.filterIsInstance<ConflictTable>().size)
        assertEquals(1, cancelled.factors.filterIsInstance<ConflictTable>().size)

        val completed = source.problem.structurallyPresolved()
        assertEquals(0, completed.factors.filterIsInstance<ConflictTable>().size)
        assertEquals(1, completed.factors.filterIsInstance<Table>().size)

        val x = source.intVarNames.getValue("x")
        val y = source.intVarNames.getValue("y")
        val baked = completed.bake()
        assertIs<SolveResult.Unsat>(baked.solve(x to 1L, y to 3L))
        assertIs<SolveResult.Unsat>(baked.solve(x to 7L, y to 15L))
        assertIs<SolveResult.Sat>(baked.solve(x to 1L, y to 5L))
    }
}
