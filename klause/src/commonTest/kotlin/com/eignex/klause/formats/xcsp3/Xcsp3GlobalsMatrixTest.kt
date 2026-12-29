package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.table.Element
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class Xcsp3GlobalsMatrixTest {

    @Test
    fun `matrix results should follow coordinate and selected cell moves`() {
        val parsed = parse(
            "<element><matrix>(a,b)(b,a)</matrix><index>i j</index><value>v</value></element>",
            """
            <var id="a">0..1</var><var id="b">0..1</var>
            <var id="i">0..1</var><var id="j">0..1</var><var id="v">0..1</var>
            """.trimIndent(),
        )
        val names = parsed.intVarNames
        val state = sweptState(parsed, mapOf("a" to 0L, "b" to 1L, "i" to 0L, "j" to 0L))

        for ((move, selected) in listOf(
            Move.IntSet(names.getValue("i"), 1) to 1L,
            Move.IntSet(names.getValue("b"), 0) to 0L,
        )) {
            val predicted = state.netDelta(move)
            state.apply(move)

            assertEquals(selected, state.assignment.intValue(names.getValue("v")))
            assertEquals(0L, predicted)
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `matrix result repairs should select fixed cells through source coordinates`() {
        for ((rowOffset, colOffset) in listOf(0L to 0L, -2L to 5L)) {
            val parsed = parse(
                """
                <element startRowIndex="$rowOffset" startColIndex="$colOffset">
                  <matrix>(a,a)(a,b)</matrix><index>i j</index><value>v</value>
                </element>
                <intension>eq(v,1)</intension>
                """.trimIndent(),
                """
                <var id="a">0</var><var id="b">1</var>
                <var id="i">$rowOffset..${rowOffset + 1}</var>
                <var id="j">$colOffset..${colOffset + 1}</var><var id="v">0..1</var>
                """.trimIndent(),
            )
            val names = parsed.intVarNames
            val state = sweptState(parsed, mapOf("a" to 0L, "b" to 1L, "i" to rowOffset, "j" to colOffset))
            state.moveSink.addChannelingIntSet(state, names.getValue("v"), 1)

            state.apply(state.moveSink.list.single())

            assertEquals(rowOffset + 1, state.assignment.intValue(names.getValue("i")))
            assertEquals(colOffset + 1, state.assignment.intValue(names.getValue("j")))
            assertEquals(1L, state.assignment.intValue(names.getValue("v")))
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `matrix result repairs should change an admissible selected cell`() {
        val parsed = parse(
            """
            <element><matrix>(a,b)(b,b)</matrix><index>i j</index><value>v</value></element>
            <intension>eq(v,1)</intension>
            """.trimIndent(),
            """
            <var id="a">0..1</var><var id="b">0</var>
            <var id="i">0</var><var id="j">0</var><var id="v">0..1</var>
            """.trimIndent(),
        )
        val state = sweptState(parsed, mapOf("a" to 0L))
        state.moveSink.addChannelingIntSet(state, parsed.intVarNames.getValue("v"), 1)
        val move = state.moveSink.list.single()
        val before = state.cost
        val predicted = state.netDelta(move)

        state.apply(move)

        assertEquals(1L, state.assignment.intValue(parsed.intVarNames.getValue("a")))
        assertEquals(before + predicted, state.cost)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `matrix result repairs should respect source and output protections`() {
        for (protection in listOf(
            "row pin",
            "column pin",
            "output pin",
            "row owner",
            "index owner",
            "output owner",
        )) {
            val parsed = parse(
                "<element><matrix>(a,a)(a,b)</matrix><index>i j</index><value>v</value></element>",
                """
                <var id="a">0</var><var id="b">1</var>
                <var id="i">0..1</var><var id="j">0..1</var><var id="v">0..1</var>
                """.trimIndent(),
            )
            val names = parsed.intVarNames
            val protected = when (protection) {
                "row pin", "row owner" -> names.getValue("i")
                "column pin" -> names.getValue("j")
                "index owner" -> parsed.problem.factors.filterIsInstance<Element>().single().idx
                else -> names.getValue("v")
            }
            val values = mapOf("a" to 0L, "b" to 1L, "i" to 0L, "j" to 0L)
            val state = if (protection.endsWith("pin")) {
                sweptState(parsed, values, Assumptions.None.withInt(protected, 0))
            } else {
                sweptState(parsed, values, owned = protected)
            }

            state.moveSink.addChannelingIntSet(state, names.getValue("v"), 1)

            assertTrue(state.moveSink.list.isEmpty(), protection)
        }
    }

    @Test
    fun `variable matrix selection should preserve source values with axis offsets`() {
        for ((rowOffset, colOffset) in listOf(0L to 0L, -3L to 5L, Int.MAX_VALUE.toLong() to 0L)) {
            val parsed = parse(
                """
                <element startRowIndex="$rowOffset" startColIndex="$colOffset">
                  <matrix>m[][]</matrix><index>i j</index><value>v</value>
                </element>
                """.trimIndent(),
                """
                <array id="m" size="[2][2]">
                  <domain for="m[0][0]">1</domain><domain for="m[0][1]">2</domain>
                  <domain for="m[1][0]">3</domain><domain for="m[1][1]">4</domain>
                </array>
                <var id="i">$rowOffset..${rowOffset + 1L}</var>
                <var id="j">$colOffset..${colOffset + 1L}</var><var id="v">1..4</var>
                """.trimIndent(),
            )

            assertEquals(1, factorsOf(parsed).filterIsInstance<Element>().size)
            val expected = (0..1).flatMap { row ->
                (0..1).map { col ->
                    listOf(1L, 2L, 3L, 4L, rowOffset + row, colOffset + col, (2 * row + col + 1).toLong())
                }
            }.toSet()
            assertEquals(expected, solutions(parsed, 7))
        }
    }

    @Test
    fun `variable matrix selection should preserve repeated cells and result aliases`() {
        for (value in listOf("v", "a")) {
            val parsed = parse(
                "<element><matrix>(a,b)(b,a)</matrix><index>i j</index><value>$value</value></element>",
                """
                <var id="a">0..1</var><var id="b">0..1</var>
                <var id="i">0..1</var><var id="j">0..1</var>
                ${if (value == "v") "<var id=\"v\">0..1</var>" else ""}
                """.trimIndent(),
            )
            val expected = mutableSetOf<List<Long>>()
            for (a in 0L..1L) {
                for (b in 0L..1L) {
                    for (row in 0L..1L) {
                        for (col in 0L..1L) {
                            val selected = if (row == col) a else b
                            if (value == "v") {
                                expected += listOf(a, b, row, col, selected)
                            } else if (a == selected) {
                                expected += listOf(a, b, row, col)
                            }
                        }
                    }
                }
            }

            assertEquals(expected, solutions(parsed, if (value == "v") 5 else 4))
        }
    }

    @Test
    fun `out of range matrix axes should not select an aliased flat position`() {
        for ((row, col) in listOf(-1 to 2, 1 to -1)) {
            val parsed = parse(
                "<element><matrix>(a,b)(b,a)</matrix><index>i j</index><value>a</value></element>",
                """
                <var id="a">0..1</var><var id="b">0..1</var>
                <var id="i">$row</var><var id="j">$col</var>
                """.trimIndent(),
            )

            assertTrue(solutions(parsed, 4).isEmpty())
        }
    }

    @Test
    fun `affine matrix coordinates should preserve source solutions`() {
        for (equality in listOf("eq(add(day,1),row)", "eq(row,add(day,1))")) {
            val parsed = parse(
                """
                <intension>$equality</intension>
                <element startRowIndex="1"><matrix>(a,b)(b,a)</matrix><index>row col</index><value>v</value></element>
                """.trimIndent(),
                """
                <var id="a">0</var><var id="b">9</var><var id="day">0..1</var>
                <var id="row">1..2</var><var id="col">0..1</var><var id="v">9</var>
                """.trimIndent(),
            )

            assertEquals(
                setOf(listOf(0L, 9L, 0L, 1L, 1L, 9L), listOf(0L, 9L, 1L, 2L, 0L, 9L)),
                solutions(parsed, 6),
            )
        }
    }

    @Test
    fun `an element repair should move through declared affine coordinate chains`() {
        val parsed = parse(
            """
            <intension>eq(add(day,1),shift)</intension><intension>eq(row,add(shift,1))</intension>
            <element startRowIndex="2"><matrix>(a,b)(b,a)</matrix><index>row col</index><value>v</value></element>
            """.trimIndent(),
            """
            <var id="a">0</var><var id="b">9</var><var id="day">0..1</var><var id="shift">1..2</var>
            <var id="row">2..3</var><var id="col">0..1</var><var id="v">9</var>
            """.trimIndent(),
        )
        val problem = parsed.problem
        val names = parsed.intVarNames
        val day = names.getValue("day")
        val col = names.getValue("col")
        val state = LocalSearchState(problem.bake(), Random(5), Assumptions(ints = mapOf(col to 0L)))
        state.assignment.setInt(names.getValue("b"), 9)
        state.assignment.setInt(day, 0)
        state.assignment.setInt(names.getValue("shift"), 1)
        state.assignment.setInt(names.getValue("row"), 2)
        state.assignment.setInt(col, 0)
        state.assignment.setInt(names.getValue("v"), 9)
        state.invariants = assertNotNull(
            DefinitionalSweep.infer(problem.factors, problem.numIntVars, parsed.definedVars),
        ).network(problem.numIntVars, problem.numBoolVars)
        state.recompute()
        val element = problem.factors.indexOfFirst { it is Element }

        state.factors[element].proposeRepairMoves(state, element, state.moveSink)
        state.apply(state.moveSink.list.single())

        assertEquals(1L, state.assignment.intValue(day))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `an element repair should move through a materialized affine index`() {
        val parsed = parse(
            """
            <sum><list>add(day,1)</list><condition>(eq,index)</condition></sum>
            <element startIndex="1"><list>0 9</list><index>index</index><value>v</value></element>
            """.trimIndent(),
            "<var id=\"day\">0..1</var><var id=\"v\">9</var><var id=\"index\">1..2</var>",
        )
        val problem = parsed.problem
        val day = parsed.intVarNames.getValue("day")
        val elementId = problem.factors.indexOfFirst { it is Element }
        val element = problem.factors[elementId] as Element
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(5))
        state.assignment.setInt(day, 0)
        state.assignment.setInt(element.idx, 1)
        state.assignment.setInt(element.result, 9)
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, parsed.definedVars))
        state.invariants = sweep.network(problem.numIntVars, problem.numBoolVars)
        sweep.sweep(state.assignment, state.rootDomains, problem.factors)
        state.recompute()
        assertTrue(state.factors[elementId].isViolated(state, elementId))

        state.factors[elementId].proposeRepairMoves(state, elementId, state.moveSink)
        state.apply(state.moveSink.list.single())

        assertEquals(1L, state.assignment.intValue(day))
        assertEquals(0L, state.cost)
    }
}
