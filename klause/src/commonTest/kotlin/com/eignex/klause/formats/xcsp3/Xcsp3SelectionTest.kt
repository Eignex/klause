package com.eignex.klause.formats.xcsp3

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class Xcsp3SelectionTest {
    @Test
    fun `conditional affine operands should preserve wide values and condition polarity`() {
        val parsed = Xcsp3.parse(
            """
            <instance><variables><var id="b">0..1</var><var id="x">3000000000..3000000001</var>
            <var id="r">6000000001</var></variables>
            <constraints><intension>eq(if(not(eq(b,1)),add(x,x,1),sub(x,1)),r)</intension>
            </constraints></instance>
            """.trimIndent(),
        )

        val samples = BacktrackSolver(parsed.problem.bake()).enumerate(BacktrackParams(randomSeed = 0)).toList()

        assertEquals(1, samples.size)
        assertEquals(0L, samples.single().intValue(parsed.intVarNames.getValue("b")))
        assertEquals(3000000000L, samples.single().intValue(parsed.intVarNames.getValue("x")))
    }

    @Test
    fun `nested conditional extrema should retain native definitions`() {
        val parsed = Xcsp3.parse(
            """
            <instance><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
            <constraints><intension>eq(if(gt(x,0),max(y,x),min(y,x)),1)</intension></constraints></instance>
            """.trimIndent(),
        )

        val sample = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake())
                .solve(BacktrackParams(randomSeed = 0)),
        ).assignment

        assertEquals(2, parsed.problem.factors.filterIsInstance<ArrayMinMax>().size)
        assertEquals(1, parsed.problem.factors.filterIsInstance<Element>().size)
        assertEquals(1L, sample.intValue(parsed.intVarNames.getValue("x")))
    }

    @Test
    fun `standard and legacy vector offsets should select the same source entry`() {
        for ((parent, list) in listOf("" to "startIndex=\"-2\"", "startIndex=\"-2\"" to "")) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables><var id="i">-3..0</var><var id="v">9</var></variables><constraints>
                <element $parent><list $list>4 9</list><index>i</index><value>v</value></element>
                </constraints></instance>
                """.trimIndent(),
            )

            val sample = assertIs<SolveResult.Sat>(
                BacktrackSolver(parsed.problem.bake())
                    .solve(BacktrackParams(randomSeed = 0)),
            ).assignment

            assertEquals(-2, parsed.problem.factors.filterIsInstance<Element>().single().indexOffset)
            assertEquals(-1L, sample.intValue(parsed.intVarNames.getValue("i")))
        }
    }

    @Test
    fun `standard and legacy matrix offsets should select the same source entry`() {
        val placements = listOf(
            """<element><matrix startRowIndex="1" startColIndex="1">""",
            """<element startRowIndex="1" startColIndex="1"><matrix>""",
            """<element startRowIndex="1"><matrix startColIndex="1">""",
        )
        val matrices = listOf(
            "" to "(1,2)(3,4)",
            """<var id="a">1</var><var id="b">2</var><var id="c">3</var><var id="d">4</var>""" to "(a,b)(c,d)",
        )
        for (opening in placements) {
            for ((extraVars, matrix) in matrices) {
                val parsed = Xcsp3.parse(
                    """
                    <instance><variables>
                    $extraVars<var id="i">1</var><var id="j">1</var><var id="v">1..4</var>
                    </variables>
                    <constraints>$opening$matrix</matrix>
                    <index>i j</index><value>v</value></element></constraints></instance>
                    """.trimIndent(),
                )

                val sample = assertIs<SolveResult.Sat>(
                    BacktrackSolver(parsed.problem.bake())
                        .solve(BacktrackParams(randomSeed = 0)),
                ).assignment

                assertEquals(1L, sample.intValue(parsed.intVarNames.getValue("v")))
            }
        }
    }

    @Test
    fun `conflicting or invalid matrix offsets should be rejected`() {
        val cases = listOf(
            """<element startRowIndex="1"><matrix startRowIndex="2">""",
            """<element startColIndex="1"><matrix startColIndex="2">""",
            """<element><matrix startRowIndex="bad">""",
            """<element><matrix startColIndex="bad">""",
            """<element><matrix startIndex="1">""",
        )
        for (opening in cases) {
            assertFailsWith<UnsupportedXcsp3Exception> {
                Xcsp3.parse(
                    """
                    <instance><variables><var id="i">1..2</var><var id="j">1..2</var><var id="v">1..4</var></variables>
                    <constraints>$opening(1,2)(3,4)</matrix>
                    <index>i j</index><value>v</value></element></constraints></instance>
                    """.trimIndent(),
                )
            }
        }
    }

    @Test
    fun `constant matrix selection should prevent a column from aliasing another row`() {
        for ((matrix, invalidRow, invalidColumn) in listOf(
            Triple("(4,9)(9,4)", 2L, 5L),
            Triple("(4)(9,4)", 2L, 4L),
        )) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables><var id="i">2..3</var><var id="j">2..5</var><var id="v">9</var></variables>
                <constraints><element startRowIndex="2" startColIndex="3"><matrix>$matrix</matrix>
                <index>i j</index><value>v</value></element></constraints></instance>
                """.trimIndent(),
            )
            val solver = BacktrackSolver(parsed.problem.bake())

            val invalid = solver.solve(
                BacktrackParams(
                    randomSeed = 0L,
                    assumptions = Assumptions(
                        ints = mapOf(
                            parsed.intVarNames.getValue("i") to invalidRow,
                            parsed.intVarNames.getValue("j") to invalidColumn,
                        ),
                    ),
                ),
            )

            assertIs<SolveResult.Unsat>(invalid)
            assertIs<SolveResult.Sat>(solver.solve(BacktrackParams(randomSeed = 0)))
            assertTrue(parsed.problem.factors.none { it is Table })
            assertEquals(3, parsed.problem.factors.filterIsInstance<Element>().size)
        }
    }

    @Test
    fun `indexed extrema should constrain the source index without requiring a condition`() {
        for (operation in listOf("minimum", "maximum")) {
            val parsed = Xcsp3.parse(
                """
                <instance><variables><var id="x">1</var><var id="y">2</var><var id="i">-2..0</var></variables>
                <constraints><$operation><list startIndex="-2">x y x</list><index>i</index></$operation>
                </constraints></instance>
                """.trimIndent(),
            )

            val sample = assertIs<SolveResult.Sat>(
                BacktrackSolver(parsed.problem.bake())
                    .solve(BacktrackParams(randomSeed = 0)),
            ).assignment

            val index = sample.intValue(parsed.intVarNames.getValue("i"))
            assertEquals(if (operation == "maximum") 2L else 1L, listOf(1L, 2L, 1L)[(index + 2).toInt()])
            assertEquals(1, parsed.problem.factors.filterIsInstance<ArrayMinMax>().size)
            assertEquals(-2, parsed.problem.factors.filterIsInstance<Element>().single().indexOffset)
        }
    }

    @Test
    fun `ranked selection should decline rather than ignore the requested occurrence`() {
        for (rank in listOf("first", "last")) {
            assertFailsWith<UnsupportedXcsp3Exception> {
                Xcsp3.parse(
                    """
                    <instance><variables><var id="i">0..1</var><var id="v">4</var></variables>
                    <constraints><element><list>4 4</list><index rank="$rank">i</index><value>v</value></element>
                    </constraints></instance>
                    """.trimIndent(),
                )
            }
        }
    }

    @Test
    fun `empty constant matrix selection should be unsatisfiable`() {
        for (rows in listOf(emptyList(), listOf(intArrayOf(), intArrayOf()))) {
            val builder = Compiler.Builder()
            val row = builder.newAuxVar(0, 1)
            val column = builder.newAuxVar(0, 1)
            val value = builder.newAuxVar(0, 1)
            builder.elementConstantMatrix(rows, row, column, value, rowOffset = 0, columnOffset = 0)

            val result = BacktrackSolver(builder.build().problem.bake()).solve(BacktrackParams(randomSeed = 0))

            assertIs<SolveResult.Unsat>(result)
        }
    }
}
