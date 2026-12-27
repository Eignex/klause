package com.eignex.klause.formats.xcsp3

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.table.Element
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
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

        val sample = assertIs<SolveResult.Sat>(parsed.problem.bake().solve()).assignment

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

            val sample = assertIs<SolveResult.Sat>(parsed.problem.bake().solve()).assignment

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

                val sample = assertIs<SolveResult.Sat>(parsed.problem.bake().solve()).assignment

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
            val baked = parsed.problem.bake()

            val invalid = baked.solve(
                parsed.intVarNames.getValue("i") to invalidRow,
                parsed.intVarNames.getValue("j") to invalidColumn,
            )

            assertIs<SolveResult.Unsat>(invalid)
            val sat = assertIs<SolveResult.Sat>(baked.solve()).assignment
            assertEquals(9L, sat.intValue(parsed.intVarNames.getValue("v")))
        }
    }

    @Test
    fun `repeated variable-array element conditions should enforce all bounds on the selected cell`() {
        val parsed = Xcsp3.parse(
            """
            <instance><variables>
                <array id="a" size="[3]">0..20</array>
                <var id="idx">0..2</var>
            </variables>
            <constraints>
                <element><list>a[]</list><index>idx</index><condition>(ge, 5)</condition></element>
                <element><list>a[]</list><index>idx</index><condition>(le, 7)</condition></element>
            </constraints></instance>
            """.trimIndent(),
        )
        val baked = parsed.problem.bake()
        val idxVar = parsed.intVarNames.getValue("idx")
        val cell1 = parsed.intVarNames.getValue("a[1]")
        val sat = assertIs<SolveResult.Sat>(baked.solve()).assignment
        val idxVal = sat.intValue(idxVar).toInt()
        assertTrue(sat.intValue(parsed.intVarNames.getValue("a[$idxVal]")) in 5L..7L)
        assertIs<SolveResult.Unsat>(baked.solve(idxVar to 1L, cell1 to 4L))
        assertIs<SolveResult.Unsat>(baked.solve(idxVar to 1L, cell1 to 8L))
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

            val sample = assertIs<SolveResult.Sat>(parsed.problem.bake().solve()).assignment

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

            val result = builder.build().problem.bake().solve()

            assertIs<SolveResult.Unsat>(result)
        }
    }

    @Test
    fun `element without index should enforce existential list and matrix membership`() {
        val satPair = Xcsp3.parse(
            """<instance><variables><var id="x">0</var><var id="y">1</var></variables>
                <constraints><element><list>x y</list><value>1</value></element></constraints></instance>""",
        )
        assertEquals(setOf(listOf(0L, 1L)), satPair.problem.solutions(2))

        val unsatPair = Xcsp3.parse(
            """<instance><variables><var id="x">0</var><var id="y">0</var></variables>
                <constraints><element><list>x y</list><value>1</value></element></constraints></instance>""",
        )
        assertEquals(emptySet(), unsatPair.problem.solutions(2))

        val freePair = Xcsp3.parse(
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                <constraints><element><list>x y</list><value>1</value></element></constraints></instance>""",
        )
        assertEquals(setOf(listOf(0L, 1L), listOf(1L, 0L), listOf(1L, 1L)), freePair.problem.solutions(2))

        val constList = Xcsp3.parse(
            """<instance><variables><var id="v">0..3</var></variables>
                <constraints><element><list>1 3</list><value>v</value></element></constraints></instance>""",
        )
        assertEquals(setOf(listOf(1L), listOf(3L)), constList.problem.solutions(1))

        val condition = Xcsp3.parse(
            """<instance><variables><var id="x">0..2</var><var id="y">0..2</var></variables><constraints>
                <element><list>x y</list><condition>(ge,2)</condition></element></constraints></instance>""",
        ).problem.bake()
        assertIs<SolveResult.Sat>(condition.solve(0 to 0L, 1 to 2L))
        assertIs<SolveResult.Sat>(condition.solve(0 to 2L, 1 to 0L))
        assertIs<SolveResult.Unsat>(condition.solve(0 to 1L, 1 to 1L))

        val matrix = Xcsp3.parse(
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var><var id="z">0</var></variables>
                <constraints><element><matrix>(x,z)(z,y)</matrix><value>1</value></element></constraints></instance>""",
        )
        assertEquals(setOf(listOf(0L, 1L, 0L), listOf(1L, 0L, 0L), listOf(1L, 1L, 0L)), matrix.problem.solutions(3))

        val constMatrix = Xcsp3.parse(
            """<instance><variables><var id="v">0..4</var></variables>
                <constraints><element><matrix>(1,3)(3,4)</matrix><value>v</value></element></constraints></instance>""",
        )
        assertEquals(setOf(listOf(1L), listOf(3L), listOf(4L)), constMatrix.problem.solutions(1))
    }
}
