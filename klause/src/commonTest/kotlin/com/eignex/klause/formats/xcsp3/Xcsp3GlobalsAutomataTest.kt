package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.SparseRegular
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class Xcsp3GlobalsAutomataTest {

    @Test
    fun `automata should preserve transition symbols beyond the 32-bit range`() {
        val body = "<list>x</list><transitions>(root,4294967297,end)</transitions>"
        for (constraint in listOf(
            "<regular>$body<start>root</start><final>end</final></regular>",
            "<regular><list>x</list><transitions>(root,1,root)(root,4294967297,end)</transitions>" +
                "<start>root</start><final>end</final></regular>",
            "<mdd>$body</mdd>",
        )) {
            val parsed = parse(constraint, """<var id="x">1 4294967297</var>""")

            assertEquals(setOf(listOf(4294967297L)), solutions(parsed, 1), constraint)
        }
    }

    @Test
    fun `an mdd with an internal node named root should choose its root by graph structure`() {
        val diagrams = listOf(
            "(a,0,root)(root,1,t)",
            "(a,0,mid)(mid,1,t)",
            "(a,0,root)(root,1,t)(a,1,t)",
        )
        for (transitions in diagrams) {
            val parsed = parse(
                "<mdd><list>x y</list><transitions>$transitions</transitions></mdd>",
                """<var id="x">0..1</var><var id="y">0..1</var>""",
            )

            assertEquals(setOf(listOf(0L, 1L)), solutions(parsed, 2), transitions)
        }
    }

    @Test
    fun `an mdd without a unique root node should be rejected`() {
        val diagrams = listOf(
            "(a,0,b)(b,1,a)",
            "(root,0,root)",
            "(a,0,t)(b,1,t)",
        )
        for (transitions in diagrams) {
            assertFailsWith<UnsupportedXcsp3Exception>(transitions) {
                parse(
                    "<mdd><list>x y</list><transitions>$transitions</transitions></mdd>",
                    """<var id="x">0..1</var><var id="y">0..1</var>""",
                )
            }
        }
    }

    @Test
    fun `regular should reject nondeterministic transitions regardless of order`() {
        for (transitions in listOf("(a,0,b)(a,0,c)", "(a,0,c)(a,0,b)")) {
            assertFailsWith<UnsupportedXcsp3Exception>(transitions) {
                parse(
                    "<regular><list>x</list><transitions>$transitions</transitions>" +
                        "<start>a</start><final>b</final></regular>",
                    """<var id="x">0..1</var>""",
                )
            }
        }
    }

    @Test
    fun `regular should accept duplicate identical transitions`() {
        val parsed = parse(
            "<regular><list>x</list><transitions>(a,0,b)(a,0,b)</transitions>" +
                "<start>a</start><final>b</final></regular>",
            """<var id="x">0..1</var>""",
        )

        assertEquals(setOf(listOf(0L)), solutions(parsed, 1))
    }

    @Test
    fun `a non-layered mdd fallback should reject nondeterministic transitions`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse(
                "<mdd><list>x y</list><transitions>(a,0,b)(a,0,c)(b,1,t)(c,1,t)(a,1,t)</transitions></mdd>",
                """<var id="x">0..1</var><var id="y">0..1</var>""",
            )
        }
    }

    @Test
    fun `sparse regular with large state by alphabet product should parse compactly and solve`() {
        val count = 1500
        val transitions = buildString {
            for (k in 0 until count) {
                val sym = 1_000_000_000L + k
                append("(q$k,$sym,q${k + 1})")
            }
        }
        val parsed = parse(
            "<regular><list>x y</list><transitions>$transitions</transitions>" +
                "<start>q0</start><final>q2</final></regular>",
            """<var id="x">1000000000..1000000002</var><var id="y">1000000000..1000000002</var>""",
        )
        assertEquals(1, parsed.problem.factors.filterIsInstance<SparseRegular>().size)
        assertEquals(0, parsed.problem.factors.filterIsInstance<Regular>().size)
        assertEquals(2, parsed.problem.numIntVars)

        val x = parsed.intVarNames.getValue("x")
        val y = parsed.intVarNames.getValue("y")
        val baked = parsed.problem.bake()
        val sat = assertIs<SolveResult.Sat>(baked.solve()).assignment
        assertEquals(1_000_000_000L, sat.intValue(x))
        assertEquals(1_000_000_001L, sat.intValue(y))
        assertIs<SolveResult.Unsat>(baked.solve(x to 1_000_000_001L))

        val ls = assertIs<SolveResult.Sat>(
            LocalSearchSolver(baked).solve(
                LocalSearchParams(
                    randomSeed = 0L,
                    maxFlips = 200L,
                    initialAssignment = Sample(
                        bools = BooleanArray(0),
                        ints = longArrayOf(1_000_000_002L, 1_000_000_002L),
                    ),
                ),
            ),
        )
        assertEquals(1_000_000_000L, ls.assignment.intValue(x))
        assertEquals(1_000_000_001L, ls.assignment.intValue(y))
    }

    @Test
    fun `small dense sparse regular should lower to dense regular in budgeted presolve`() {
        val parsed = parse(
            "<regular><list>x y</list><transitions>(a,1,b)(b,2,c)</transitions>" +
                "<start>a</start><final>c</final></regular>",
            """<var id="x">1..2</var><var id="y">1..2</var>""",
        )
        assertEquals(1, parsed.problem.factors.filterIsInstance<SparseRegular>().size)

        val completed = parsed.problem.structurallyPresolved()
        assertEquals(0, completed.factors.filterIsInstance<SparseRegular>().size)
        assertEquals(1, completed.factors.filterIsInstance<Regular>().size)

        val x = parsed.intVarNames.getValue("x")
        val y = parsed.intVarNames.getValue("y")
        val sat = assertIs<SolveResult.Sat>(completed.bake().solve()).assignment
        assertEquals(1L, sat.intValue(x))
        assertEquals(2L, sat.intValue(y))
    }

    @Test
    fun `sparse regular should keep every self loop label on an accepting state`() {
        val parsed = parse(
            "<regular><list>x</list><transitions>(a,-1,a)(a,0,a)</transitions>" +
                "<start>a</start><final>a</final></regular>",
            """<var id="x">-1..0</var>""",
        )
        val x = parsed.intVarNames.getValue("x")
        val baked = parsed.problem.bake()
        assertIs<SolveResult.Sat>(baked.solve(x to -1L))
        assertIs<SolveResult.Sat>(baked.solve(x to 0L))
    }
}
