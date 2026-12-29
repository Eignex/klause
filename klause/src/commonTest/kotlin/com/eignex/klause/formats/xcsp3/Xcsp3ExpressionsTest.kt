package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals

class Xcsp3ExpressionsTest {
    @Test
    fun `asserted iff requires all operands to agree`() {
        val parsed = parse(
            "<intension>iff(x,y,z)</intension>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>""",
        )

        assertEquals(setOf(listOf(0L, 0L, 0L), listOf(1L, 1L, 1L)), solutions(parsed, 3))
    }

    @Test
    fun `negated iff accepts exactly the disagreements`() {
        val parsed = parse(
            "<intension>not(iff(x,y,0))</intension>",
            """<var id="x">0..1</var><var id="y">0..1</var>""",
        )

        assertEquals(setOf(listOf(0L, 1L), listOf(1L, 0L), listOf(1L, 1L)), solutions(parsed, 2))
    }

    @Test
    fun `membership lowering is independent of interval width`() {
        for (constraint in listOf(
            "<intension>in(x,{1..END,2000000})</intension>",
            "<sum><list>x zero</list><condition>(in,{1..END,2000000})</condition></sum>",
        )) {
            val small = parse(constraint.replace("END", "8")).problem
            val large = parse(constraint.replace("END", "80")).problem

            assertEquals(small.factors.size, large.factors.size, constraint)
            assertEquals(small.numBoolVars, large.numBoolVars, constraint)
            assertEquals(3, large.factors.count { it is Linear && it.isEquivalent }, constraint)
        }
    }

    @Test
    fun `intension membership keeps inclusive endpoints and singleton gaps under negation`() {
        for ((expression, members) in listOf(
            "in(add(x,-2147483648),{-2147483645,-2147483648..-2147483647})" to setOf(0L, 1L, 3L),
            "not(in(add(x,2147483644),{2147483646..2147483647,2147483644}))" to setOf(1L, 4L),
            "notin(x,{1,2..3,2})" to setOf(0L, 4L),
            "in(x,set(3,1,2,1))" to setOf(1L, 2L, 3L),
        )) {
            assertMembers("<intension>$expression</intension>", members)
        }
    }

    @Test
    fun `set conditions keep exactly the requested values for both polarities`() {
        for ((condition, members) in listOf(
            "(in,{4,1..2,2})" to setOf(1L, 2L, 4L),
            "(notin,{4,1..2,2})" to setOf(0L, 3L),
            "(notin,1..3)" to setOf(0L, 4L),
        )) {
            assertMembers("<sum><list>x zero</list><condition>$condition</condition></sum>", members)
        }
    }

    @Test
    fun `empty sets reject membership and accept its negation`() {
        val domain = (0L..4L).toSet()
        for ((constraint, members) in listOf(
            "<intension>in(x,{})</intension>" to emptySet(),
            "<intension>notin(x,set())</intension>" to domain,
            "<sum><list>x zero</list><condition>(in,{})</condition></sum>" to emptySet(),
            "<sum><list>x zero</list><condition>(notin,{})</condition></sum>" to domain,
        )) {
            assertMembers(constraint, members)
        }
    }

    @Test
    fun `membership compares wide affine expressions exactly`() {
        val expression = "mul(x,mul(-2147483648,-2147483648,2))"
        assertMembers("<intension>notin($expression,{-1..1,3})</intension>", setOf(1L, 2L, 3L, 4L))
    }

    @Test
    fun `cyclic equalities should not record self referencing defined variables`() {
        val cyclic = listOf(
            "<intension>eq(x,x)</intension>",
            "<intension>eq(x,add(x,y))</intension>",
            "<intension>eq(add(x,y),x)</intension>",
            "<intension>eq(x,abs(x))</intension>",
            "<sum><list>x y</list><condition>(eq,x)</condition></sum>",
            "<sum><list>eq(x,1) y</list><condition>(eq,x)</condition></sum>",
            "<sum><list>x y</list><coeffs>x y</coeffs><condition>(eq,x)</condition></sum>",
        )
        for (constraint in cyclic) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..4</var><var id="y">0..4</var></variables>
                    <constraints>$constraint</constraints></instance>""",
                settings = ProblemSettings(),
            )
            val xId = parsed.intVarNames.getValue("x")

            assertEquals(false, xId in parsed.definedVars, constraint)
        }
        val acyclic = Xcsp3.parse(
            """<instance><variables><var id="x">0..4</var><var id="y">0..4</var><var id="z">0..8</var></variables>
                <constraints><intension>eq(z,add(x,y))</intension></constraints></instance>""",
            settings = ProblemSettings(),
        )
        assertEquals(true, acyclic.intVarNames.getValue("z") in acyclic.definedVars)
    }

    @Test
    fun `disjunction lowering should be independent of operand order for nonlinear terms`() {
        val cases = listOf(
            Triple(
                "or(eq(mul(x,y),z),in(t,{0}))",
                "or(in(t,{0}),eq(mul(x,y),z))",
                listOf(
                    listOf(2L, 1L, 2L, 1L) to true,
                    listOf(2L, 1L, 3L, 0L) to true,
                    listOf(2L, 1L, 3L, 1L) to false,
                ),
            ),
            Triple(
                "or(eq(mul(x,y),z),eq(t,0))",
                "or(in(t,{0}),eq(mul(x,y),z))",
                listOf(
                    listOf(2L, 1L, 2L, 1L) to true,
                    listOf(2L, 1L, 3L, 0L) to true,
                    listOf(2L, 1L, 3L, 1L) to false,
                ),
            ),
            Triple(
                "or(eq(mul(x,y),1),in(t,{0}))",
                "or(in(t,{0}),eq(mul(x,y),1))",
                listOf(
                    listOf(1L, 1L, 2L, 1L) to true,
                    listOf(2L, 1L, 2L, 0L) to true,
                    listOf(2L, 1L, 2L, 1L) to false,
                ),
            ),
        )
        for ((subject, reference, assignments) in cases) {
            val subjectProblem = parseFourVar(subject).problem
            val referenceProblem = parseFourVar(reference).problem

            assertEquals(referenceProblem.numIntVars, subjectProblem.numIntVars, subject)
            assertEquals(referenceProblem.numBoolVars, subjectProblem.numBoolVars, subject)
            assertEquals(referenceProblem.factors.size, subjectProblem.factors.size, subject)
            val baked = subjectProblem.bake()
            for ((values, expectedSat) in assignments) {
                val result = baked.solve(0 to values[0], 1 to values[1], 2 to values[2], 3 to values[3])
                assertEquals(expectedSat, result is SolveResult.Sat, "$subject: $values")
            }
        }
    }

    private fun parseFourVar(expression: String): Xcsp3Problem = Xcsp3.parse(
        """<instance><variables><var id="x">0..3</var><var id="y">0..3</var>
            <var id="z">0..3</var><var id="t">0..3</var></variables>
            <constraints><intension>$expression</intension></constraints></instance>""",
        settings = ProblemSettings(),
    )

    private fun assertMembers(constraint: String, expected: Set<Long>) {
        val problem = parse(constraint).problem

        val actual = (0L..4L).filter { value ->
            problem.propagate(Assumptions(ints = mapOf(0 to value))) is PropagationResult.Implied
        }.toSet()

        assertEquals(expected, actual, constraint)
    }

    private fun parse(constraint: String): Xcsp3Problem = Xcsp3.parse(
        """<instance><variables><var id="x">0..4</var><var id="zero">0</var></variables>
            <constraints>$constraint</constraints></instance>""",
        settings = ProblemSettings(),
    )
}
