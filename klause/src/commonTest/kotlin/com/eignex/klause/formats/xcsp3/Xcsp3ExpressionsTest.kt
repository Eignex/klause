package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals

class Xcsp3ExpressionsTest {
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
    fun `rejected comparison clauses should not emit speculative nonlinear factors`() {
        for (expression in listOf("or(eq(mul(x,y),z),eq(t,0))", "or(eq(mul(x,y),1),eq(t,z))")) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">0..2</var><var id="y">0..2</var>
                    <var id="z">0..2</var><var id="t">0..2</var></variables>
                    <constraints><intension>$expression</intension></constraints></instance>""",
                settings = ProblemSettings(),
            )

            assertEquals(1, parsed.problem.factors.count { it is Product }, expression)
            assertEquals(5, parsed.problem.numIntVars, expression)
            val expected = (0L..2L).flatMap { x ->
                (0L..2L).flatMap { y ->
                    (0L..2L).flatMap { z ->
                        (0L..2L).filter { t ->
                            if (expression.endsWith("eq(t,0))")) x * y == z || t == 0L else x * y == 1L || t == z
                        }.map { t -> listOf(x, y, z, t) }
                    }
                }
            }.toSet()
            assertEquals(expected, parsed.problem.solutions(4), expression)
        }
    }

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
