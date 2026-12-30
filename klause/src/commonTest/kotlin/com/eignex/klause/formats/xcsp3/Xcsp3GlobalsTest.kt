package com.eignex.klause.formats.xcsp3

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.bruteforce.BruteForceParams
import com.eignex.klause.bruteforce.BruteForceSolver
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.table.Element
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.maintainedState
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class Xcsp3GlobalsTest {

    private val threeVars = """<var id="x">1..3</var><var id="y">1..3</var><var id="z">1..3</var>"""

    @Test
    fun `shared element lookups inherit only classifications common to every use`() {
        val vars = """<var id="i">0..1</var><var id="x">1..2</var>"""
        val selection = "<list>1 2</list><index>i</index>"
        val value = "$selection<value>x</value>"
        val condition = "$selection<condition>(eq,x)</condition>"
        val classified = """<element class="redundantConstraints">$value</element>"""
        val ordinary = "<element>$value</element>"
        for ((constraints, implied) in listOf(
            "$classified$ordinary" to false,
            "$ordinary$classified" to false,
            "$classified<element>$condition</element>" to false,
            """<element class="symmetryBreaking">$condition</element>$ordinary""" to false,
            "$classified$classified" to true,
        )) {
            val problem = parse(constraints, vars).problem

            val index = problem.factors.indices.single { problem.factors[it] is Element }

            assertEquals(implied, problem.impliedFactorMask?.get(index) == true, constraints)
        }
    }

    @Test
    fun `reusing an element result leaves independent lookups classified`() {
        val vars = """<var id="i">0..1</var><var id="x">1..2</var>"""
        val first = "<list>1 2</list><index>i</index><value>x</value>"
        val second = "<list>2 1</list><index>i</index><value>x</value>"
        val problem = parse(
            """<block class="redundantConstraints"><element>$first</element><element>$second</element></block>""" +
                "<element>$first</element>",
            vars,
        ).problem

        val selections = problem.factors.indices.filter { problem.factors[it] is Element }

        assertEquals(listOf(false, true), selections.map { problem.impliedFactorMask?.get(it) == true })
    }

    @Test
    fun `inverse channels should preserve list index offsets`() {
        for ((lists, vars, expected) in listOf(
            Triple(
                """<list startIndex="3">x y</list>""",
                """<var id="x">4</var><var id="y">3</var>""",
                listOf(4L, 3L),
            ),
            Triple(
                """<list startIndex="3">x y</list><list startIndex="7">u v</list>""",
                """<var id="x">8</var><var id="y">7</var><var id="u">4</var><var id="v">3</var>""",
                listOf(8L, 7L, 4L, 3L),
            ),
        )) {
            val parsed = parse("<channel>$lists</channel>", vars)

            assertEquals(setOf(expected), solutions(parsed, expected.size))
        }
    }

    @Test
    fun `partial channels should reject out of range indices`() {
        val parsed = parse(
            """<channel><list startIndex="3">x</list><list startIndex="7">u v</list></channel>""",
            """<var id="x">6..9</var><var id="u">3..4</var><var id="v">3..4</var>""",
        )

        assertEquals(
            setOf(
                listOf(7L, 3L, 3L),
                listOf(7L, 3L, 4L),
                listOf(8L, 3L, 3L),
                listOf(8L, 4L, 3L),
            ),
            solutions(parsed, 3),
        )
    }

    @Test
    fun `value channels should enforce zero one domains and index range`() {
        val parsed = parse(
            """<channel><list>x y z</list><value>v</value></channel>""",
            """<var id="x">-1..2</var><var id="y">-1..2</var><var id="z">-1..2</var><var id="v">-1..3</var>""",
        )

        assertEquals(
            setOf(
                listOf(1L, 0L, 0L, 0L),
                listOf(0L, 1L, 0L, 1L),
                listOf(0L, 0L, 1L, 2L),
            ),
            solutions(parsed, 4),
        )
    }

    @Test
    fun `value channels should preserve indices beyond the 32-bit range`() {
        val parsed = parse(
            """<channel><list startIndex="2147483647">x y</list><value>v</value></channel>""",
            """<var id="x">0</var><var id="y">1</var><var id="v">2147483648</var>""",
        )

        assertEquals(setOf(listOf(0L, 1L, 2147483648L)), solutions(parsed, 3))
    }

    @Test
    fun `circuit with a supplied size should reject empty and unit cycles`() {
        for (size in listOf("0", "1")) {
            val parsed = parse(
                "<circuit><list>x y</list><size>$size</size></circuit>",
                """<var id="x">0..1</var><var id="y">0..1</var>""",
            )
            assertEquals(emptySet(), solutions(parsed, 2), size)
        }
        val variableSize = parse(
            "<circuit><list>x y</list><size>s</size></circuit>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="s">0..2</var>""",
        )
        assertEquals(setOf(listOf(1L, 0L, 2L)), solutions(variableSize, 3))
    }

    @Test
    fun `circuit should honor startIndex on list or circuit element`() {
        val twoNode = listOf(
            """<circuit><list startIndex="1">x y</list></circuit>""",
            """<circuit startIndex="1">x y</circuit>""",
        )
        for (constraint in twoNode) {
            val parsed = parse(constraint, """<var id="x">1..2</var><var id="y">1..2</var>""")
            assertEquals(setOf(listOf(2L, 1L)), solutions(parsed, 2), constraint)
        }
        val sized = parse(
            """<circuit><list startIndex="1">x y z</list><size>2</size></circuit>""",
            """<var id="x">1..3</var><var id="y">1..3</var><var id="z">1..3</var>""",
        )
        assertEquals(
            setOf(listOf(2L, 1L, 3L), listOf(3L, 2L, 1L), listOf(1L, 3L, 2L)),
            solutions(sized, 3),
        )
    }

    @Test
    fun `circuit with conflicting startIndex attributes should be rejected`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse(
                """<circuit startIndex="1"><list startIndex="2">x y</list></circuit>""",
                """<var id="x">1..2</var><var id="y">1..2</var>""",
            )
        }
    }

    @Test
    fun `precedence with covered attribute should require every listed value to appear`() {
        val coveredForms = listOf(
            """<precedence><list>x y</list><values covered="true">0 1</values></precedence>""",
            """<precedence covered="true"><list>x y</list><values>0 1</values></precedence>""",
        )
        for (constraint in coveredForms) {
            val parsed = parse(constraint, """<var id="x">0..1</var><var id="y">0..1</var>""")
            assertEquals(setOf(listOf(0L, 1L)), solutions(parsed, 2), constraint)
        }
        val uncovered = parse(
            """<precedence><list>x y</list><values covered="false">0 1</values></precedence>""",
            """<var id="x">0..1</var><var id="y">0..1</var>""",
        )
        assertEquals(setOf(listOf(0L, 0L), listOf(0L, 1L)), solutions(uncovered, 2))
        val tooManyValues = parse(
            """<precedence><list>x y</list><values covered="true">0 1 2</values></precedence>""",
            """<var id="x">0..2</var><var id="y">0..2</var>""",
        )
        assertEquals(emptySet(), solutions(tooManyValues, 2))
    }

    @Test
    fun `precedence with invalid or conflicting covered attributes should be rejected`() {
        val malformed = listOf(
            """<precedence covered="true"><list>x y</list><values covered="false">0 1</values></precedence>""",
            """<precedence><list>x y</list><values covered="maybe">0 1</values></precedence>""",
            """<precedence covered="true">x y</precedence>""",
        )
        for (constraint in malformed) {
            assertFailsWith<UnsupportedXcsp3Exception>(constraint) {
                parse(constraint, """<var id="x">0..1</var><var id="y">0..1</var>""")
            }
        }
    }

    @Test
    fun `strict sum conditions should retain thresholds beyond 32-bit limits`() {
        for (condition in listOf("(lt,-2147483648)", "(gt,2147483647)")) {
            val parsed = parse(
                "<sum><list>x</list><condition>$condition</condition></sum>",
                """<var id="x">0</var>""",
            )

            assertEquals(emptySet(), solutions(parsed, 1), condition)
        }
    }

    @Test
    fun `precedence should retain declared values beyond the 32-bit range`() {
        val parsed = parse(
            "<precedence>x y</precedence>",
            """<var id="x">4294967296..4294967297</var><var id="y">4294967296..4294967297</var>""",
        )

        assertEquals(setOf(listOf(4294967296L, 4294967296L), listOf(4294967296L, 4294967297L)), solutions(parsed, 2))
    }

    @Test
    fun `implicit precedence should exclude the unreachable suffix of a wide sparse union`() {
        val parsed = parse(
            "<precedence>x y</precedence>",
            """<var id="x">-5 3..1000000000000</var><var id="y">0..1000000000000</var>""",
        )

        val session = PropagationSession(parsed.problem)

        assertEquals(-5L, session.intDomain(0).max)
        assertEquals(0L, session.intDomain(1).max)
    }

    @Test
    fun `binary one counts should preserve source multiplicities without equality channels`() {
        val parsed = parse(
            "<count><list>x x y</list><values>1</values><condition>(eq,n)</condition></count>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="n">0..3</var>""",
        )

        assertEquals(3, parsed.problem.numIntVars)
        assertEquals(0, parsed.problem.numBoolVars)
        assertEquals(setOf(listOf(0L, 0L, 0L), listOf(0L, 1L, 1L),
            listOf(1L, 0L, 2L), listOf(1L, 1L, 3L)), solutions(parsed, 3))
    }

    @Test
    fun `counts and equality terms should share one indicator per variable value`() {
        val parsed = parse(
            """
            <count><list>x x y</list><values>2</values><condition>(eq,a)</condition></count>
            <count><list>x y</list><values>2</values><condition>(eq,b)</condition></count>
            <sum><list>eq(x,2) eq(y,2)</list><condition>(eq,b)</condition></sum>
            """.trimIndent(),
            """<var id="x">0..2</var><var id="y">0..2</var><var id="a">0..3</var><var id="b">0..2</var>""",
        )

        assertEquals(6, parsed.problem.numIntVars)
        assertEquals(2, parsed.problem.numBoolVars)
        val expected = (0L..2L).flatMap { x ->
            (0L..2L).map { y ->
                val cx = if (x == 2L) 1L else 0L
                val cy = if (y == 2L) 1L else 0L
                listOf(x, y, 2 * cx + cy, cx + cy)
            }
        }.toSet()
        assertEquals(expected, solutions(parsed, 4))
    }

    @Test
    fun `self referential and clipped count outputs should preserve source solutions`() {
        for ((condition, expected) in listOf(
            "x" to setOf(listOf(0L, 0L, 0L), listOf(0L, 0L, 1L), listOf(1L, 0L, 0L), listOf(1L, 0L, 1L)),
            "n" to setOf(listOf(0L, 0L, 0L), listOf(0L, 1L, 1L), listOf(1L, 0L, 1L)),
        )) {
            val parsed = parse(
                "<count><list>x y</list><values>1</values><condition>(eq,$condition)</condition></count>",
                """<var id="x">0..1</var><var id="y">0..1</var><var id="n">0..1</var>""",
            )

            assertEquals(expected, solutions(parsed, 3))
        }
    }

    @Test
    fun `count outputs and shared indicators should follow source moves through typed definitions`() {
        for (value in listOf(1, 2)) {
            val parsed = parse(
                "<count><list>x x y</list><values>$value</values><condition>(eq,n)</condition></count>",
                """<var id="x">0..$value</var><var id="y">0..$value</var><var id="n">0..3</var>""",
            )
            val problem = parsed.problem
            val sweep = assertNotNull(DefinitionalSweep.fromSource(problem, parsed.definitionHints))
            val state = sweep.maintainedState(problem, 0L, 0L, factors = problem.factors)

            for ((variable, choice, expected) in listOf(
                Triple(0, value.toLong(), 2L), Triple(1, value.toLong(), 3L), Triple(0, 0L, 1L),
            )) {
                val move = Move.IntSet(variable, choice)
                val predicted = state.netDelta(move)

                state.apply(move)

                assertEquals(expected, state.assignment.intValue(2))
                assertEquals(0L, predicted)
                assertEquals(0L, state.cost)
            }
        }
    }

    @Test
    fun `distinctness should retain one native relation across wide domains`() {
        for (except in listOf("", "<except>0 2</except>")) {
            val parsed = parse(
                "<allDifferent><list>x[]</list>$except</allDifferent>",
                """<array id="x" size="[4]">0..2147483648</array>""",
            )
            val relation = factorsOf(parsed).single() as AllDifferent

            assertContentEquals(intArrayOf(0, 1, 2, 3), relation.vars)
            assertContentEquals(if (except.isEmpty()) longArrayOf() else longArrayOf(0, 2), relation.exceptSet)
            assertEquals(4, parsed.problem.numIntVars)
            assertEquals(0, parsed.problem.numBoolVars)
        }
    }

    @Test
    fun `excepted distinctness should permit only exempt repetitions through reconstruction`() {
        val parsed = parse(
            "<allDifferent><list>x y</list><except>0 2 2</except></allDifferent>",
            """<var id="x">0..2</var><var id="y">0..2</var>""",
        )

        assertEquals((0L..2L).flatMap { x -> (0L..2L).map { y -> listOf(x, y) } }
            .filter { it != listOf(1L, 1L) }.toSet(), solutions(parsed, 2))
    }

    @Test
    fun `repeated distinctness positions should require an excepted value`() {
        val parsed = parse(
            "<allDifferent><list>x x</list><except>0</except></allDifferent>",
            """<var id="x">0..1</var>""",
        )

        assertEquals(setOf(listOf(0L)), solutions(parsed, 1))
    }

    @Test
    fun `singleton distinctness should impose no constraint`() {
        for (except in listOf("", "<except>0</except>")) {
            val parsed = parse("<allDifferent><list>x</list>$except</allDifferent>", """<var id="x">0..1</var>""")

            assertTrue(factorsOf(parsed).isEmpty())
        }
    }

    @Test
    fun `tuple distinctness should preserve repeated coordinates through source reconstruction`() {
        val parsed = parse(
            "<allDifferent><list>x x</list><list>y z</list><list>z x</list></allDifferent>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>""",
        )

        assertEquals(setOf(listOf(0L, 0L, 1L), listOf(0L, 1L, 1L),
            listOf(1L, 0L, 0L), listOf(1L, 1L, 0L)), solutions(parsed, 3))
    }

    @Test
    fun `tuple reification attributes should decline unsupported source semantics`() {
        for (attribute in listOf("reifiedBy", "hreifiedFrom", "hreifiedTo")) {
            assertFailsWith<UnsupportedXcsp3Exception> {
                parse("<allDifferent $attribute=\"b\"><list>x x</list><list>y y</list></allDifferent>",
                    """<var id="x">0..1</var><var id="y">0..1</var><var id="b">0..1</var>""")
            }
        }
    }

    @Test
    fun `nValues except should retain one relation across wide source domains`() {
        val parsed = parse(
            "<nValues><list>x y</list><except>0 2</except><condition>(eq,k)</condition></nValues>",
            """<var id="x">-2147483648..2147483647</var><var id="y">0..2</var><var id="k">0..2</var>""",
        )
        val relation = factorsOf(parsed).filterIsInstance<NValue>().single()

        assertContentEquals(longArrayOf(0, 2), relation.exceptSet)
        assertContentEquals(intArrayOf(parsed.intVarNames.getValue("x"), parsed.intVarNames.getValue("y")), relation.xs)
        assertEquals(0, parsed.problem.numBoolVars)
    }

    @Test
    fun `nValues should decline an unrepresentable except list`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse(
                "<nValues><list>x</list><except>x</except><condition>(eq,0)</condition></nValues>",
                """<var id="x">0..1</var>""",
            )
        }
    }

    @Test
    fun `nValues except should count each remaining source value once`() {
        val parsed = parse(
            "<nValues><list>x y</list><except>0</except><condition>(eq,1)</condition></nValues>",
            """<var id="x">0..2</var><var id="y">0..2</var>""",
        )

        assertEquals(setOf(listOf(0L, 1L), listOf(1L, 0L), listOf(1L, 1L),
            listOf(0L, 2L), listOf(2L, 0L), listOf(2L, 2L)), solutions(parsed, 2))
    }

    @Test
    fun `an ascending ordered chain should post one Increasing over the sequence`() {
        val parsed = parse("<ordered><list>x y z</list><operator>le</operator></ordered>", threeVars)

        val chain = factorsOf(parsed).single() as Increasing
        assertContentEquals(intArrayOf(0, 1, 2), chain.xs)
        assertEquals(false, chain.strict)
        assertTrue(solutions(parsed, 3).all { it[0] <= it[1] && it[1] <= it[2] })
        assertEquals(10, solutions(parsed, 3).size)
    }

    @Test
    fun `ordered should subtract the minimum integer length without wrapping`() {
        val parsed = parse(
            "<ordered><list>x y z</list><lengths>-2147483648 1</lengths><operator>le</operator></ordered>",
            """<var id="x">0</var><var id="y">0</var><var id="z">1</var>""",
        )

        assertEquals(setOf(listOf(0L, 0L, 1L)), solutions(parsed, 3))
    }

    @Test
    fun `an ordered chain with lengths should keep its rows`() {
        val parsed = parse(
            "<ordered><list>x y z</list><lengths>1 1</lengths><operator>le</operator></ordered>",
            threeVars,
        )

        assertTrue(factorsOf(parsed).none { it is Increasing })
        assertEquals(setOf(listOf(1L, 2L, 3L)), solutions(parsed, 3))
    }

    @Test
    fun `cardinality should default to open and honor explicit closed attributes`() {
        val uncoveredVars = """<var id="x">0</var><var id="y">1</var>"""
        val cases = listOf(
            Triple("<cardinality><list>x y</list><values>1</values><occurs>1</occurs></cardinality>",
                uncoveredVars, setOf(listOf(0L, 1L))),
            Triple("""<cardinality><list>x y</list><values closed="true">1</values><occurs>1</occurs></cardinality>""",
                uncoveredVars, emptySet()),
            Triple("""<cardinality closed="true"><list>x y</list><values>1</values><occurs>1</occurs></cardinality>""",
                uncoveredVars, emptySet()),
            Triple("""<cardinality><list>x y</list><values closed="false">1</values><occurs>1</occurs></cardinality>""",
                uncoveredVars, setOf(listOf(0L, 1L))),
            Triple("""<cardinality closed="false"><list>x y</list><values>1</values><occurs>1</occurs></cardinality>""",
                uncoveredVars, setOf(listOf(0L, 1L))),
            Triple("<cardinality><list>x y</list><values>1</values><occurs>2</occurs></cardinality>",
                """<var id="x">1</var><var id="y">1</var>""", setOf(listOf(1L, 1L))),
        )
        for ((constraint, vars, expected) in cases) {
            val parsed = parse(constraint, vars)

            assertEquals(expected, solutions(parsed, 2), constraint)
        }
    }

    @Test
    fun `cardinality with ranged occurs should leave uncovered values open by default`() {
        val vars = """<var id="x">0</var><var id="y">1..2</var>"""
        val open = parse("<cardinality><list>x y</list><values>1</values><occurs>0..1</occurs></cardinality>", vars)
        val closed = parse(
            """<cardinality closed="true"><list>x y</list><values>1</values><occurs>0..1</occurs></cardinality>""",
            vars,
        )

        assertEquals(setOf(listOf(0L, 1L), listOf(0L, 2L)), solutions(open, 2))
        assertEquals(emptySet(), solutions(closed, 2))
    }

    @Test
    fun `cardinality with invalid or conflicting closed attributes should be rejected`() {
        val malformed = listOf(
            """<cardinality><list>x y</list><values closed="maybe">1</values><occurs>1</occurs></cardinality>""",
            """<cardinality closed="true"><list>x y</list>""" +
                """<values closed="false">1</values><occurs>1</occurs></cardinality>""",
        )
        for (constraint in malformed) {
            assertFailsWith<UnsupportedXcsp3Exception>(constraint) {
                parse(constraint, """<var id="x">0..1</var><var id="y">0..1</var>""")
            }
        }
    }

    @Test
    fun `single list channel shorthand should match the explicit list form`() {
        val cases = listOf(
            Triple("<channel>x y</channel>", """<var id="x">0</var><var id="y">1</var>""",
                setOf(listOf(0L, 1L))),
            Triple("<channel>x y</channel>", """<var id="x">0..1</var><var id="y">0..1</var>""",
                setOf(listOf(0L, 1L), listOf(1L, 0L))),
            Triple("""<channel startIndex="1">x y</channel>""", """<var id="x">1..2</var><var id="y">1..2</var>""",
                setOf(listOf(1L, 2L), listOf(2L, 1L))),
        )
        for ((constraint, vars, expected) in cases) {
            val parsed = parse(constraint, vars)

            assertEquals(expected, solutions(parsed, 2), constraint)
        }
        assertFailsWith<UnsupportedXcsp3Exception> {
            parse("<channel></channel>", """<var id="x">0..1</var>""")
        }
    }

    @Test
    fun `lifted set and multiset forms of allDifferent allEqual and nValues should be rejected`() {
        val rejected = listOf(
            "<allDifferent><set>x y</set><set>y z</set></allDifferent>",
            "<allDifferent><mset>x y</mset><mset>y z</mset></allDifferent>",
            "<allDifferent>x y<except>1</except></allDifferent>",
            "<allEqual><set>x y</set><set>y z</set></allEqual>",
            "<allEqual><mset>x y</mset><mset>y z</mset></allEqual>",
            "<nValues><list>x y</list><list>y z</list><condition>(eq,1)</condition></nValues>",
            "<nValues><set>x y</set><set>y z</set><condition>(eq,1)</condition></nValues>",
            "<nValues><mset>x y</mset><mset>y z</mset><condition>(eq,1)</condition></nValues>",
        )
        for (constraint in rejected) {
            assertFailsWith<UnsupportedXcsp3Exception>(constraint) {
                parse(constraint, threeVars)
            }
        }
    }

    @Test
    fun `allEqual over several lists should enforce coordinatewise tuple equality`() {
        val parsed = parse(
            "<allEqual><list>x y</list><list>z w</list></allEqual>",
            """<var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var><var id="w">0..1</var>""",
        )

        assertEquals(
            setOf(
                listOf(0L, 0L, 0L, 0L),
                listOf(0L, 1L, 0L, 1L),
                listOf(1L, 0L, 1L, 0L),
                listOf(1L, 1L, 1L, 1L),
            ),
            solutions(parsed, 4),
        )
    }

    @Test
    fun `element without index should enumerate each distinct solution once`() {
        val cases = listOf(
            Triple(
                "<element><list>x y</list><value>1</value></element>",
                """<var id="x">0..1</var><var id="y">0..1</var>""",
                setOf(listOf(0L, 1L), listOf(1L, 0L), listOf(1L, 1L)),
            ),
            Triple(
                "<element><list>x y</list><condition>(ge,2)</condition></element>",
                """<var id="x">0..2</var><var id="y">0..2</var>""",
                setOf(
                    listOf(0L, 2L),
                    listOf(1L, 2L),
                    listOf(2L, 0L),
                    listOf(2L, 1L),
                    listOf(2L, 2L),
                ),
            ),
            Triple(
                "<element><list>x y</list><condition>(in,{1,2})</condition></element>",
                """<var id="x">0..2</var><var id="y">0..2</var>""",
                (0L..2L).flatMap { x -> (0L..2L).map { y -> listOf(x, y) } }
                    .filter { it[0] in 1L..2L || it[1] in 1L..2L }.toSet(),
            ),
            Triple(
                "<element><list>1 3 3</list><value>v</value></element>",
                """<var id="v">0..3</var>""",
                setOf(listOf(1L), listOf(3L)),
            ),
            Triple(
                "<element><matrix>(x,z)(z,y)</matrix><value>1</value></element>",
                """<var id="x">0..1</var><var id="y">0..1</var><var id="z">0</var>""",
                setOf(listOf(0L, 1L, 0L), listOf(1L, 0L, 0L), listOf(1L, 1L, 0L)),
            ),
            Triple(
                "<element><matrix>(1,3)(3,4)</matrix><value>v</value></element>",
                """<var id="v">0..4</var>""",
                setOf(listOf(1L), listOf(3L), listOf(4L)),
            ),
        )
        for ((constraint, vars, expected) in cases) {
            val parsed = parse(constraint, vars)
            val width = expected.first().size
            val baked = parsed.problem.bake()
            val brute = BruteForceSolver(baked).enumerate(BruteForceParams()).map { it.ints.take(width) }.toList()
            val backtrack = BacktrackSolver(baked).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.ints.take(width) }.toList()

            assertEquals(expected.size, brute.size, "brute duplicate in $constraint")
            assertEquals(expected, brute.toSet(), constraint)
            assertEquals(expected.size, backtrack.size, "backtrack duplicate in $constraint")
            assertEquals(expected, backtrack.toSet(), constraint)
        }
    }
}
