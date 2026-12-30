package com.eignex.klause.formats.xcsp3

import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

private const val SIGNED_MIN = "mul(-2147483648,-2147483648,-2)"
private const val SIGNED_MAX = "sub(neg($SIGNED_MIN),1)"
private const val NE = "<intension>ne(%0,%1)</intension>"

class Xcsp3CompilerTest {
    @Test
    fun `negated endpoint comparisons should preserve the other disjunct`() {
        for (comparison in listOf("not(ge(x,$SIGNED_MIN))", "not(le(x,$SIGNED_MAX))",
            "lt(x,$SIGNED_MIN)", "gt(x,$SIGNED_MAX)")) {
            val parsed = endpointDisjunction(comparison)

            val witnesses = parsed.problem.solutions(2)

            assertEquals(setOf(listOf(0L, 1L), listOf(1L, 1L)), witnesses, comparison)
        }
    }

    @Test
    fun `sign flipped comparisons should preserve out of range bounds`() {
        for ((comparison, alwaysTrue) in listOf(
            "ne(neg(x),$SIGNED_MIN)" to true,
            "eq(neg(x),$SIGNED_MIN)" to false,
            "ge(neg(x),$SIGNED_MIN)" to true,
            "le(neg(x),$SIGNED_MIN)" to false,
            "not(ge(neg(x),$SIGNED_MIN))" to false,
        )) {
            val parsed = endpointDisjunction(comparison)

            val witnesses = parsed.problem.solutions(2)

            val expected = (0L..1L).flatMap { x ->
                (0L..1L).filter { y -> alwaysTrue || y == 1L }.map { y -> listOf(x, y) }
            }.toSet()
            assertEquals(expected, witnesses, comparison)
        }
    }

    @Test
    fun `wide bounds should retain a signed endpoint after sign reversal`() {
        val comparison = "ge(neg(x),neg($SIGNED_MIN))"
        val parsed = endpointDisjunction(comparison, "${Long.MIN_VALUE}..${Long.MIN_VALUE + 1}")

        val witnesses = parsed.problem.solutions(2)

        assertEquals(setOf(listOf(Long.MIN_VALUE, 0L), listOf(Long.MIN_VALUE, 1L),
            listOf(Long.MIN_VALUE + 1, 1L)), witnesses)
    }

    private fun endpointDisjunction(comparison: String, domain: String = "0..1"): Xcsp3Problem = Xcsp3.parse(
        """<instance><variables><var id="x">$domain</var><var id="y">0..1</var></variables>
            <constraints><intension>or($comparison,eq(y,1))</intension></constraints></instance>""",
    )

    @Test
    fun `constant distance disequalities should preserve every source pair`() {
        for (constant in listOf(-1, 0, 1, 2)) {
            for (expression in listOf("ne(dist(x,y),$constant)", "ne($constant,dist(y,x))")) {
                val parsed = Xcsp3.parse(
                    """<instance><variables><var id="x">-1..1</var><var id="y">-1..1</var>
                        </variables><constraints><intension>$expression</intension></constraints></instance>""",
                )

                val actual = parsed.problem.solutions()
                val expected = (-1L..1L).flatMap { x ->
                    (-1L..1L).filter { y -> kotlin.math.abs(x - y) != constant.toLong() }.map { y -> listOf(x, y) }
                }.toSet()

                assertEquals(expected, actual, expression)
            }
        }
    }

    @Test
    fun `negative distance disequalities should still validate arithmetic operands`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """<instance><variables><var id="x">0..1</var><var id="y">0..1</var>
                    </variables><constraints><intension>ne(dist(div(x,0),y),-1)</intension>
                    </constraints></instance>""",
            )
        }
    }

    @Test
    fun `distance disequalities should preserve exact signed word boundary comparisons`() {
        for ((input, expectedCount) in listOf(
            Triple(Long.MIN_VALUE, Long.MAX_VALUE, 1L) to 1,
            Triple(Long.MIN_VALUE, Long.MIN_VALUE + 1, 1L) to 0,
            Triple(Long.MAX_VALUE, Long.MAX_VALUE, 0L) to 0,
            Triple(Long.MAX_VALUE, Long.MIN_VALUE, Int.MAX_VALUE.toLong()) to 1,
        )) {
            val (x, y, constant) = input
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">$x</var><var id="y">$y</var>
                    </variables><constraints><intension>ne(dist(x,y),$constant)</intension>
                    </constraints></instance>""",
            )

            val actual = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams()).toList()

            assertEquals(expectedCount, actual.size)
        }
    }

    @Test
    fun `n-ary equality implications should preserve every source truth value`() {
        for ((constraint, roles) in listOf(
            "<intension>imp(eq(x[0],x[1],x[2]),ne(x[0],x[3]))</intension>" to listOf(0, 1, 2, 3),
            """<group><intension>imp(eq(%0,%1,%2),ne(%0,%3))</intension>
                <args>x[0..3]</args></group>""" to listOf(0, 1, 2, 3),
            """<group><intension>imp(eq(%0,%1,%2),ne(%0,%3))</intension>
                <args>x[3] x[0..2]</args></group>""" to listOf(3, 0, 1, 2),
        )) {
            val baked = Xcsp3.parse(
                """<instance><variables><array id="x" size="[4]">0..3</array></variables>
                    <constraints>$constraint</constraints></instance>""",
            ).problem.bake()

            for (nonzero in listOf(1L, 3L)) {
                for (mask in 0 until 16) {
                    val values = List(4) { if (mask and (1 shl it) == 0) 0L else nonzero }
                    val antecedent = roles.take(3).map { values[it] }.distinct().size == 1
                    val consequent = values[roles[0]] != values[roles[3]]

                    val result = baked.propagate(Assumptions(ints = values.indices.associateWith { values[it] }))

                    assertEquals(!antecedent || consequent, result is PropagationResult.Implied, "$constraint: $values")
                }
            }
        }
    }

    @Test
    fun `zero one variables should act as their own truth values under logical operators`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var>
                </variables><constraints><intension>or(not(x),y)</intension>
                </constraints></instance>""",
        )

        val actual = parsed.problem.solutions(2)

        assertEquals(setOf(listOf(0L, 0L), listOf(0L, 1L), listOf(1L, 1L)), actual)
    }

    @Test
    fun `logical operands outside zero and one should be rejected`() {
        for (constraint in listOf("or(x,b)", "not(x)", "imp(b,x)", "and(b,2)", "eq(if(x,1,0),b)")) {
            assertFailsWith<UnsupportedXcsp3Exception>(constraint) {
                Xcsp3.parse(
                    """<instance><variables><var id="x">-1..2</var><var id="b">0..1</var>
                        </variables><constraints><intension>$constraint</intension>
                        </constraints></instance>""",
                )
            }
        }
    }

    @Test
    fun `a sum condition should construct its declared variables and normalized row`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">1..3</var><var id="y">2..4</var></variables>
                <constraints><sum><list>x y</list><coeffs>2 -1</coeffs><condition>(eq, 1)</condition></sum></constraints>
                </instance>""",
        )

        assertEquals(mapOf("x" to 0, "y" to 1), parsed.intVarNames)
        assertEquals(1L, parsed.problem.intDomainOrNull(0)!!.min)
        assertEquals(4L, parsed.problem.intDomainOrNull(1)!!.max)
        val row = parsed.problem.factors.single() as Linear
        assertContentEquals(intArrayOf(0, 1), row.vars)
        assertContentEquals(longArrayOf(2, -1), row.integerConstants!!.coeffs)
        assertEquals(LinearOp.EQ, row.op)
        assertEquals(1L, row.integerConstants!!.bound)
    }

    @Test
    fun `a malformed streamed closing tag should report an XCSP3 error`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse("<instance><variables></constraints></instance>")
        }
        Xcsp3.parse("<instance><variables></variables></instance>")
    }

    @Test
    fun `a processing instruction between streamed children should be ignored`() {
        val parsed = Xcsp3.parse(
            "<instance><variables><?tool ignore?><var id=\"x\">0..1</var></variables></instance>",
        )

        assertEquals(mapOf("x" to 0), parsed.intVarNames)
    }

    @Test
    fun `each domain child of a mixed array should type only the cells it lists`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[2][2]">
                <domain for="x[0][] x[1][1]"> 0 1 </domain><domain for="x[1][0..0]"> 5..9 </domain>
                </array></variables></instance>""",
        )

        val bounds = parsed.intVarNames.mapValues { (_, v) ->
            parsed.problem.intDomainOrNull(v)!!.let { it.min to it.max }
        }

        assertEquals(
            mapOf(
                "x[0][0]" to (0L to 1L),
                "x[0][1]" to (0L to 1L),
                "x[1][0]" to (5L to 9L),
                "x[1][1]" to (0L to 1L),
            ),
            bounds,
        )
    }

    @Test
    fun `others should type every mixed array cell no other domain child lists`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">
                <domain for="others"> 4 </domain><domain for="x[1]"> 0..2 </domain>
                </array></variables></instance>""",
        )

        val bounds = parsed.intVarNames.mapValues { (_, v) ->
            parsed.problem.intDomainOrNull(v)!!.let { it.min to it.max }
        }

        assertEquals(mapOf("x[0]" to (4L to 4L), "x[1]" to (0L to 2L), "x[2]" to (4L to 4L)), bounds)
    }

    @Test
    fun `a mixed array cell no domain child lists should not be declared`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]"><domain for="x[0] x[2]"> 0..1 </domain></array>
                </variables><constraints><sum><list>x[]</list><condition>(ge, 2)</condition></sum></constraints>
                </instance>""",
        )

        assertEquals(setOf("x[0]", "x[2]"), parsed.intVarNames.keys)
        assertContentEquals(intArrayOf(0, 1), (parsed.problem.factors.single() as Linear).vars)
    }

    @Test
    fun `a sparse array wildcard sums only defined cells beyond the flat index range`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[50000][50000]">
                <domain for="x[49999][49999] x[0][0]">0..1</domain></array></variables>
                <constraints><sum><list>x[][]</list><condition>(eq,1)</condition></sum></constraints></instance>""",
        )

        assertEquals(setOf(listOf(0L, 1L), listOf(1L, 0L)), parsed.problem.solutions())
    }

    @Test
    fun `sparse slices follow numeric row order and skip undefined shifted cells`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><array id="x" size="[50000][50000]" startIndex="-2">
                <domain for="x[10][2] x[2][1..2]">1..3</domain><domain for="x[-2][0]">4</domain>
                </array></variables><constraints>
                <instantiation><list>x[][1..2]</list><values>1 2 3</values></instantiation>
                </constraints></instance>""",
        )

        assertEquals(listOf("x[-2][0]", "x[2][1]", "x[2][2]", "x[10][2]"), parsed.intVarNames.keys.toList())
        assertEquals(setOf(listOf(4L, 1L, 2L, 3L)), parsed.problem.solutions())
    }

    @Test
    fun `slide should enforce exactly the windows its attributes select`() {
        for ((slide, values, accepted) in listOf(
            Triple("""<slide circular="true"><list>x[]</list>$NE</slide>""", "0 1 0", false),
            Triple("""<slide circular="true"><list>x[]</list>$NE</slide>""", "0 1 2", true),
            Triple("""<slide circular="false"><list>x[]</list>$NE</slide>""", "0 1 0", true),
            Triple("""<slide><list offset="2">x[]</list>$NE</slide>""", "0 1 1 0", true),
            Triple("""<slide><list offset="2">x[]</list>$NE</slide>""", "0 1 2 2", false),
            Triple("""<slide circular="true"><list offset="2">x[]</list>$NE</slide>""", "0 1 1 2 0", false),
        )) {
            val size = values.split(" ").size

            val parsed = Xcsp3.parse(
                """<instance type="CSP"><variables><array id="x" size="[$size]">0..2</array></variables>
                    <constraints><instantiation><list>x[]</list><values>$values</values></instantiation>$slide
                    </constraints></instance>""",
            )

            val witnesses = BruteForceSolver(parsed.problem.bake()).enumerate(BruteForceParams())

            assertEquals(accepted, witnesses.any(),
                "$slide over $values")
        }
    }

    @Test
    fun `slide should reject circular windows whose published readings differ`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """<instance type="CSP"><variables><array id="x" size="[4]">0..2</array></variables><constraints>
                    <slide circular="true"><list>x[]</list><intension>eq(add(%0,%1),%2)</intension></slide>
                    </constraints></instance>""",
            )
        }
    }

    @Test
    fun `arrays with non-zero startIndex should preserve coordinates slices wildcards and aliases`() {
        val oneBased = Xcsp3.parse(
            """<instance type="CSP"><variables><array id="x" size="[2]" startIndex="1">1</array></variables>
                <constraints><sum><list>x[1..2]</list><condition>(le,1)</condition></sum></constraints></instance>""",
        )
        assertEquals(setOf("x[1]", "x[2]"), oneBased.intVarNames.keys)
        assertEquals(emptySet(), oneBased.problem.solutions(2))

        val mixed = Xcsp3.parse(
            """<instance type="CSP"><variables><array id="x" size="[2]" startIndex="1">
                <domain for="x[1]">0</domain><domain for="x[2]">1</domain></array>
                <array id="u" size="[2]" startIndex="1">2</array>
                <array id="y" size="[2]" startIndex="1" as="u"/></variables>
                <constraints><sum><list>x[]</list><condition>(eq,1)</condition></sum></constraints></instance>""",
        )
        assertEquals(setOf("x[1]", "x[2]", "u[1]", "u[2]", "y[1]", "y[2]"), mixed.intVarNames.keys)
        assertEquals(setOf(listOf(0L, 1L, 2L, 2L, 2L, 2L)), mixed.problem.solutions(6))

        val matrix = Xcsp3.parse(
            """<instance type="CSP"><variables><array id="m" size="[2][2]" startIndex="1">0..1</array>
                <var id="i">1</var><var id="j">2</var><var id="v">1</var></variables>
                <constraints><element startRowIndex="1" startColIndex="1">
                <matrix>m[][]</matrix><index>i j</index><value>v</value></element></constraints></instance>""",
        )
        assertEquals(setOf("m[1][1]", "m[1][2]", "m[2][1]", "m[2][2]", "i", "j", "v"), matrix.intVarNames.keys)
        assertTrue(matrix.problem.solutions(7).all { it[1] == 1L })
    }

    @Test
    fun `a wildcard over an empty array at the smallest startIndex should cover no cell`() {
        val empty = Xcsp3.parse(
            """<instance type="CSP"><variables><array id="x" size="[0]" startIndex="-2147483648">
                <domain for="x[]">0..1</domain></array><var id="y">1</var></variables></instance>""",
        )
        assertEquals(setOf("y"), empty.intVarNames.keys)
    }

    @Test
    fun `arrays should reject invalid startIndex and out of range slices`() {
        val invalid = listOf(
            """<instance><variables><array id="x" size="[2]" startIndex="bad">0..1</array></variables></instance>""",
            """<instance><variables><array id="x" size="[2]" startIndex="1">1</array></variables>
                <constraints><sum><list>x[0..1]</list><condition>(le,1)</condition></sum></constraints></instance>""",
            """<instance><variables><array id="x" size="[2]">1</array></variables>
                <constraints><sum><list>x[1..2]</list><condition>(le,1)</condition></sum></constraints></instance>""",
        )
        for (xml in invalid) {
            assertFailsWith<UnsupportedXcsp3Exception>(xml) { Xcsp3.parse(xml) }
        }
    }

    @Test
    fun `slide template parameters should not merge with digits in following child elements`() {
        val parsed = Xcsp3.parse(
            """<instance type="CSP"><variables><array id="x" size="[3]">0..3</array></variables>
                <constraints><slide><list>x[]</list><sum><list>%0 %1</list><coeffs>1 2</coeffs>
                <condition>(eq,3)</condition></sum></slide></constraints></instance>""",
        )

        assertEquals(setOf(listOf(1L, 1L, 1L)), parsed.problem.solutions(3))
    }

    @Test
    fun `group template parameters should not merge with digits in following child elements`() {
        val parsed = Xcsp3.parse(
            """<instance type="CSP"><variables>
                <var id="i">0..2</var><var id="a">1</var><var id="b">2</var><var id="c">1</var></variables>
                <constraints><group>
                <element><list>%...</list><index>%0</index><value>2</value></element>
                <args>i a b c</args></group></constraints></instance>""",
        )

        assertEquals(setOf(listOf(1L, 1L, 2L, 1L)), parsed.problem.solutions(4))
    }

    @Test
    fun `list restriction attributes should be rejected`() {
        val docs = listOf(
            """<instance><variables><array id="x" size="[3]">0..2</array></variables>
                <constraints><allDifferent><list restriction="symmetric">x[]</list>
                </allDifferent></constraints></instance>""",
            """<instance><variables><array id="x" size="[3]">0..2</array></variables>
                <constraints><sum><list restriction="strictlyIncreasing">x[]</list>
                <condition>(eq,3)</condition></sum></constraints></instance>""",
            """<instance><variables><array id="x" size="[3]">0..2</array></variables>
                <constraints><slide><list restriction="symmetric">x[]</list>$NE</slide></constraints></instance>""",
            """<instance><variables><array id="x" size="[3]">0..2</array></variables>
                <constraints><group><allDifferent><list restriction="symmetric">%0 %1 %2</list></allDifferent>
                <args>x[]</args></group></constraints></instance>""",
            """<instance type="COP"><variables><array id="x" size="[3]">0..2</array></variables>
                <objectives><minimize type="sum"><list restriction="symmetric">x[]</list>
                </minimize></objectives></instance>""",
        )
        for (xml in docs) {
            assertFailsWith<UnsupportedXcsp3Exception>(xml) { Xcsp3.parse(xml) }
        }
        val accepted = Xcsp3.parse(
            """<instance><variables><array id="x" size="[3]">0..2</array></variables>
                <constraints><allDifferent><list>x[]</list></allDifferent></constraints></instance>""",
        )
        assertEquals(6, accepted.problem.solutions(3).size)
    }

    @Test
    fun `element aliases outside variables should be rejected`() {
        val docs = listOf(
            """<instance><variables><var id="x">0..1</var></variables>
                <constraints><intension id="c1">eq(x,0)</intension><intension as="c1"/></constraints></instance>""",
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                <constraints><group id="g1">$NE<args>x y</args></group><group as="g1"/></constraints></instance>""",
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                <constraints><group>$NE<args id="a1">x y</args><args as="a1"/></group></constraints></instance>""",
            """<instance><variables><var id="x">0..1</var></variables>
                <constraints><block id="b1"><intension>eq(x,0)</intension></block>
                <block as="b1"/></constraints></instance>""",
            """<instance><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                <constraints><allDifferent><list id="l1">x y</list></allDifferent>
                <allDifferent><list as="l1"/></allDifferent></constraints></instance>""",
            """<instance><variables><var id="x">0..1</var></variables>
                <constraints as="c1"/></instance>""",
            """<instance type="COP"><variables><var id="x">0..1</var></variables>
                <objectives><minimize as="o1"/></objectives></instance>""",
            """<instance type="COP"><variables><var id="x">0..1</var></variables>
                <objectives><minimize type="sum"><list as="l1"/></minimize></objectives></instance>""",
            """<instance type="COP"><variables><var id="x">0..1</var></variables>
                <objectives as="o1"/></instance>""",
        )
        for (xml in docs) {
            assertFailsWith<UnsupportedXcsp3Exception>(xml) { Xcsp3.parse(xml) }
        }
    }

    @Test
    fun `an aliased array should preserve per-cell domains of its source array`() {
        val sparse = Xcsp3.parse(
            """<instance type="CSP"><variables>
                <array id="y" size="[2]"><domain for="y[0]">0..1</domain><domain for="y[1]">2..3</domain></array>
                <array id="w" size="[2]" as="y"/>
                </variables><constraints>
                <intension>eq(y[0],w[0])</intension><intension>eq(y[1],w[1])</intension>
                </constraints></instance>""",
        )
        assertEquals(4, sparse.problem.solutions(4).size)

        val denseWithOthers = Xcsp3.parse(
            """<instance type="CSP"><variables>
                <array id="y" size="[2]"><domain for="y[0]">0..1</domain><domain for="others">2..3</domain></array>
                <array id="w" size="[2]" as="y"/>
                <array id="z" size="[2]" as="w"/>
                </variables></instance>""",
        )
        val denseBounds = denseWithOthers.intVarNames.mapValues { (_, v) ->
            denseWithOthers.problem.intDomainOrNull(v)!!.let { it.min to it.max }
        }
        assertEquals(
            mapOf(
                "y[0]" to (0L to 1L), "y[1]" to (2L to 3L),
                "w[0]" to (0L to 1L), "w[1]" to (2L to 3L),
                "z[0]" to (0L to 1L), "z[1]" to (2L to 3L),
            ),
            denseBounds,
        )

        val partialShifted = Xcsp3.parse(
            """<instance type="CSP"><variables>
                <array id="y" size="[3]" startIndex="1">
                <domain for="y[1]">0..1</domain><domain for="y[3]">4..5</domain></array>
                <array id="w" size="[3]" startIndex="1" as="y"/>
                </variables></instance>""",
        )
        val partialBounds = partialShifted.intVarNames.mapValues { (_, v) ->
            partialShifted.problem.intDomainOrNull(v)!!.let { it.min to it.max }
        }
        assertEquals(
            mapOf(
                "y[1]" to (0L to 1L), "y[3]" to (4L to 5L),
                "w[1]" to (0L to 1L), "w[3]" to (4L to 5L),
            ),
            partialBounds,
        )
    }

    @Test
    fun `aliasing a mixed array with a mismatched shape or single variable should be rejected`() {
        val docs = listOf(
            """<instance><variables>
                <array id="y" size="[2]"><domain for="y[0]">0..1</domain><domain for="y[1]">2..3</domain></array>
                <array id="w" size="[3]" as="y"/></variables></instance>""",
            """<instance><variables>
                <array id="y" size="[2]"><domain for="y[0]">0..1</domain><domain for="y[1]">2..3</domain></array>
                <array id="w" size="[2]" startIndex="1" as="y"/></variables></instance>""",
            """<instance><variables>
                <array id="y" size="[2]"><domain for="y[0]">0..1</domain><domain for="y[1]">2..3</domain></array>
                <var id="v" as="y"/></variables></instance>""",
            """<instance><variables><array id="w" size="[2]" as="w"/></variables></instance>""",
        )
        for (xml in docs) {
            assertFailsWith<UnsupportedXcsp3Exception>(xml) { Xcsp3.parse(xml) }
        }

        val uniformAlias = Xcsp3.parse(
            """<instance><variables>
                <array id="u" size="[2]">0..1</array>
                <array id="uOthers" size="[2]"><domain for="others">0..1</domain></array>
                <array id="uAll" size="[2]"><domain for="uAll[]">0..1</domain></array>
                <array id="w" size="[3]" startIndex="1" as="u"/>
                <var id="v" as="u"/>
                <var id="vOthers" as="uOthers"/>
                <var id="vAll" as="uAll"/></variables></instance>""",
        )
        assertEquals(
            setOf(
                "u[0]", "u[1]", "uOthers[0]", "uOthers[1]", "uAll[0]", "uAll[1]",
                "w[1]", "w[2]", "w[3]", "v", "vOthers", "vAll",
            ),
            uniformAlias.intVarNames.keys,
        )
    }

    @Test
    fun `intension groups should accept expression arguments`() {
        val parsed = Xcsp3.parse(
            """<instance type="CSP"><variables>
                <var id="x">0..4</var><var id="y">0..4</var><var id="z">0..4</var></variables>
                <constraints><group>
                <intension>eq(%0,%1)</intension>
                <args>add(x,1) y</args>
                <args>mul(x,2) z</args>
                </group></constraints></instance>""",
        )

        assertEquals(
            setOf(listOf(0L, 1L, 0L), listOf(1L, 2L, 2L), listOf(2L, 3L, 4L)),
            parsed.problem.solutions(3),
        )
    }
}
