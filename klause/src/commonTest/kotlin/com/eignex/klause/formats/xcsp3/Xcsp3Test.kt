package com.eignex.klause.formats.xcsp3

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class Xcsp3Test {
    @Test
    fun `string and streaming sources should retain the same declared semantics`() {
        val xml = """
            <instance format="XCSP3" type="CSP"><variables><var id="x">0..2</var></variables></instance>
        """.trimIndent()

        val sources = listOf(Xcsp3.parse(xml), Xcsp3.parse(StringCharSource(xml)))

        for (source in sources) {
            assertEquals(xcsp3Semantics, source.semantics.declared)
            assertEquals(xcsp3Semantics, source.problem.semantics.effective)
        }
    }

    @Test
    fun `XCSP3 should reject an undeclared integer range override`() {
        val xml = """
            <instance format="XCSP3" type="CSP"><variables><var id="x">0..2</var></variables></instance>
        """.trimIndent()

        val error = assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(xml, semanticOverrides = SemanticOverrides(
                undeclaredIntegers = BoundsOverride(lower = BoundOverride.Open),
            ))
        }

        assertTrue("undeclared integer bounds do not apply" in error.message.orEmpty())
    }

    @Test
    fun `unsupported instance types and root elements should be rejected`() {
        val docs = listOf(
            """<instance format="XCSP3" type="QCSP"><variables><var id="x">0..1</var></variables></instance>""",
            """<instance format="XCSP3" type="QCSP+"><variables><var id="x">0..1</var></variables></instance>""",
            """<instance format="XCSP3" type="QCOP"><variables><var id="x">0..1</var></variables></instance>""",
            """<instance format="XCSP3" type="WCSP"><variables><var id="x">0..1</var></variables></instance>""",
            """<instance format="XCSP3" type="FCSP"><variables><var id="x">0..1</var></variables></instance>""",
            """<instance format="XCSP3" type="SCSP"><variables><var id="x">0..1</var></variables></instance>""",
            """<instance format="XCSP2" type="CSP"><variables><var id="x">0..1</var></variables></instance>""",
            """<problem format="XCSP3" type="CSP"><variables><var id="x">0..1</var></variables></problem>""",
        )
        for (xml in docs) {
            assertFailsWith<UnsupportedXcsp3Exception>(xml) { Xcsp3.parse(xml) }
        }
    }

    @Test
    fun `unimplemented top-level semantic sections should be rejected`() {
        val docs = listOf(
            """
            <instance format="XCSP3">
              <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
              <quantification><exists>x</exists><forall>y</forall></quantification>
              <constraints><intension>eq(x,y)</intension></constraints>
            </instance>
            """.trimIndent(),
            """
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">0..1</var></variables>
              <probabilities><probability var="x">0.5</probability></probabilities>
            </instance>
            """.trimIndent(),
            """
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">0..1</var></variables>
              <stages><stage>x</stage></stages>
            </instance>
            """.trimIndent(),
            """
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">0..1</var></variables>
              <agents><agent id="a">x</agent></agents>
            </instance>
            """.trimIndent(),
        )
        for (xml in docs) {
            assertFailsWith<UnsupportedXcsp3Exception>(xml) { Xcsp3.parse(xml) }
        }
    }

    @Test
    fun `non-semantic annotations section should be accepted`() {
        val xml = """
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">0..1</var></variables>
              <constraints><intension>eq(x,1)</intension></constraints>
              <annotations><decision>x</decision></annotations>
            </instance>
        """.trimIndent()

        val ints = sat(xml)

        assertEquals(listOf(1), ints.toList())
    }

    @Test
    fun `XCSP3 declaration builders should capture the same ambient resources as parsing`() {
        val saved = KlauseConfig.current
        try {
            KlauseConfig.current = saved.copy(largeSpanThreshold = 17)

            val built = Compiler.Builder().build()
            val parsed = Xcsp3.parse(
                """<instance format="XCSP3" type="CSP"><variables><var id="x">0..2</var></variables></instance>""",
            )

            assertEquals(17L, built.problem.settings.largeSpanThreshold)
            assertEquals(parsed.problem.settings, built.problem.settings)
        } finally {
            KlauseConfig.current = saved
        }
    }

    private fun sat(xml: String): IntArray {
        val r = BacktrackSolver(Xcsp3.parse(xml).problem.bake()).solve(BacktrackParams(randomSeed = 0L))
        assertTrue(r is SolveResult.Sat, "expected SAT, got $r")
        return IntArray(r.assignment.ints.size) { r.assignment.ints[it].toInt() }
    }

    @Test
    fun `a product bound beyond Long should preserve a small witness`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">0..4294967296</var><var id="y">0..4294967296</var>
                </variables><constraints><intension>eq(add(mul(x,y),1),2)</intension></constraints></instance>""",
        )

        val witness = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 100)),
        ).assignment

        assertEquals(listOf(1L, 1L), witness.ints.take(2))
    }

    @Test
    fun `a wide signed product should remain exact inside another product`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">-4294967296</var><var id="y">4294967296</var>
                <var id="z">0..1</var></variables><constraints>
                <intension>eq(mul(x,y,z),mul(-65536,65536,65536,65536))</intension>
                </constraints></instance>""",
        )

        val witness = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 100)),
        ).assignment

        assertEquals(listOf(-4294967296L, 4294967296L, 1L), witness.ints.take(3))
    }

    @Test
    fun `a weighted sum should preserve cancellation between wide products`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">4294967296</var><var id="y">-4294967296</var>
                <var id="w">1..4294967296</var></variables><constraints>
                <sum><list>x y</list><coeffs>w x</coeffs><condition>(eq,0)</condition></sum>
                </constraints></instance>""",
        )

        val witness = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 100)),
        ).assignment

        assertEquals(4294967296L, witness.ints[2])
    }

    @Test
    fun `absolute value should preserve witnesses with wide affine operand bounds`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">0..9223372036854775806</var>
                </variables><constraints><intension>eq(abs(mul(2,x)),2)</intension></constraints></instance>""",
        )

        val witness = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 100)),
        ).assignment

        assertEquals(1L, witness.ints[0])
    }

    @Test
    fun `absolute value should retain the magnitude of the minimum signed word`() {
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">-9223372036854775808..1</var>
                </variables><constraints><intension>eq(abs(x),mul(-2147483648,-2147483648,2))</intension>
                </constraints></instance>""",
        )

        val witness = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 100)),
        ).assignment

        assertEquals(Long.MIN_VALUE, witness.ints[0])
    }

    @Test
    fun `materializing a signed word image should preserve a minimum word coefficient`() {
        val minimum = "mul(-2147483648,-2147483648,-2)"
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">0..1</var>
                </variables><constraints><intension>eq(max(mul($minimum,x),$minimum),$minimum)</intension>
                </constraints></instance>""",
        )

        val witness = assertIs<SolveResult.Sat>(
            BacktrackSolver(parsed.problem.bake()).solve(BacktrackParams(randomSeed = 0L, maxDecisions = 100)),
        ).assignment

        assertEquals(1L, witness.ints[0])
    }

    @Test
    fun `a wide term required as a single power base should report a materialization error`() {
        val error = assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """<instance><variables><var id="x">4611686018427387904..4611686018427387905</var>
                    </variables><constraints><intension>eq(pow(mul(2,x),2),4)</intension></constraints></instance>""",
            )
        }

        assertTrue(error.message.orEmpty().contains("cannot materialise an integer expression"))
    }

    @Test
    fun `a 4-queens CSP with allDifferent and intension should parse and solve SAT`() {
        val xml = """
            <instance format="XCSP3" type="CSP">
              <variables><array id="q" size="[4]"> 1..4 </array></variables>
              <constraints>
                <allDifferent> q[] </allDifferent>
                <intension> ne(add(q[0],0), add(q[1],1)) </intension>
                <intension> ne(sub(q[0],0), sub(q[1],1)) </intension>
              </constraints>
            </instance>
        """.trimIndent()
        val p = Xcsp3.parse(xml).problem
        assertEquals(4, p.numIntVars)
        assertTrue(p.factors.any { it is AllDifferent })
        assertTrue(p.factors.count { it is Linear } >= 2)
        sat(xml)
    }

    @Test
    fun `a malformed document should surface as a catchable format exception`() {
        assertFailsWith<UnsupportedXcsp3Exception> { Xcsp3.parse("<a") }
    }

    @Test
    fun `a COP with a sum constraint and maximize objective should solve to its optimum`() {
        val xml = """
            <instance format="XCSP3" type="COP">
              <variables>
                <var id="a"> 0..2 </var><var id="b"> 0..2 </var><var id="c"> 0..2 </var>
              </variables>
              <constraints>
                <sum><list> a b c </list><coeffs> 1 1 1 </coeffs><condition> (le,4) </condition></sum>
              </constraints>
              <objectives><maximize type="sum"><list> a b c </list><coeffs> 3 2 1 </coeffs></maximize></objectives>
            </instance>
        """.trimIndent()
        val parsed = Xcsp3.parse(xml)
        val obj = requireNotNull(parsed.objective)
        val r = BacktrackSolver(parsed.problem.bake()).minimize(obj.toLinearObjective(),
            BacktrackParams(randomSeed = 0L))
        assertTrue(r is MinimizeResult.Optimal, "expected Optimal, got $r")
        assertEquals(-10.0, r.objective)
    }

    @Test
    fun `multiple objectives should be rejected`() {
        val xml = """
            <instance type="COP"><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
              <constraints><intension>eq(x,0)</intension></constraints>
              <objectives combination="lexico"><minimize>x</minimize><maximize>y</maximize></objectives>
            </instance>
        """.trimIndent()

        assertFailsWith<UnsupportedXcsp3Exception> { Xcsp3.parse(xml) }
    }

    @Test
    fun `objective coefficients should scale each term before aggregation`() {
        for ((type, coeffs, optimum) in listOf(
            Triple("maximum", "3 2", 4.0),
            Triple("minimum", "-3 2", -6.0),
            Triple("nValues", "2 1", 1.0),
            Triple("nValues", "0x2", 1.0),
        )) {
            val parsed = Xcsp3.parse(
                """
                <instance type="COP"><variables><var id="x">1..2</var><var id="y">1..2</var></variables>
                  <constraints><intension>eq(add(x,y),3)</intension></constraints>
                  <objectives><minimize type="$type"><list>x y</list><coeffs>$coeffs</coeffs></minimize></objectives>
                </instance>
                """.trimIndent(),
            )

            val result = BacktrackSolver(parsed.problem.bake())
                .minimize(requireNotNull(parsed.objective).toLinearObjective(), BacktrackParams(randomSeed = 0L))

            assertEquals(optimum, assertIs<MinimizeResult.Optimal>(result).objective, type)
        }
    }

    @Test
    fun `unsupported objective coefficients should be rejected`() {
        for (coeffs in listOf("1", "x y", "1 2 3")) {
            val xml = """
                <instance type="COP"><variables><var id="x">1..2</var><var id="y">1..2</var></variables>
                  <objectives><maximize type="minimum"><list>x y</list><coeffs>$coeffs</coeffs></maximize></objectives>
                </instance>
            """.trimIndent()

            assertFailsWith<UnsupportedXcsp3Exception>(coeffs) { Xcsp3.parse(xml) }
        }
    }

    @Test
    fun `a weighted objective term outside the signed word range should be rejected`() {
        val xml = """
            <instance type="COP"><variables><var id="x">${Long.MAX_VALUE}</var><var id="y">0</var></variables>
              <objectives><minimize type="maximum"><list>x y</list><coeffs>2 1</coeffs></minimize></objectives>
            </instance>
        """.trimIndent()

        assertFailsWith<UnsupportedXcsp3Exception> { Xcsp3.parse(xml) }
    }

    @Test
    fun `extremum objectives should preserve both optimization directions`() {
        for ((type, minimizing, maximizing) in listOf(Triple("minimum", 0L, 1L), Triple("maximum", 1L, 2L))) {
            for (sense in listOf("minimize", "maximize")) {
                val parsed = Xcsp3.parse(
                    """
                    <instance type="COP"><variables><var id="x">0..2</var><var id="y">0..2</var></variables>
                    <constraints><intension>eq(add(x,y),2)</intension></constraints>
                    <objectives><$sense type="$type">x y x</$sense></objectives></instance>
                    """.trimIndent(),
                )

                val result = BacktrackSolver(parsed.problem.bake())
                    .minimize(requireNotNull(parsed.objective).toLinearObjective(), BacktrackParams(randomSeed = 0L))

                assertTrue(result is MinimizeResult.Optimal, "expected Optimal, got $result")
                val expected = if (sense == "maximize") -maximizing else minimizing
                assertEquals(expected.toDouble(), result.objective)
            }
        }
    }

    @Test
    fun `maximizing the minimum 32-bit coefficient should preserve objective direction`() {
        val parsed = Xcsp3.parse(
            """
            <instance type="COP"><variables><var id="x">0..1</var></variables>
              <objectives><maximize><list>x</list><coeffs>-2147483648</coeffs></maximize></objectives>
            </instance>
            """.trimIndent(),
        )

        val result = BacktrackSolver(parsed.problem.bake())
            .minimize(requireNotNull(parsed.objective).toLinearObjective(), BacktrackParams(randomSeed = 0L))

        assertTrue(result is MinimizeResult.Optimal, "expected Optimal, got $result")
        assertEquals(0.0, result.objective)
    }

    @Test
    fun `a star column over a wide domain should parse as a short support below the cap`() {
        // Expanding '*' over a's 1.5M values would exceed the 1M tuple cap.
        val xml = """
            <instance type="CSP">
              <variables><var id="a"> 0..1500000 </var><var id="b"> 0..3 </var></variables>
              <constraints><extension><list> a b </list><supports> (*,1) </supports></extension></constraints>
            </instance>
        """.trimIndent()
        assertEquals(1, sat(xml)[Xcsp3.parse(xml).intVarNames.getValue("b")])
    }

    @Test
    fun `a very wide contiguous domain should parse without enumerating every value`() {
        val xml = """
            <instance type="CSP">
              <variables><var id="a"> 0..1000000000 </var></variables>
              <constraints><intension> eq(a,999999999) </intension></constraints>
            </instance>
        """.trimIndent()
        assertEquals(999999999, sat(xml)[Xcsp3.parse(xml).intVarNames.getValue("a")])
    }

    @Test
    fun `widely separated domain values should be retained in order`() {
        for ((declaration, expected) in listOf(
            "0 1000000000" to listOf(0L, 1000000000L),
            "-9223372036854775808 -1 1" to listOf(Long.MIN_VALUE, -1L, 1L),
        )) {
            val parsed = Xcsp3.parse(
                """<instance><variables><var id="x">$declaration</var></variables></instance>""",
            )

            val domain = assertNotNull(parsed.problem.intDomainOrNull(parsed.intVarNames.getValue("x")))
            val span = assertNotNull(domain.spanOrNull(expected.size.toLong()))
            assertEquals(expected, List(span.size, span::valueAt))
        }
    }

    @Test
    fun `unordered domain ranges should preserve their exact union at the upper endpoint`() {
        val max = Long.MAX_VALUE
        val parsed = Xcsp3.parse(
            """<instance><variables><var id="x">
                ${max - 1}..$max ${max - 6}..${max - 5} ${max - 5}..${max - 4} ${max - 2} $max
               </var></variables></instance>""",
        )

        val domain = assertNotNull(parsed.problem.intDomainOrNull(parsed.intVarNames.getValue("x")))
        val span = assertNotNull(domain.spanOrNull(6))
        assertEquals(listOf(max - 6, max - 5, max - 4, max - 2, max - 1, max), List(span.size, span::valueAt))
    }

    @Test
    fun `a domain with an interior hole should exclude the gap value`() {
        val decl = """<instance type="CSP"><variables><var id="x"> 1..3 5 </var></variables>"""
        fun solve(c: String): SolveResult = BacktrackSolver(
            Xcsp3.parse("$decl<constraints>$c</constraints></instance>").problem.bake(),
        ).solve(BacktrackParams(randomSeed = 0L))
        assertTrue(solve("<intension> eq(x,4) </intension>") is SolveResult.Unsat)
        assertTrue(solve("<intension> eq(x,5) </intension>") is SolveResult.Sat)
    }

    @Test
    fun `allEqual with except should be rejected`() {
        assertFailsWith<UnsupportedXcsp3Exception> {
            Xcsp3.parse(
                """
                <instance type="CSP"><variables><array id="x" size="[2]"> 0..2 </array></variables>
                <constraints><allEqual><list> x[] </list><except> 0 </except></allEqual></constraints></instance>
                """.trimIndent(),
            )
        }
    }

    @Test
    fun `a 2D array should resolve wildcard range and mixed index references`() {
        val xml = """
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[2][3]"> 0..9 </array></variables>
              <constraints>
                <allDifferent> x[][] </allDifferent>
                <allDifferent> x[0][] </allDifferent>
                <allDifferent> x[0..1][0] </allDifferent>
              </constraints>
            </instance>
        """.trimIndent()
        val p = Xcsp3.parse(xml).problem
        assertEquals(6, p.numIntVars) // 2 x 3 cells
        val alldiffs = p.factors.filterIsInstance<AllDifferent>()
        assertEquals(listOf(6, 3, 2), alldiffs.map { it.vars.size })
        sat(xml)
    }

    @Test
    fun `a group should share one extension tuple array across its rows`() {
        val xml = """
            <instance type="CSP">
              <variables><array id="x" size="[3][2]"> 0..1 </array></variables>
              <constraints>
                <group>
                  <extension><list> %0 %1 </list><supports> (0,1)(1,0) </supports></extension>
                  <args> x[0][0] x[0][1] </args>
                  <args> x[1][0] x[1][1] </args>
                  <args> x[2][0] x[2][1] </args>
                </group>
              </constraints>
            </instance>
        """.trimIndent()
        val tables = Xcsp3.parse(xml).problem.factors.filterIsInstance<Table>()
        assertEquals(3, tables.size)
        assertSame(tables[0].tuples, tables[1].tuples)
        assertSame(tables[1].tuples, tables[2].tuples)
    }

    @Test
    fun `parse should not depend on source chunk boundaries`() {
        val text = "<instance format='XCSP3' type='CSP'><variables><var id='x'> 0..4 </var>" +
            "<var id='y'> 0..4 </var></variables><constraints><intension> le(add(x,y),4) </intension>" +
            "</constraints></instance>"
        fun shape(source: CharSource) =
            Xcsp3.parse(source).problem.let { Triple(it.numBoolVars, it.numIntVars, it.factors.size) }
        assertEquals(shape(StringCharSource(text)), shape(perCharSource(text)))
    }
}
