package com.eignex.klause.formats.opb

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.util.perCharSource
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class OpbTest {

    private data class PreparedOpb(
        val problem: Problem,
        val objective: LinearObjective?,
        val numDeclaredVars: Int,
    )

    private fun prepare(text: String): PreparedOpb {
        val doc = Opb.parse(text)
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        return PreparedOpb(assertIs<Problem>(ready.attachment.originalSource), ready.objective, doc.numDeclaredVars)
    }

    @Test
    fun `a malformed opb instance should raise a catchable format exception`() {
        assertFailsWith<OpbFormatException> { Opb.parse("+1 x1 +2 x2 8 ;\n") }
    }

    @Test
    fun `mixed constraints without objective should parse and prepare`() {
        val text = """
            * #variable= 5 #constraint= 3
            +1 x1 +4 x2 +2 x3 +5 x4 +2 x5 >= 8 ;
            -1 x1 +2 x2 -3 x3 +4 x4 +5 x5 <= 6 ;
            +1 x1 +1 x3 +2 x5 = 1 ;
        """.trimIndent()
        val out = prepare(text)
        assertNull(out.objective)
        assertEquals(5, out.problem.numBoolVars)
        assertEquals(0, out.problem.numIntVars)
        assertEquals(3, out.problem.factors.size)
        val first = out.problem.factors[0] as PseudoBoolean
        assertEquals(PbOp.GE, first.op)
        assertEquals(8L, first.bound)
        assertEquals(listOf(1L, 4L, 2L, 5L, 2L), first.weights.toList())
        assertEquals(
            listOf(0, 1, 2, 3, 4).map { Lit.make(it, true) },
            first.literals.toList(),
        )
    }

    @Test
    fun `a terminator glued to the preceding token should be accepted`() {
        val out = prepare("+1 x1 +1 x2 >= 1;")
        val pb = out.problem.factors[0] as PseudoBoolean
        assertEquals(PbOp.GE, pb.op)
        assertEquals(1L, pb.bound)
    }

    @Test
    fun `permitted opb and wbo token spacing should be accepted`() {
        val cases = listOf(
            """
            soft:5;
            min:+1 x1 ;
            [ 3 ] +1 x1 >=1 ;
            +1 x1<=-1 ;
            +1 x1=+1;
            """.trimIndent(),
            """
            soft: 5 ;
            min: +1 x1 ;
            [3]+1 x1>=1;
            +1 x1 <=-1 ;
            +1 x1 =+1 ;
            """.trimIndent(),
            """
            soft:5 ;
            min:+1 x1;
            [ +3 ]+1 x1 >= 1;
            +1 x1 <= -1;
            +1 x1 = 1;
            """.trimIndent(),
        )
        for (text in cases) {
            val doc = Opb.parse(text)
            assertEquals(1, doc.numDeclaredVars, text)
            val header = assertIs<OpbStatement.SoftHeader>(doc.statements[0], text)
            assertEquals(5L, header.top, text)
            val objective = assertIs<OpbStatement.Objective>(doc.statements[1], text)
            assertEquals(bigIntOf(1), objective.terms.single().coefficient, text)
            val soft = assertIs<OpbStatement.Constraint>(doc.statements[2], text)
            assertEquals(3L, soft.softCost, text)
            assertEquals(PbOp.GE, soft.relation.op, text)
            assertEquals(bigIntOf(1), soft.relation.bound, text)
            val le = assertIs<OpbStatement.Constraint>(doc.statements[3], text)
            assertEquals(PbOp.LE, le.relation.op, text)
            assertEquals(bigIntOf(-1), le.relation.bound, text)
            val eq = assertIs<OpbStatement.Constraint>(doc.statements[4], text)
            assertEquals(PbOp.EQ, eq.relation.op, text)
            assertEquals(bigIntOf(1), eq.relation.bound, text)
        }
    }

    @Test
    fun `malformed bracketed soft costs should be rejected`() {
        val malformed = listOf(
            "[] +1 x1 >= 1 ;",
            "[3 4] +1 x1 >= 1 ;",
            "[3 +1 x1 >= 1 ;",
            "[3] ;",
            "[abc] +1 x1 >= 1 ;",
        )
        for (text in malformed) {
            assertFailsWith<OpbFormatException>(text) { Opb.parse(text) }
        }
    }

    @Test
    fun `non-positive variable indices should be rejected before zero-based indexing`() {
        val malformed = listOf(
            "min: +1 x-2147483648 ;",
            "+1 x-2147483648 >= 1 ;",
            "+1 ~x-2147483648 >= 1 ;",
            "+1 x0 >= 1 ;",
            "+1 x-1 >= 1 ;",
            "+1 x+0 >= 1 ;",
        )
        for (text in malformed) {
            assertFailsWith<OpbFormatException>(text) { Opb.parse(text) }
        }
    }

    @Test
    fun `a min objective should fold its negation constant during preparation`() {
        val text = """
            min: 2 x1 +3 ~x2 ;
            +1 x1 +1 x2 >= 1 ;
        """.trimIndent()
        val out = prepare(text)
        val obj = assertNotNull(out.objective)
        assertEquals(2L, obj.boolWeightValues[0])
        assertEquals(-3L, obj.boolWeightValues[1])
        assertEquals(3L, obj.constant)
        assertEquals(0, obj.intCoefficientValues.size)
    }

    @Test
    fun `objective coefficients beyond 53 bits of precision should be preserved`() {
        val big = 9007199254740993L
        val out = prepare("min: $big x1 ;\n+1 x1 >= 0 ;\n")
        val obj = assertNotNull(out.objective)
        assertEquals(big, obj.boolWeightValues[0])
    }

    @Test
    fun `a product term should reify to an and indicator during preparation`() {
        val out = prepare("+1 x1 x2 >= 1 ;")
        assertEquals(3, out.problem.numBoolVars)
        val pb = out.problem.factors.filterIsInstance<PseudoBoolean>().single()
        assertEquals(listOf(Lit.make(2, true)), pb.literals.toList())
        assertEquals(listOf(1L), pb.weights.toList())
        assertEquals(3, out.problem.factors.filterIsInstance<Clause>().size)
    }

    @Test
    fun `equal products should share one indicator`() {
        val out = prepare("+1 x1 x2 +1 x2 x1 >= 1 ;")
        assertEquals(3, out.problem.numBoolVars)
        assertEquals(3, out.problem.factors.filterIsInstance<Clause>().size)
        val pb = out.problem.factors.filterIsInstance<PseudoBoolean>().single()
        assertEquals(Lit.make(2, true), pb.literals.single())
        assertEquals(bigIntOf(2), pb.constants.exactCoeff(0))
    }

    @Test
    fun `a wbo soft constraint should reify into an objective penalty`() {
        val text = """
            soft: 5 ;
            [3] +1 x1 >= 1 ;
            +1 x2 >= 1 ;
        """.trimIndent()
        val out = prepare(text)
        assertEquals(3, out.problem.numBoolVars)
        val reif = out.problem.factors.filterIsInstance<ReifiedPseudoBoolean>().single()
        assertEquals(2, reif.auxBoolVar)
        val obj = assertNotNull(out.objective)
        assertEquals(-3L, obj.boolWeightValues[2])
        assertEquals(3L, obj.constant)
    }

    @Test
    fun `violated cost should be bounded by the soft top`() {
        val text = """
            soft: 5 ;
            [3] +1 x1 >= 1 ;
        """.trimIndent()
        val out = prepare(text)
        val bound = out.problem.factors.filterIsInstance<PseudoBoolean>().single { it.op == PbOp.LE }
        assertEquals(4L, bound.bound)
        assertEquals(listOf(3L), bound.weights.toList())
        assertEquals(listOf(Lit.make(1, false)), bound.literals.toList())
    }

    @Test
    fun `a penalty at the soft top should keep a hard predicate in source coordinates`() {
        val relations = listOf(
            "2 x1 -2 x2 1 x3 >= 0" to longArrayOf(2L, -2L, 1L),
            "-2 x1 2 x2 -1 x3 <= 0" to longArrayOf(-2L, 2L, -1L),
        )
        for ((relation, weights) in relations) {
            val out = prepare("soft: 5; [5] $relation; [2] 1 x3 >= 1;")
            assertEquals(3, out.numDeclaredVars)
            assertEquals(4, out.problem.numBoolVars)
            val (predicate, restriction) = out.problem.factors.filterIsInstance<PseudoBoolean>()
            assertContentEquals(
                intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                predicate.literals,
            )
            assertContentEquals(weights, predicate.weights)
            assertContentEquals(longArrayOf(2L), restriction.weights)
            val objective = assertNotNull(out.objective)
            assertContentEquals(longArrayOf(0L, 0L, 0L, -2L), objective.boolWeightValues)
            assertEquals(2L, objective.constant)
        }
    }

    @Test
    fun `a later soft top should determine which penalties are allowed`() {
        val out = prepare("soft: 4; [5] 1 x1 >= 1; soft: 10;")

        assertEquals(1, out.problem.factors.filterIsInstance<ReifiedPseudoBoolean>().size)
    }

    @Test
    fun `a constraint statement missing its terminator or operator should be rejected`() {
        val malformed = listOf("+1 x1 >= 1", "+1 x1 1 ;")
        for (text in malformed) {
            assertTrue(runCatching { Opb.parse(text) }.isFailure, text)
        }
    }

    @Test
    fun `tokens after a constraint right hand side should be rejected`() {
        val error = parseError("+1 x1 >= 1 unexpected ;")
        assertTrue("after its right-hand side" in error, error)
    }

    @Test
    fun `wide weighted literals should retain one pseudo Boolean relation without integer channels`() {
        val out = prepare("+9223372036854775808 x1 +1 x2 >= 99999999999999999999 ;")
        val factor = out.problem.factors.filterIsInstance<PseudoBoolean>().single()

        assertEquals(parseBigInt("9223372036854775808"), factor.constants.exactCoeff(0))
        assertEquals(parseBigInt("99999999999999999999"), factor.constants.exactBound)
        assertEquals(0, out.problem.numIntVars)
        assertEquals(1, out.problem.numFactors)
    }

    @Test
    fun `wide soft relations should retain an exact reified source body`() {
        val out = prepare("soft: 5 ; [1] +18446744073709551616 x1 >= 1 ;")
        val factor = out.problem.factors.filterIsInstance<ReifiedPseudoBoolean>().single()

        assertEquals(parseBigInt("18446744073709551616"), factor.constants.exactCoeff(0))
        assertEquals(factor.auxBoolVar, factor.activator)
        assertEquals(0, out.problem.numIntVars)
        assertNotNull(out.objective)
    }

    @Test
    fun `a forced soft row with wide weights should keep its exact hard body`() {
        val wide = "18446744073709551616"
        val out = prepare("soft: 5; [5] $wide x1 >= 1;")

        val factor = out.problem.factors.filterIsInstance<PseudoBoolean>().single()
        assertEquals(parseBigInt(wide), factor.constants.exactCoeff(0))
        assertEquals(1, out.problem.numBoolVars)
        assertEquals(0L, assertNotNull(out.objective).constant)
    }

    @Test
    fun `wide soft cost should be rejected at parse time while wide objective declines at preparation`() {
        val doc = Opb.parse("min: 99999999999999999999 x1 ;\n+1 x1 >= 0 ;\n")
        val declined = assertIs<DeferredSourceOutcome.Declined>(doc.prepare(KlauseConfig.current.problemSettings()))
        assertTrue("64-bit range" in declined.detail.orEmpty(), declined.detail.orEmpty())
        assertTrue("64-bit range" in parseError("[99999999999999999999] +1 x1 >= 1 ;"))
    }

    @Test
    fun `a negative wbo soft cost should be rejected`() {
        assertTrue("non-negative" in parseError("[-1] +1 x1 >= 1 ;"))
    }

    private fun parseError(text: String): String = runCatching { Opb.parse(text) }.exceptionOrNull()?.message.orEmpty()

    @Test
    fun `parse should not depend on source chunk boundaries`() {
        val text = ";;soft: 5; min: +2 ~x+2 x1\r\n" +
            "  * x99 in a comment\r\n" +
            " -9223372036854775808 x3 +9223372036854775808 x3;\n" +
            "[3] +9223372036854775808 ~x+2 x1 -1 x7 >= 9223372036854775808; -1 x4 = -1;"
        fun shape(source: CharSource): Triple<Int, Int, Int> {
            val doc = Opb.parse(source)
            val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
            val problem = assertIs<Problem>(ready.attachment.originalSource)
            return Triple(doc.numDeclaredVars, problem.numBoolVars, problem.factors.size)
        }
        assertEquals(shape(StringCharSource(text)), shape(perCharSource(text)))
    }

    @Test
    fun `a terminated malformed statement fails before reading later input`() {
        val source = object : CharSource {
            private var first = true

            override fun next(): String {
                check(first) { "Read past the malformed statement" }
                first = false
                return "+1 x1 8;\n"
            }

            override fun close() = Unit
        }

        assertFailsWith<OpbFormatException> { Opb.parse(source) }
    }
}
