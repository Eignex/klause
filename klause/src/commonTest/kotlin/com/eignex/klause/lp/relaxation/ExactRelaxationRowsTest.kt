package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.presolve.Presolve
import com.eignex.klause.presolve.PresolveShared.withSourcePassDelta
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ExactRelaxationRowsTest {
    @Test
    fun `wide mixed row should certify its original source equality`() {
        val tiny = BigFraction.of(BIG_ONE, parseBigInt("100000000000000000000"))
        val row = ExactLinear.of(
            intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, tiny),
            LinearOp.EQ,
            BigFraction.ONE + tiny,
        )
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(1, 1)),
            arrayOf<Factor>(row),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val relaxation = CpToLpRelaxation(problem, null).build(RootDomains(problem))

        val result = solveAndCertify(relaxation.model)

        assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
        val point = assertNotNull(result.exactPrimal)
        val column = relaxation.colRealId.indexOf(0)
        assertEquals(BigFraction.ONE, point[column])
    }

    @Test
    fun `a wide range should retain an exact slack width across rounded endpoints`() {
        val tiny = BigFraction.of(BIG_ONE, parseBigInt("100000000000000000000"))
        val row = ExactLinearInterval.of(
            intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), BigFraction.ONE, BigFraction.ONE + tiny,
        )
        val problem = Problem(
            0, 0, emptyArray(), arrayOf<Factor>(row),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(2.0),
        )

        val exact =
            assertNotNull(CpToLpRelaxation(problem, null).build(RootDomains(problem)).model.authoritativeModel())

        assertEquals(1, exact.m)
        assertEquals(
            BigFraction.of(BIG_ONE, parseBigInt("100000000000000000001")),
            exact.column(exact.n).bounds.upper?.number?.value,
        )
    }

    @Test
    fun `intersected source bounds should keep separate LP inequalities after a round trip`() {
        val columns = intArrayOf(0, 1)
        val source = Problem(0, 2, Array(2) { IntDomain(0, 3) }, listOf(
            Linear(intArrayOf(1, 1), columns, LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), columns, LinearOp.LE, 2),
        ))
        val delta = Presolve.removeRedundantSourceConstraints(source, ExecutionControl.Never)
        val merged = assertNotNull(source.withSourcePassDelta(delta))
        val codecs = FactorCodecs.builtin
        val restored = codecs.decodeFromJsonElement(codecs.encodeToJsonElement(merged.factors.single()))
        val problem = merged.withFactors(arrayOf(restored))

        val relaxation = CpToLpRelaxation(problem, null).build(RootDomains(problem))

        assertEquals(2, assertNotNull(relaxation.model.authoritativeModel()).m)
    }

    @Test
    fun `wide indicator should retain both pin premises when active and retract its row otherwise`() {
        val tiny = BigFraction.of(BIG_ONE, parseBigInt("100000000000000000000"))
        val row = ExactLinear.of(
            intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, tiny),
            LinearOp.GE,
            BigFraction.ONE,
        )
        val factor = LinearIndicator(1, true, row)
        val problem = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            arrayOf<Factor>(factor),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val relaxer = CpToLpRelaxation(problem, null)
        val pinned = object : RelaxationDomains {
            override fun intDomain(varId: Int): IntDomain = if (varId == 1) IntDomain(1, 1) else IntDomain(0, 1)
            override fun boolValue(varId: Int): Boolean? = null
        }

        val active = relaxer.build(pinned)
        val retracted = relaxer.build(RootDomains(problem))

        val exact = assertNotNull(active.model.authoritativeModel())
        assertEquals(1, exact.m)
        assertFalse(exact.row(0).global)
        val premises = assertNotNull(exact.row(0).premises)
        assertEquals(listOf(false, true), premises.boundEntries().map { it.upper })
        assertTrue(premises.boundEntries().all { it.variable == 1 && it.threshold.value == BigFraction.ONE })
        assertEquals(0, retracted.model.m)
    }

    @Test
    fun `split free real columns should preserve opposite exact wide coefficients`() {
        val tiny = BigFraction.of(BIG_ONE, parseBigInt("100000000000000000000"))
        val row = ExactLinear.of(
            intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
            listOf(BigFraction.ONE, tiny),
            LinearOp.LE,
            BigFraction.ONE,
        )
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(-2, 2)),
            arrayOf<Factor>(row),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )

        val relaxation = CpToLpRelaxation(problem, null).build(RootDomains(problem))

        val exact = assertNotNull(relaxation.model.authoritativeModel())
        val reals = relaxation.colRealId.indices.filter { relaxation.colRealId[it] == 0 }
        assertEquals(2, reals.size)
        assertTrue(reals.map { exact.entries(it).single().number.value }.containsAll(listOf(tiny, tiny.negated())))
        assertEquals(BigFraction.ofLong(3), exact.rhs(0).value)
    }
}
