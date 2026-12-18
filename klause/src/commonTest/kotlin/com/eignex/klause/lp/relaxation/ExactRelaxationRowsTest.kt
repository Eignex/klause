package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.Presolver
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.math.abs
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
    fun `free real columns should preserve exact wide coefficients without splitting`() {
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
        assertEquals(1, reals.size)
        val realCol = reals.single()
        assertEquals(tiny, exact.entries(realCol).single().number.value)
        assertEquals(null, exact.column(realCol).bounds.lower)
        assertEquals(null, exact.column(realCol).bounds.upper)
        assertEquals(BigFraction.ONE, exact.rhs(0).value)
    }

    @Test
    fun `long linear row exceeding exact double mantissa normalizes into exact LP row`() {
        val coeff = 27_774_900_668_203_008L
        val rhs = 84_856_462_743_934_165L
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = arrayOf<Factor>(
                Linear(longArrayOf(coeff, coeff), intArrayOf(0, 1), LinearOp.LE, rhs),
            ),
        )

        for (reuseTemplates in listOf(false, true)) {
            val relaxation = CpToLpRelaxation(problem, null, reuseSourceTemplates = reuseTemplates)
                .build(RootDomains(problem))
            val view = assertNotNull(relaxation.model.doubleView)
            assertTrue(view.colVal.all { abs(it) <= 1.0 })
            assertTrue(abs(relaxation.model.rhsD(0)) <= 1.0)
            val exact = assertNotNull(relaxation.model.authoritativeModel())
            assertEquals(BigFraction.of(bigIntOf(coeff), bigIntOf(rhs)), exact.entries(0).single().number.value)
            assertEquals(BigFraction.ONE, exact.rhs(0).value)
        }
    }

    @Test
    fun `gcd-reduced wide exact linear row keeps normalized LP entries`() {
        val coeff0 = 27_774_900_668_203_008L
        val coeff1 = 20_000_000_000_000_001L
        val coeff2 = 18_000_000_000_000_003L
        val rhs = 350_000_000_000_000_000L
        val factor = bigIntOf(78_125L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10)),
            factors = arrayOf<Factor>(
                ExactLinear.of(
                    intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1), Term.ofIntVar(2)),
                    listOf(
                        BigFraction.of(bigIntOf(coeff0) * factor, BIG_ONE),
                        BigFraction.of(bigIntOf(coeff1) * factor, BIG_ONE),
                        BigFraction.of(bigIntOf(coeff2) * factor, BIG_ONE),
                    ),
                    LinearOp.LE,
                    BigFraction.of(bigIntOf(rhs) * factor, BIG_ONE),
                ),
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 5),
            ),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig(), PresolveContext.EMPTY).problem
        assertEquals(2, presolved.factors.size)
        val relaxation = CpToLpRelaxation(presolved, null, reuseSourceTemplates = true)
            .build(RootDomains(presolved))

        val view = assertNotNull(relaxation.model.doubleView)
        assertTrue(view.colVal.all { abs(it) <= 1.0 })
        assertTrue(abs(relaxation.model.rhsD(0)) <= 5.0)
        assertTrue(abs(relaxation.model.rhsD(1)) <= 5.0)
    }
}
