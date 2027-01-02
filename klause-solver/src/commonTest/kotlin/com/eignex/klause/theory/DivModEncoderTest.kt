package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.realProblem
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenExactNeighborhood
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.theory.polynomialRequest
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DivModEncoderTest {
    @Test
    fun `SMT minimum word division should retain its exact over-word quotient`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            declaredIntDomains = openIntDomains(3),
            factors = arrayOf(
                Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, bigIntOf(Long.MIN_VALUE)),
                Linear(intArrayOf(1), arrayOf(BIG_ONE), LinearOp.EQ, parseBigInt("9223372036854775808")),
                Linear(intArrayOf(1), intArrayOf(2), LinearOp.EQ, 0),
                DivMod(0, bigIntOf(-1), 1, 2, DivisionConvention.EUCLIDEAN),
            ),
        )
        val relation = source.factors.filterIsInstance<DivMod>().single()
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = source.prepareExecutionPlan())

        val sample = queries.use { assertIs<NeighborhoodResult.Witness>(it.checkAt()).sample }

        assertEquals(bigIntOf(Long.MIN_VALUE), sample.exactIntValue(0))
        assertEquals(parseBigInt("9223372036854775808"), sample.exactIntValue(relation.quotient))
    }

    @Test
    fun `variable divisor linear installation should require and attribute its fixing`() {
        val factor = DivMod(0, 1, 2, 3)
        val source = Problem(0, 4, Array(4) { IntDomain(-8, 8) }, arrayOf<Factor>(factor))
        val prepared = FactorProjectionProviders.default().prepare(source)

        assertEquals(EncoderSupport.CONDITIONED, prepared.encoder(0, EncodingTarget.LINEAR).support)
        assertEquals(EncoderSupport.EQUIVALENT, prepared.encoder(0, EncodingTarget.POLYNOMIAL).support)
        assertEquals(EncoderSupport.UNSUPPORTED, prepared.encoder(0, EncodingTarget.DIFFERENCE).support)
        assertNull(prepared.linearTheoryModel(EncodingTarget.LINEAR))
        val installed = assertNotNull(
            prepared.linearTheoryModel(
                EncodingTarget.LINEAR,
                fixedIntegers = mapOf(SourceIntId(1) to bigIntOf(-3)),
            ),
        )
        assertTrue(
            installed.factors.all {
                (it as EncodedTheoryFactor).attribution.integerConditions ==
                    mapOf(SourceIntId(1) to bigIntOf(-3))
            },
        )
    }

    @Test
    fun `correlated theory outputs should conflict with a joint dividend equality`() {
        val parsed = admitSmt(
            """
            (declare-const a Int) (assert (= (div a 3) 2))
            (assert (= (mod a 3) 2)) (assert (= a 7))
            """.trimIndent(),
        )
        val plan = parsed.model.prepareExecutionPlan()
        val queries = OpenExactNeighborhood(parsed.model, TheoryParams(), preparedSource = plan)

        val result = queries.use { it.checkAt() }

        assertIs<NeighborhoodResult.Refuted>(result)
    }

    @Test
    fun `theory operand windows should retract before checking a sibling`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            declaredIntDomains = openIntDomains(3),
            factors = arrayOf(
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 2),
                DivMod(0, bigIntOf(3), 1, 2, DivisionConvention.EUCLIDEAN),
            ),
        )
        val index = 0
        val factor = source.factors.filterIsInstance<DivMod>().single()
        val plan = source.prepareExecutionPlan()
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = plan)
        queries.use {
            val five = mapOf(index to BigFraction.ofLong(5))
            assertIs<NeighborhoodResult.Refuted>(it.checkAt(point = five))
            val eight = mapOf(index to BigFraction.ofLong(8))
            val sample = assertIs<NeighborhoodResult.Witness>(it.checkAt(point = eight)).sample

            assertEquals(8L, sample.intValue(index))
            assertEquals(2L, sample.intValue(factor.remainder))
        }
    }

    @Test
    fun `wide Euclidean source terms should retain their original exact correlation`() {
        val base = parseBigInt("1000000000000000000000000000000")
        val domains = SourceIntDomains.ofBounds(
            IntBounds.fromFiniteBounds(
                longArrayOf(0L, 0L, 2L),
                longArrayOf(2L, 0L, 2L),
                openLo = booleanArrayOf(false, true, false),
                openHi = booleanArrayOf(false, true, false),
                packedOpenLo = null,
                packedOpenHi = null,
            ),
        )
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            declaredIntDomains = domains,
            factors = arrayOf(
                DivMod(
                    WideAffineInt(mapOf(0 to BIG_ONE), base),
                    base,
                    WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
                    WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
                    DivisionConvention.EUCLIDEAN,
                ),
            ),
        )
        val factor = source.factors.filterIsInstance<DivMod>().single { it.isWide }
        val queries = OpenExactNeighborhood(source, TheoryParams(), preparedSource = source.prepareExecutionPlan())

        val sample = queries.use { assertIs<NeighborhoodResult.Witness>(it.checkAt()).sample }

        assertEquals(DivisionConvention.EUCLIDEAN, factor.convention)
        assertEquals(bigIntOf(2), sample.exactIntValue(0))
    }

    @Test
    fun `interrupted formula expansion should discard the complete relation scope`() {
        val source = intProblem(Array(3) { IntDomain(-8, 8) }, DivMod(0, bigIntOf(3), 1, 2))
        var work = 0L
        val stop = ExecutionControl(Cancellation { work > 0L }, WorkMeter { work += it })
        var decline: EncoderDecline? = null
        val prepared = FactorProjectionProviders.default().prepare(source)

        val installed = prepared.linearTheoryModel(
            EncodingTarget.LINEAR,
            cancellation = stop,
            onDecline = { decline = it },
        )

        assertTrue(work > 0L)
        assertNull(installed)
        assertEquals(EncoderDecline.RESOURCE, decline)
    }

    @Test
    fun `polynomial encoding should enforce signed variable division and zero exclusion`() {
        for (convention in DivisionConvention.entries) {
            for (values in listOf(
                longArrayOf(-7, 3, -2, -1),
                longArrayOf(-7, 3, -3, 2),
                longArrayOf(-7, -3, 2, -1),
                longArrayOf(-7, -3, 3, 2),
                longArrayOf(7, -3, -2, 1),
                longArrayOf(0, 0, 0, 0),
                longArrayOf(7, 3, 1, 4),
                longArrayOf(7, 3, 2, 2),
            )) {
                val factor = DivMod(0, 1, 2, 3, convention)
                val formula = divModPolynomialFormula(factor) { PolynomialExpression.Variable(SourceRealId(it)) }
                val valid = if (values[1] == 0L) {
                    false
                } else {
                    val remainder = if (convention == DivisionConvention.TRUNCATING) {
                        values[0] % values[1]
                    } else {
                        (values[0] % values[1] + kotlin.math.abs(values[1])) % kotlin.math.abs(values[1])
                    }
                    values[3] == remainder && values[0] == values[1] * values[2] + remainder
                }

                assertEquals(
                    if (valid) PolynomialFormula.TRUE else PolynomialFormula.FALSE,
                    truthAt(formula, values.indices.associateWith { values[it] }),
                    "$convention ${values.contentToString()}",
                )
            }
        }
    }

    @Test
    fun `shared polynomial completion should correlate a variable divisor with a real constraint`() {
        val source = realProblem(
            DivMod(0, 1, 2, 3),
            Product.mixed(2, 0, 1),
            intDomains = arrayOf(IntDomain(7, 7), IntDomain(2, 3), IntDomain(2, 3), IntDomain(1, 1)),
            realLower = doubleArrayOf(1.0, 3.0),
            realUpper = doubleArrayOf(1.0, 3.0),
        )
        val plan = source.prepareExecutionPlan()

        val result = OpenTheoryPipeline.execute(plan.polynomialRequest(), engine = FiniteEngine.BACKTRACK).result

        assertTrue(assertNotNull(plan.polynomialModel).encodingAttributions.any { it.sourceFactorIndex == 0 })
        assertEquals("2", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(1))
    }

    @Test
    fun `joint polynomial constraints should refute an incompatible source divisor fixing`() {
        val source = realProblem(
            DivMod(0, 1, 2, 3),
            Product.mixed(2, 0, 1),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 3),
            intDomains = arrayOf(IntDomain(7, 7), IntDomain(2, 3), IntDomain(2, 3), IntDomain(1, 1)),
            realLower = doubleArrayOf(1.0, 3.0),
            realUpper = doubleArrayOf(1.0, 3.0),
        )
        val plan = source.prepareExecutionPlan()

        val result = OpenTheoryPipeline.execute(plan.polynomialRequest(), engine = FiniteEngine.BACKTRACK).result

        assertIs<OpenTheoryResult.Unsat>(result)
    }

    @Test
    fun `noninjective remapping should retain every polynomial role`() {
        val mapping = VarRemap(intArrayOf(), intArrayOf(0, 1, 0, 1))
        val factor = DivMod(0, 1, 2, 3).remap(mapping) as DivMod
        val formula = divModPolynomialFormula(factor) { PolynomialExpression.Variable(SourceRealId(it)) }
        for (a in -1L..1L) {
            for (b in -1L..1L) {
                val valid = b != 0L && a / b == a && a % b == b

                assertEquals(
                    if (valid) PolynomialFormula.TRUE else PolynomialFormula.FALSE,
                    truthAt(formula, mapOf(0 to a, 1 to b)),
                    "$a $b",
                )
            }
        }
    }

    @Test
    fun `wide truncating division should enforce truncating semantics in linear and polynomial encodings`() {
        val wide = DivMod(
            WideAffineInt(emptyMap(), bigIntOf(-7)),
            bigIntOf(3),
            WideAffineInt(mapOf(0 to BIG_ONE), BIG_ZERO),
            WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
            DivisionConvention.TRUNCATING,
        )
        val linearSource = Problem(0, 2, arrayOf(IntDomain(-5, 5), IntDomain(-3, 3)), arrayOf<Factor>(wide))
        val linearSample = OpenExactNeighborhood(
            linearSource,
            TheoryParams(),
            preparedSource = linearSource.prepareExecutionPlan(),
        ).use { assertIs<NeighborhoodResult.Witness>(it.checkAt()).sample }
        assertEquals(bigIntOf(-2), linearSample.exactIntValue(0))
        assertEquals(bigIntOf(-1), linearSample.exactIntValue(1))

        val polySource = realProblem(
            wide,
            Product.mixed(0, 0, 1),
            intDomains = arrayOf(IntDomain(-5, 5), IntDomain(-3, 3)),
            realLower = doubleArrayOf(1.0, -5.0),
            realUpper = doubleArrayOf(1.0, 5.0),
        )
        val polyResult = OpenTheoryPipeline.execute(
            polySource.prepareExecutionPlan().polynomialRequest(),
            engine = FiniteEngine.BACKTRACK,
        ).result
        val sat = assertIs<OpenTheoryResult.Sat>(polyResult)
        assertEquals("-2", sat.assignment.intValue(0))
        assertEquals("-1", sat.assignment.intValue(1))
    }

    private fun openIntDomains(count: Int): SourceIntDomains = SourceIntDomains.ofBounds(
        IntBounds.fromFiniteBounds(
            LongArray(count),
            LongArray(count),
            openLo = BooleanArray(count) { true },
            openHi = BooleanArray(count) { true },
            packedOpenLo = null,
            packedOpenHi = null,
        ),
    )
}
