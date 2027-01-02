package com.eignex.klause.solver.plan

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.compile.compile
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.realProblem
import com.eignex.klause.schema.FloatHandle
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.times
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
import com.eignex.klause.solver.theory.polynomialRequest
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.TheoryEncoding
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.skema.SchemaDef
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SharedPolynomialModelTest {
    @Test
    fun `an ineligible polynomial scope should install no supported prefix in either source order`() {
        for (support in listOf(EncoderSupport.UNSUPPORTED, EncoderSupport.RELAXATION_ONLY,
            EncoderSupport.CONDITIONED)) {
            for (reverse in listOf(false, true)) {
                val row = nonNegative()
                val excluded = Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE),
                    LinearOp.LE, BigFraction.ONE)
                val factors = if (reverse) arrayOf<Factor>(excluded, row) else arrayOf<Factor>(row, excluded)
                val source = unitInterval(*factors, numBoolVars = 1)
                var installed = 0
                var decline: EncoderDecline? = null
                val projections = FactorProjectionProviders(encoder = EncoderProvider { factor, _ ->
                    if (factor === excluded) Encoder(support, requiredBooleans =
                        if (support == EncoderSupport.CONDITIONED) mapOf(SourceBoolId(0) to true) else emptyMap())
                    else Encoder(EncoderSupport.EQUIVALENT) { _, encoding ->
                        installed++
                        encoding.polynomial(PolynomialRealFormula.Constant(true))
                        null
                    }
                }).prepare(source)

                val model = SharedPolynomialModel.lower(source, null, projections,
                    ExecutionControl.Never) { decline = it }

                assertNull(model)
                assertEquals(if (support == EncoderSupport.CONDITIONED) EncoderDecline.CONDITIONS
                else EncoderDecline.UNSUPPORTED, decline)
                assertEquals(0, installed)
            }
        }
    }

    @Test
    fun `polynomial preflight exhaustion should retain spent work without installing a prefix`() {
        val source = unitInterval(*Array(3) { nonNegative() })
        var installed = 0
        var charged = 0L
        val stop = ExecutionControl(Cancellation { charged >= 2 }, WorkMeter { charged += it })
        val projections = installing(source) { encoding ->
            installed++
            encoding.polynomial(PolynomialRealFormula.Constant(true))
            null
        }

        val plan = source.preparePolynomialExecutionPlan(projections = projections, cancellation = stop)

        assertNull(plan.polynomialModel)
        assertEquals(PreparedPlanDecline.RESOURCE, plan.decline)
        assertEquals(0, installed)
        assertTrue(charged >= 2)
    }

    @Test
    fun `a polynomial installer observing a transient stop should withhold its completed emissions`() {
        val source = unitInterval(nonNegative())
        var stopNext = false
        val stop = ExecutionControl { stopNext.also { stopNext = false } }
        val projections = installing(source) { encoding ->
            encoding.polynomial(PolynomialRealFormula.Constant(true))
            stopNext = true
            encoding.cancellation()
            null
        }

        val plan = source.preparePolynomialExecutionPlan(projections = projections, cancellation = stop)

        assertNull(plan.polynomialModel)
        assertEquals(PreparedPlanDecline.RESOURCE, plan.decline)
    }

    @Test
    fun `an admitted polynomial scope should still honor actual installer declines`() {
        val source = unitInterval(*Array(2) { nonNegative() })
        var installed = 0
        var decline: EncoderDecline? = null
        val projections = installing(source) { encoding ->
            installed++
            encoding.polynomial(PolynomialRealFormula.Constant(true))
            EncoderDecline.UNSUPPORTED.takeIf { encoding.sourceFactorIndex == 1 }
        }

        val model = SharedPolynomialModel.lower(source, null, projections, ExecutionControl.Never) { decline = it }

        assertNull(model)
        assertEquals(EncoderDecline.UNSUPPORTED, decline)
        assertEquals(2, installed)
    }

    @Test
    fun `a polynomial installer emitting no relation should not produce a model`() {
        val source = unitInterval(nonNegative())
        var decline: EncoderDecline? = null
        val projections = installing(source) { null }

        val model = SharedPolynomialModel.lower(source, null, projections, ExecutionControl.Never) { decline = it }

        assertNull(model)
        assertEquals(EncoderDecline.UNSUPPORTED, decline)
    }

    @Test
    fun `a polynomial receiver should reject another source capture before installing`() {
        val row = nonNegative()
        val source = unitInterval(row)
        val foreign = unitInterval(row)
        var installed = 0
        val projections = installing(foreign) { encoding ->
            installed++
            encoding.polynomial(PolynomialRealFormula.Constant(true))
            null
        }

        assertFailsWith<IllegalArgumentException> {
            SharedPolynomialModel.lower(source, null, projections, ExecutionControl.Never) { }
        }
        assertEquals(0, installed)
    }

    @Test
    fun `a polynomial source formula should retain its empty factor scope`() {
        val source = Problem(0, 0, emptyArray(), emptyArray())

        val model = assertNotNull(source.preparePolynomialExecutionPlan(
            PolynomialRealFormula.Constant(false)).polynomialModel)
        val result = model.service.invocation().use { it.check(PolynomialCondition()) }

        assertSame(source, model.source)
        assertEquals(emptyList(), model.encodingAttributions)
        assertIs<QfNraResult.Unsatisfiable>(result)
    }

    @Test
    fun `compiled continuous products should select shared exact completion`() {
        val x = FloatHandle("x", -2.0, 2.0)
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to FloatSpec(-2.0, 2.0),
                "square" to NamedConstraint((x * x) eq 2.0),
            ),
        ).compile()
        val route = assertIs<SourceProblemRoute.Polynomial>(compiled.problem.pipelineRoute())

        val execution = OpenTheoryPipeline.execute(route.request, engine = FiniteEngine.BACKTRACK)

        val witness = assertIs<OpenTheoryResult.Sat>(execution.result).assignment
        val real = assertNotNull(witness.algebraicRealValue(assertNotNull(compiled.sourceRealId(x)).index))
        assertEquals(0, AlgebraicArithmetic().signAt(RationalPolynomial.of(-2, 0, 1), real))
    }

    @Test
    fun `a bake cut short by cancellation should not be retained`() {
        val model = assertNotNull(Problem(0, 0, emptyArray(), emptyArray())
            .preparePolynomialExecutionPlan(PolynomialRealFormula.Constant(true)).polynomialModel)
        val interrupted = model.finitePointCheck(null, ExecutionControl { true })

        assertNotSame(interrupted, model.finitePointCheck(null, ExecutionControl.Never))
    }

    @Test
    fun `polynomial participation should propagate through reversed clause chains in linear work`() {
        val chainLength = 300
        val factors = Array<Factor>(chainLength + 2) { index ->
            when {
                index < chainLength -> Clause(intArrayOf(Lit.make(index, false), Lit.make(index + 1, true)))
                index == chainLength -> Linear.reified(
                    Lit.make(chainLength, true), intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.GE, 3.0,
                )
                else -> Product.real(0, 0, 1)
            }
        }
        val source = realProblem(
            *factors,
            numBoolVars = chainLength + 1,
            realLower = doubleArrayOf(0.0, 4.0),
            realUpper = doubleArrayOf(3.0, 4.0),
        )
        var polls = 0
        val stop = ExecutionControl { ++polls > 15_000 }
        val projections = FactorProjectionProviders.default().prepare(source)

        val model = assertNotNull(SharedPolynomialModel.lower(source, null, projections, stop) {})

        assertEquals(factors.size, model.encodingAttributions.size)
        model.service.invocation().use { query ->
            assertIs<QfNraResult.Unsatisfiable>(query.check(PolynomialCondition(bools = mapOf(0 to true))))
            assertIs<QfNraResult.Satisfiable>(query.check(PolynomialCondition(bools = mapOf(0 to false))))
        }
    }

    @Test
    fun `execution planning should stop promptly when cancelled during polynomial completion check`() {
        val factors = Array<Factor>(32) { index -> Clause(intArrayOf(Lit.make(index, true))) }
        val source = Problem(numBoolVars = 32, numIntVars = 0, intDomains = emptyArray(), factors = factors)
        var polls = 0
        val stop = ExecutionControl { ++polls >= 3 }

        val plan = source.prepareExecutionPlan(cancellation = stop)

        assertEquals(PreparedPlanDecline.RESOURCE, plan.decline)
        assertTrue(polls < 10)
    }

    @Test
    fun `nonlinear integer plan preparation should honor cancellation`() {
        val count = 64
        val source = NonlinearIntegerProblem(
            formula = PolynomialRealFormula.Constant(true),
            numericCount = count,
            boolCount = 0,
            intVarNames = (0 until count).associate { "x$it" to it },
            realVarNames = emptyMap(),
            boolVarNames = emptyMap(),
        )
        var polls = 0
        val stop = ExecutionControl { ++polls >= 5 }

        val plan = source.prepareExecutionPlan(stop)

        assertNull(plan)
        assertTrue(polls < count)
    }

    @Test
    fun `positive feasibility tolerance should skip exact polynomial lowering and service construction`() {
        val semantics = SourceSemantics(
            SourceFormat.IR,
            feasibilityTolerance = SourceTolerance(SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L))),
        ).resolve()
        val source = unitInterval(nonNegative()).withSourceSemantics(semantics)
        var installed = 0
        val projections = installing(source) { encoding ->
            installed++
            encoding.polynomial(PolynomialRealFormula.Constant(true))
            null
        }

        val plan = source.preparePolynomialExecutionPlan(projections = projections)

        assertEquals(0, installed)
        assertNull(assertNotNull(plan.polynomialModel).serviceOrNull)
        assertNull(plan.polynomialRequest().problemOrNull)
    }

    // Rows of a scope are told apart by identity, so every call makes a new one.
    private fun nonNegative() =
        Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.GE, BigFraction.ZERO)

    private fun unitInterval(vararg factors: Factor, numBoolVars: Int = 0) = realProblem(
        *factors,
        numBoolVars = numBoolVars,
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(1.0),
    )

    // Projections whose encoder claims every factor as equivalent and runs `install` for it.
    private fun installing(source: Problem, install: (TheoryEncoding) -> EncoderDecline?) =
        FactorProjectionProviders(encoder = EncoderProvider { _, _ ->
            Encoder(EncoderSupport.EQUIVALENT) { _, encoding -> install(encoding) }
        }).prepare(source)
}
