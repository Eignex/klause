package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.formats.flatzinc.flatZincSemantics
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.integerPolynomialProjection
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.TheoryRealId
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialTheoryService
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class FactorPolynomialProjectionTest {
    @Test
    fun `open integer squares should complete with native finite distinct counts`() {
        val count = NValue(4, intArrayOf(1, 2, 3))
        val source = Problem(
            0, 5, arrayOf(IntDomain(0, 0), IntDomain(1, 2), IntDomain(1, 1), IntDomain(1, 1), IntDomain(2, 2)),
            arrayOf(
                Linear(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.EQ, 0),
                Product.real(0, 0, 1),
                Linear(longArrayOf(-1), intArrayOf(1), doubleArrayOf(1.0), intArrayOf(1), LinearOp.GE, 0),
                count,
            ),
            openIntLo = booleanArrayOf(true, false, false, false, false),
            openIntHi = booleanArrayOf(true, false, false, false, false),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val invocation = prepareSource(SourceAttachment(source))

        val execution =
            assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        val point = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        val plan = assertNotNull(invocation.preparedPlan)
        assertEquals(ComponentResponsibility.FINITE, plan.factorOwner(3).responsibility)
        assertSame(count, assertNotNull(plan.model).factors[3])
        assertNull(plan.finiteIntegerCoordinate(0))
        val integer = BigFraction.of(parseBigInt(point.intValue(0)), BIG_ONE)
        assertEquals(integer, point.algebraicRealValue(0)?.rational)
        val square = assertNotNull(point.algebraicRealValue(1)?.rational)
        assertEquals(integer * integer, square)
        assertEquals(listOf("2", "1", "1", "2"), (1..4).map(point::intValue))
        assertTrue(square >= BigFraction.ofLong(2))
    }

    @Test
    fun `guarded arithmetic should condition the same finite choices as the native count`() {
        val invocation = prepareSource(SourceAttachment(guardedSquare()), engine = FiniteEngine.MIXED)

        for ((guard, value) in listOf(true to "1", false to "2")) {
            val assumptions = Assumptions.None.withBool(0, guard)
            val params = NonlinearIntegerTheoryParams(
                polynomial = PolynomialTheoryParams(strategy = PolynomialStrategyParams(assumptions = assumptions)),
            )
            val execution = assertIs<SourceExecutionResult.Polynomial>(
                SourceSetup.execute(SourceExecutionRequest(invocation, params)))

            val result = assertIs<OpenTheoryResult.Sat>(execution.result.result)
            assertEquals(guard, result.assignment.boolValue(0))
            assertEquals(value, result.assignment.intValue(1))
            if (guard) assertEquals(0.0, result.stats.search.nodes.sum)
        }
    }

    @Test
    fun `a conflicting guard should preserve the other finite branch`() {
        val invocation = prepareSource(SourceAttachment(guardedSquare()))
        val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(
                backtrack = BacktrackParams(randomSeed = 0L, valueSelector = IndomainMax),
                assumptions = Assumptions.None.withInt(1, 2L),
            ),
        ))

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, params)))

        val result = assertIs<OpenTheoryResult.Sat>(execution.result.result)
        assertEquals(false, result.assignment.boolValue(0))
        assertTrue(result.stats.search.fails.sum > 0)
    }

    private fun guardedSquare(): Problem = Problem(
        1, 5, arrayOf(IntDomain(0, 0), IntDomain(1, 3), IntDomain(1, 1), IntDomain(2, 2), IntDomain(2, 2)),
        arrayOf(
            Linear(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.EQ, 0),
            Product.real(0, 0, 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), doubleArrayOf(-1.0), intArrayOf(1), doubleArrayOf(1.0),
                LinearOp.GE, 0.0),
            NValue(4, intArrayOf(1, 2, 3)),
        ),
        openIntLo = booleanArrayOf(true, false, false, false, false),
        openIntHi = booleanArrayOf(true, false, false, false, false),
        numRealVars = 2,
        realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 1.0),
        realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 1.0),
    )

    @Test
    fun `finite exhaustion should preserve an undecided open integer completion`() {
        val invocation = prepareSource(SourceAttachment(coupledCube()))
        val assumptions = Assumptions.None.withInt(1, 2L)
        val params = NonlinearIntegerTheoryParams(
            maximumCandidates = 2,
            polynomial = PolynomialTheoryParams(strategy = PolynomialStrategyParams(assumptions = assumptions)),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, params)))

        val result = assertIs<OpenTheoryResult.Unknown>(execution.result.result)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertTrue(execution.result.stats.workSpent > 0)
    }

    @Test
    fun `a later finite leaf should still accept an integral relaxation witness`() {
        val invocation = prepareSource(SourceAttachment(coupledCube()))
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(strategy = PolynomialStrategyParams(
                backtrack = BacktrackParams(randomSeed = 0L, valueSelector = IndomainMax),
            )),
        )

        for (candidates in listOf(1L, params.maximumCandidates)) {
            val execution = assertIs<SourceExecutionResult.Polynomial>(
                SourceSetup.execute(SourceExecutionRequest(invocation, params.copy(maximumCandidates = candidates))))

            val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
            assertEquals("1", assignment.intValue(1))
            assertEquals("1", assignment.intValue(0))
        }
    }

    @Test
    fun `finite decisions and open tuples should share the caller node allowance`() {
        val invocation = prepareSource(SourceAttachment(coupledCube()))
        val budget = NodeBudget(2L)
        val params = NonlinearIntegerTheoryParams(nodeBudget = budget, polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(backtrack = BacktrackParams(
                randomSeed = 0L,
                valueSelector = IndomainMax,
            )),
        ))

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, params)))

        val result = assertIs<OpenTheoryResult.Unknown>(execution.result.result)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertEquals(2L, budget.spent)
    }

    @Test
    fun `finite composition should charge the containing arithmetic allowance once`() {
        val invocation = prepareSource(SourceAttachment(coupledCube()))
        var charged = 0L
        val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(
            maximumWork = 64L,
            cancellation = ExecutionControl(accounting = WorkMeter { charged += it }),
        ))

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, params)))

        val result = assertIs<OpenTheoryResult.Unknown>(execution.result.result)
        assertEquals(TerminationReason.BudgetExhausted, result.reason)
        assertEquals(64L, charged)
        assertEquals(charged, execution.result.stats.workSpent)
    }

    @Test
    fun `a cancelled traversal should avoid opening the finite peer`() {
        var opened = 0
        val providers = FactorProjectionProviders(propagation = PropagationProjectionProvider { factor ->
            val native = BuiltInPropagationProjectionProvider.select(factor)
            if (factor !is NValue || native == null) native else PropagationProjection(
                native.capability, native.assignmentCheck, native.inertReason,
            ) { local ->
                opened++
                native.create(local, null)
            }
        })
        val invocation = prepareSource(SourceAttachment(coupledCube()), providers = providers)
        val before = opened
        val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(backtrack = BacktrackParams(
                randomSeed = 0L,
                cancellation = ExecutionControl { true },
            )),
        ))

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation, params)))

        assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(execution.result.result).reason)
        assertEquals(before, opened)
    }

    private fun coupledCube(): Problem = Problem(
        0, 5, arrayOf(IntDomain(0, 0), IntDomain(1, 2), IntDomain(1, 1), IntDomain(2, 2), IntDomain(2, 2)),
        arrayOf(
            Linear(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.EQ, 0),
            Power(Power.Coordinate.Real(SourceRealId(0)), 3, Power.Coordinate.Real(SourceRealId(1))),
            Linear(longArrayOf(-1), intArrayOf(1), doubleArrayOf(1.0), intArrayOf(1), LinearOp.EQ, 0),
            NValue(4, intArrayOf(1, 2, 3)),
        ),
        openIntLo = booleanArrayOf(true, false, false, false, false),
        openIntHi = booleanArrayOf(true, false, false, false, false),
        numRealVars = 2,
        realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
        realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY },
    )

    @Test
    fun `integer products should enforce their complete relation in open polynomial projection`() {
        val source = Problem(0, 3, arrayOf(IntDomain(2, 2), IntDomain(3, 3), IntDomain(0, 0)),
            arrayOf(com.eignex.klause.factor.arithmetic.Product(0, 1, 2)),
            openIntLo = booleanArrayOf(false, false, true), openIntHi = booleanArrayOf(false, false, true))
        val projection = assertNotNull(source.integerPolynomialProjection(source,
            FactorProjectionProviders.Default.prepare(source), ExecutionControl.Never) {})
        val formula = projection.formula

        PolynomialTheoryService(formula.formula, formula.boolCount, formula.numericCount).invocation().use { query ->
            val invalid = mapOf(2 to BigFraction.ofLong(5))
            val valid = mapOf(2 to BigFraction.ofLong(6))

            assertIs<QfNraResult.Unsatisfiable>(query.check(PolynomialCondition(lower = invalid, upper = invalid)))
            assertIs<QfNraResult.Satisfiable>(query.check(PolynomialCondition(lower = valid, upper = valid)))
        }
    }

    @Test
    fun `selected open polynomial execution should retain original identities for every strategy`() {
        val product = Product.real(0, 0, 1)
        val source = Problem(0, 1, arrayOf(IntDomain(0, 0)), arrayOf(product),
            openIntLo = booleanArrayOf(true), openIntHi = booleanArrayOf(true),
            numRealVars = 2, realLower = doubleArrayOf(1.0, 1.0), realUpper = doubleArrayOf(1.0, 1.0))

        for (engine in FiniteEngine.entries) {
            val invocation = prepareSource(SourceAttachment(source), engine = engine)
            val plan = assertNotNull(invocation.preparedPlan)
            val execution = assertIs<PreparedExecution.NonlinearInteger>(plan.execution)
            val projection = assertNotNull(execution.projection)

            assertEquals(SourceExecutionKind.NONLINEAR_INTEGER, SourceSetup.executionKind(invocation))
            assertSame(source, plan.originalSource)
            assertSame(product, projection.model.factors.single())
            assertEquals(0, plan.integerCoordinate(0))
            assertEquals(1, plan.realCoordinate(0))
            assertEquals(2, plan.realCoordinate(1))
            assertNull(plan.finiteIntegerCoordinate(0))
            assertTrue(source.intBounds.isOpenLower(0) && source.intBounds.isOpenUpper(0))
            assertEquals(mapOf(SourceRealId(0) to TheoryRealId(1), SourceRealId(1) to TheoryRealId(2)),
                projection.attributions.single().realEmbeddings)
        }
    }

    @Test
    fun `mixed product projection should keep integer and real coordinates separate`() {
        val source = Problem(0, 2, arrayOf(IntDomain(2, 2), IntDomain(0, 0)),
            arrayOf(Product.real(0, 0, 1), Product.mixed(0, 0, 2)),
            openIntLo = booleanArrayOf(false, true), openIntHi = booleanArrayOf(false, true),
            numRealVars = 3, realLower = doubleArrayOf(1.0, 1.0, 2.0), realUpper = doubleArrayOf(1.0, 1.0, 2.0))
        val invocation = prepareSource(SourceAttachment(source))

        val execution = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(SourceExecutionRequest(invocation)))

        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        assertEquals("2", assignment.intValue(0))
        assertEquals("1", assignment.realValue(0))
        assertEquals("2", assignment.realValue(2))
        val projection = assertNotNull(assertIs<PreparedExecution.NonlinearInteger>(
            assertNotNull(invocation.preparedPlan).execution).projection)
        assertEquals(mapOf(SourceIntId(0) to TheoryRealId(0)), projection.attributions[1].integerEmbeddings)
        assertEquals(mapOf(SourceRealId(0) to TheoryRealId(2), SourceRealId(2) to TheoryRealId(4)),
            projection.attributions[1].realEmbeddings)
    }

    @Test
    fun `factor backed quadratic publication should retain an original wide integer`() {
        val source = admitSmt("(declare-const n Int) (declare-const x Real) " +
            "(assert (= n 9223372036854775808)) (assert (= (* x x) 2))")
        val objective = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(
            SemanticRational.ONE, QuadraticVariable.Int(SourceIntId(0)))))
        val invocation = SourceSetup.prepare(SourceSetupRequest(source.source, FiniteEngine.BACKTRACK, objective))

        val execution = assertIs<SourceExecutionResult.Quadratic>(
            SourceSetup.execute(SourceExecutionRequest(invocation)))

        val point = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result.result).incumbent
        assertEquals(parseBigInt("9223372036854775808"), point.sample.exactIntValue(0))
        assertNotNull(point.sample.witnessCertificate?.quadraticPublication)
        assertIs<SourceEvidenceCheck.Checked>(checkQuadraticSourceWitness(
            assertNotNull(invocation.preparedPlan), point.sample, ExecutionControl.Never, PolynomialLimits()))
    }

    @Test
    fun `mixed integer optimization should retain its original affine objective binding`() {
        val source = admitSmt("(declare-const n Int) (declare-const x Real) " +
            "(assert (= n 9223372036854775808)) (assert (= (* x x) 2)) (minimize n)")
        val objective = assertNotNull(source.objective).toLinearObjective()
        val invocation = prepareSource(
            source.source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED, objective = objective,
        )

        val execution = assertIs<SourceExecutionResult.Quadratic>(
            SourceSetup.execute(SourceExecutionRequest(invocation)))

        val point = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result.result).incumbent
        assertEquals(parseBigInt("9223372036854775808"), point.sample.exactIntValue(0))
        assertEquals(0L, execution.result.result.stats.portfolio.arms.sumOf { it.faults })
    }

    @Test
    fun `one heuristic move should publish a source fixed wide integer`() {
        val source = admitSmt("(declare-const n Int) (assert (= n 100000000000000000000)) " +
            "(minimize (* n n))")
        val invocation = SourceSetup.prepare(SourceSetupRequest(source.source, FiniteEngine.LOCAL_SEARCH,
            assertNotNull(source.quadraticObjective), source.sense))

        val execution = assertIs<SourceExecutionResult.Quadratic>(SourceSetup.execute(SourceExecutionRequest(
            invocation, NonlinearIntegerTheoryParams(maximumMoves = 1))))

        val point = assertIs<QuadraticOptimizationResult.BestFound>(execution.result.result).incumbent
        assertEquals(parseBigInt("100000000000000000000"), point.sample.exactIntValue(0))
        assertEquals("10000000000000000000000000000000000000000", point.value.rational.toString())
    }

    @Test
    fun `factor backed quadratic checking should reject an invalid mixed point`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 0)), arrayOf(Product.mixed(0, 0, 1)),
            openIntLo = booleanArrayOf(true), openIntHi = booleanArrayOf(true),
            numRealVars = 2, realLower = doubleArrayOf(1.0, 0.0), realUpper = doubleArrayOf(1.0, 4.0))
        val plan = source.preparePolynomialExecutionPlan()
        val point = Sample(booleanArrayOf(), longArrayOf(2), doubleArrayOf(1.0, 3.0),
            exactReals = listOf(BigFraction.ONE, BigFraction.ofLong(3)))

        val checked = checkQuadraticSourceWitness(plan, point, ExecutionControl.Never, PolynomialLimits())

        assertIs<SourceEvidenceCheck.Rejected>(checked)
    }

    @Test
    fun `integer projection should preserve finite holes beside an open declaration`() {
        val source = Problem(0, 2, arrayOf(IntDomain(0, 0), IntDomain(0, 2).excludeValue(1)), emptyArray(),
            openIntLo = booleanArrayOf(true, false), openIntHi = booleanArrayOf(true, false))
        val projections = FactorProjectionProviders.Default.prepare(source)
        val projection = assertNotNull(source.integerPolynomialProjection(source, projections,
            ExecutionControl.Never) {})
        val formula = projection.formula

        PolynomialTheoryService(formula.formula, formula.boolCount, formula.numericCount).invocation().use { query ->
            val excluded = mapOf(0 to BigFraction.ZERO, 1 to BigFraction.ONE)
            val included = mapOf(0 to BigFraction.ZERO, 1 to BigFraction.ofLong(2))

            assertIs<QfNraResult.Unsatisfiable>(query.check(PolynomialCondition(lower = excluded, upper = excluded)))
            assertIs<QfNraResult.Satisfiable>(query.check(PolynomialCondition(lower = included, upper = included)))
        }
    }

    @Test
    fun `unsupported whole scopes should decline before installing a factor prefix`() {
        for (unsupportedFirst in listOf(false, true)) {
            val first = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0)
            val second = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2)
            val source = Problem(0, 1, arrayOf(IntDomain(0, 0)), arrayOf(first, second),
                openIntLo = booleanArrayOf(true), openIntHi = booleanArrayOf(true))
            var installs = 0
            val unsupported = if (unsupportedFirst) first else second
            val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
                if (target != EncodingTarget.POLYNOMIAL) BuiltInEncoderProvider.select(factor, target)
                else Encoder(if (factor === unsupported) EncoderSupport.UNSUPPORTED else EncoderSupport.EQUIVALENT) {
                        _,
                        encoding,
                    ->
                    installs++
                    encoding.polynomial(PolynomialRealFormula.Constant(true))
                    null
                }
            })
            val declines = ArrayList<EncoderDecline>()

            val projection = source.integerPolynomialProjection(source, providers.prepare(source),
                ExecutionControl.Never, onDecline = declines::add)

            assertNull(projection)
            assertEquals(0, installs)
            assertEquals(listOf(EncoderDecline.UNSUPPORTED), declines)
        }
    }

    @Test
    fun `conditioned integer encoders should require actual source pins`() {
        for (fixed in listOf(false, true)) {
            val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2)
            val source = Problem(0, 2, arrayOf(IntDomain(2, 2), IntDomain(0, 0)), arrayOf(row),
                openIntLo = booleanArrayOf(!fixed, true), openIntHi = booleanArrayOf(!fixed, true))
            var installs = 0
            val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
                if (target != EncodingTarget.POLYNOMIAL) BuiltInEncoderProvider.select(factor, target)
                else Encoder(EncoderSupport.CONDITIONED, requiredIntegers = listOf(SourceIntId(0))) { _, encoding ->
                    installs++
                    assertEquals(bigIntOf(2), encoding.fixedInteger(SourceIntId(0)))
                    encoding.polynomial(PolynomialRealFormula.Constant(true))
                    null
                }
            })
            val declines = ArrayList<EncoderDecline>()

            val projection = source.integerPolynomialProjection(source, providers.prepare(source),
                ExecutionControl.Never, onDecline = declines::add)

            assertEquals(if (fixed) 1 else 0, installs)
            if (fixed) assertEquals(mapOf(SourceIntId(0) to bigIntOf(2)),
                assertNotNull(projection).attributions.single().integerConditions)
            else {
                assertNull(projection)
                assertEquals(listOf(EncoderDecline.CONDITIONS), declines)
            }
        }
    }

    @Test
    fun `transient installation cancellation should discard the selected projection`() {
        val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0)
        val source = Problem(0, 1, arrayOf(IntDomain(0, 0)), arrayOf(row),
            openIntLo = booleanArrayOf(true), openIntHi = booleanArrayOf(true))
        var interrupted = false
        val stop = ExecutionControl { interrupted.also { interrupted = false } }
        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            if (target != EncodingTarget.POLYNOMIAL) BuiltInEncoderProvider.select(factor, target)
            else Encoder(EncoderSupport.EQUIVALENT) { _, encoding ->
                encoding.polynomial(PolynomialRealFormula.Constant(true))
                interrupted = true
                null
            }
        })
        val declines = ArrayList<EncoderDecline>()

        val projection = source.integerPolynomialProjection(source, providers.prepare(source), stop,
            onDecline = declines::add)

        assertNull(projection)
        assertEquals(listOf(EncoderDecline.RESOURCE), declines)
        assertTrue(source.intBounds.isOpenUpper(0))
    }

    @Test
    fun `affine real objectives beside retained products should keep original units`() {
        val source = Problem(0, 0, emptyArray(), arrayOf(Product.real(0, 0, 1)),
            numRealVars = 2, realLower = doubleArrayOf(2.0, 0.0), realUpper = doubleArrayOf(2.0, 4.0))
        val objective = LinearObjective(constant = 7, realCoefficients = doubleArrayOf(0.0, 1.0))
        val invocation = prepareSource(SourceAttachment(source), ExecutionOperation.OPTIMIZE, objective = objective)

        val execution = assertIs<SourceExecutionResult.Quadratic>(
            SourceSetup.execute(SourceExecutionRequest(invocation)))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result.result)
        assertEquals(BigFraction.ofLong(11), optimum.incumbent.value.rational)
        assertSame(objective, invocation.sourceObjective)
        assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
    }

    @Test
    fun `maximized minimum word coefficients should normalize through exact execution`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 0)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE), constant = Long.MIN_VALUE)
        val invocation = prepareSource(
            SourceAttachment(source), ExecutionOperation.OPTIMIZE, objective = objective, maximize = true,
        )

        val execution = assertIs<SourceExecutionResult.Quadratic>(
            SourceSetup.execute(SourceExecutionRequest(invocation)))

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result.result)
        assertEquals(BigFraction.ofLong(Long.MIN_VALUE), optimum.incumbent.value.rational)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertSame(objective, invocation.sourceObjective)
    }

    @Test
    fun `numerical nonlinear integer search should honour candidate decision and instruction limits`() {
        val openBounds = doubleArrayOf(
            Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY,
        )
        val semantics = flatZincSemantics.resolve()
        val satProblem = Problem(
            0, 2, arrayOf(IntDomain(0, 0), IntDomain(0, 0)),
            arrayOf(
                Linear(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.EQ, 0),
                Linear(longArrayOf(1), intArrayOf(1), doubleArrayOf(-1.0), intArrayOf(1), LinearOp.EQ, 0),
                Product.real(0, 0, 2),
                Product.real(1, 1, 3),
                Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, 1.0), intArrayOf(2, 3), LinearOp.EQ, 13L),
            ),
            openIntLo = booleanArrayOf(false, false), openIntHi = booleanArrayOf(true, true),
            numRealVars = 4, realLower = doubleArrayOf(0.0, 0.0, 0.0, 0.0), realUpper = openBounds,
            semantics = semantics,
        )
        val branchProblem = Problem(
            0, 2, arrayOf(IntDomain(0, 0), IntDomain(0, 0)),
            arrayOf(
                Linear(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.EQ, 0),
                Linear(longArrayOf(1), intArrayOf(1), doubleArrayOf(-1.0), intArrayOf(1), LinearOp.EQ, 0),
                Product.real(0, 0, 2),
                Product.real(1, 1, 3),
                Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, 1.0), intArrayOf(2, 3), LinearOp.EQ, 6L),
            ),
            openIntLo = booleanArrayOf(false, false), openIntHi = booleanArrayOf(true, true),
            numRealVars = 4, realLower = doubleArrayOf(0.0, 0.0, 0.0, 0.0), realUpper = openBounds,
            semantics = semantics,
        )
        val satInvocation = prepareSource(SourceAttachment(satProblem))
        val branchInvocation = prepareSource(SourceAttachment(branchProblem))
        assertIs<OpenTheoryResult.Sat>(
            assertIs<SourceExecutionResult.Polynomial>(
                SourceSetup.execute(SourceExecutionRequest(satInvocation)),
            ).result.result,
        )
        assertEquals(
            TerminationReason.RepresentationDeclined,
            assertIs<OpenTheoryResult.Unknown>(
                assertIs<SourceExecutionResult.Polynomial>(
                    SourceSetup.execute(SourceExecutionRequest(branchInvocation)),
                ).result.result,
            ).reason,
        )

        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L))
        val optSat = prepareSource(SourceAttachment(satProblem), ExecutionOperation.OPTIMIZE, objective = objective)
        val optBranch = prepareSource(
            SourceAttachment(branchProblem), ExecutionOperation.OPTIMIZE, objective = objective,
        )
        for ((limit, satisfy, optimize) in listOf(
            Triple(0L, satInvocation, optSat),
            Triple(1L, branchInvocation, optBranch),
        )) {
            val cases = listOf(
                NonlinearIntegerTheoryParams(maximumCandidates = limit),
                NonlinearIntegerTheoryParams(
                    polynomial = PolynomialTheoryParams(
                        strategy = PolynomialStrategyParams(backtrack = BacktrackParams(maxDecisions = limit)),
                    ),
                ),
                NonlinearIntegerTheoryParams(
                    polynomial = PolynomialTheoryParams(
                        strategy = PolynomialStrategyParams(backtrack = BacktrackParams(maxInstructions = limit)),
                    ),
                ),
            )
            for (params in cases) {
                val satExec = assertIs<SourceExecutionResult.Polynomial>(
                    SourceSetup.execute(SourceExecutionRequest(satisfy, params)),
                )
                assertEquals(
                    TerminationReason.BudgetExhausted,
                    assertIs<OpenTheoryResult.Unknown>(satExec.result.result).reason,
                )
                val optExec = assertIs<SourceExecutionResult.Linear>(
                    SourceSetup.execute(SourceExecutionRequest(optimize, params)),
                )
                val bounded = assertIs<OpenTheoryOptimum.Bounded>(
                    assertIs<OpenTheoryExecution.Optimize>(optExec.result).result,
                )
                assertNull(bounded.value)
                assertEquals(TerminationReason.BudgetExhausted, bounded.reason)
            }
        }
    }
}
