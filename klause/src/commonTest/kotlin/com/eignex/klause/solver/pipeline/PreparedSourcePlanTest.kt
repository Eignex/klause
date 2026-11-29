package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ContinuousProduct
import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.RealProduct
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.PropagationCapability
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncodedTheoryFactor
import com.eignex.klause.theory.Encoder
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncoderSupport
import com.eignex.klause.theory.EncodingAffineExpression
import com.eignex.klause.theory.EncodingLinearTerm
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.LinearEncodingFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.toLongExact
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedSourcePlanTest {
    @Test
    fun `preparation should reject a missing factor owner`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val plan = source.prepareExecutionPlan(preferFinite = true)

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(source, plan.execution, emptyList(), 1, 0, 0)
        }
    }

    @Test
    fun `preparation should reject duplicate primary factor owners`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val plan = source.prepareExecutionPlan(preferFinite = true)

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(source, plan.execution, plan.components + plan.factorOwner(0), 1, 0, 0)
        }
    }

    @Test
    fun `preparation should reject factor ownership outside the canonical model`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val plan = source.prepareExecutionPlan(preferFinite = true)
        val foreign = ExecutionComponentDescriptor("foreign", ComponentResponsibility.FINITE,
            listOf(1), emptyList(), emptyList())

        assertFailsWith<IllegalArgumentException> {
            PreparedSourcePlan(source, plan.execution, listOf(foreign), 1, 0, 0)
        }
    }

    @Test
    fun `operation binding should retain the canonical enforcing owner`() {
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) },
            arrayOf(AllDifferent(intArrayOf(0, 1))))
        val plan = source.prepareExecutionPlan(preferFinite = true)

        val bound = plan.withObjective(LinearObjective(intCoefficients = longArrayOf(1)))

        assertSame(plan.factorOwner(0), bound.factorOwner(0))
        assertEquals(ComponentResponsibility.FINITE, bound.factorOwner(0).responsibility)
    }

    @Test
    fun `declined open polynomial composition should keep its finite source projection`() {
        val domain = IntDomain(0, 2).excludeValue(1)
        val source = Problem(
            0,
            3,
            arrayOf(domain, IntDomain(0, 2), IntDomain(0, 1)),
            arrayOf(
                ContinuousProduct(0, 0, 1),
                AllDifferent(intArrayOf(0, 1), 0, 3),
                Linear(intArrayOf(1), intArrayOf(2), LinearOp.GE, 0),
            ),
            openIntHi = booleanArrayOf(false, false, true),
            numRealVars = 2,
            realLower = doubleArrayOf(-2.0, 2.0),
            realUpper = doubleArrayOf(2.0, 2.0),
        )

        val providers = FactorProjectionProviders(encoder = EncoderProvider { factor, target ->
            if (factor is Linear && target == EncodingTarget.POLYNOMIAL) Encoder(EncoderSupport.UNSUPPORTED)
            else BuiltInEncoderProvider.select(factor, target)
        })
        val plan = source.prepareExecutionPlan(providers)

        val ownership = assertNotNull(plan.componentPlan)
        val finite = ownership.cpProjection(source, ownership.cpSourceDomains(source)).problem
        assertEquals(PreparedPlanDecline.OPEN_POLYNOMIAL_INTEGER, plan.decline)
        val admission = plan.capabilities.admission(ExecutionStrategy.COMPLETE)
        assertFalse(admission.runnable)
        assertTrue(admission.declines.any { it.encoding?.factorIndex == 2 })
        assertEquals(
            listOf(1),
            plan.components.single {
                it.responsibility == ComponentResponsibility.FINITE
            }.factorIndices,
        )
        assertEquals(IntVariableOwner.THEORY, ownership.intOwner(2))
        assertEquals(2, finite.numIntVars)
        assertEquals(domain, finite.intDomainOrNull(0))
        assertIs<AllDifferent>(finite.factors.single())
        assertTrue(source.intBounds.isOpenUpper(2))
    }

    @Test
    fun `linear theory preference should preserve finite mixed product completion`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(1, 2)),
            arrayOf(RealProduct(0, 0, 1, 1.0, 4.0)),
            numRealVars = 2,
            realLower = doubleArrayOf(1.0, 4.0),
            realUpper = doubleArrayOf(4.0, 4.0),
        )

        val route = source.pipelineRoute(routeLinearToTheory = true)

        val finite = assertIs<SourceProblemRoute.Finite>(route)
        assertEquals(IntVariableOwner.CP, finite.componentPlan.intOwner(0))
        assertSame(source.factors[0], finite.problem.factors[0])
    }

    @Test
    fun `bound closure should precede polynomial admission beside finite globals`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 3), IntDomain(0, 3).excludeValue(1)),
            arrayOf(
                ContinuousProduct(0, 0, 0),
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
                AllDifferent(intArrayOf(0, 1), 0, 4),
            ),
            openIntHi = booleanArrayOf(true, false),
            numRealVars = 1,
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )

        val route = assertIs<SourceProblemRoute.PolynomialTheory>(source.pipelineRoute())
        val plan = route.preparedPlan
        val finite = assertNotNull(plan.polynomialModel).finite

        assertSame(source, plan.originalSource)
        assertFalse(source.intBounds.hasUpper(0))
        assertEquals(2L, finite.intBounds.upper(0))
        assertEquals(IntDomain(0, 3).excludeValue(1), finite.intDomainOrNull(1))
        assertSame(source.factors[2], finite.factors[1])
        assertEquals(
            listOf(0, 1),
            plan.components.single {
                it.responsibility == ComponentResponsibility.FINITE
            }.integerCoordinates,
        )
    }

    @Test
    fun `bounded mixed products should keep finite completion under default routing`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 2), IntDomain(0, 2).excludeValue(1)),
            arrayOf(
                RealProduct(0, 0, 1, 1.0, 1.0),
                AllDifferent(intArrayOf(0, 1), 0, 3),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(1.0, 1.0),
            realUpper = doubleArrayOf(1.0, 1.0),
        )

        val route = assertIs<SourceProblemRoute.Finite>(source.pipelineRoute())
        val result = BacktrackSolver(route.problem.bake()).solve()

        val assignment = assertIs<com.eignex.klause.solver.SolveResult.Sat>(result).assignment
        assertEquals(1L, assignment.intValue(0))
        assertEquals(0, route.preparedPlan.finiteIntegerCoordinate(0))
        assertEquals(1, route.preparedPlan.finiteIntegerCoordinate(1))
        assertEquals(FactorOwner.CP, route.componentPlan.factorOwner(1))
        assertEquals(PreparedExecutionKind.FINITE_LINEAR, route.preparedPlan.kind)
    }

    @Test
    fun `selected complete linear encoding should override a nonlinear factor representation`() {
        for (support in listOf(EncoderSupport.DIRECT, EncoderSupport.EQUIVALENT)) {
            val product = ContinuousProduct(0, 0, 0)
            val source = Problem(
                0,
                1,
                arrayOf(IntDomain(0, 2)),
                arrayOf(product),
                numRealVars = 1,
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(1.0),
            )
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    if (factor !== product || target != EncodingTarget.LINEAR) {
                        BuiltInEncoderProvider.select(factor, target)
                    } else {
                        Encoder(support) { _, encoding ->
                            encoding.linear(
                                LinearForm.Disjunction(
                                    listOf(
                                        ExactSearchRow.of(
                                            intArrayOf(Term.ofRealVar(0)),
                                            listOf(BigFraction.ONE),
                                            LinearOp.EQ,
                                            BigFraction.ZERO,
                                        ),
                                        ExactSearchRow.of(
                                            intArrayOf(Term.ofRealVar(0)),
                                            listOf(BigFraction.ONE),
                                            LinearOp.EQ,
                                            BigFraction.ONE,
                                        ),
                                    ),
                                ),
                            )
                            null
                        }
                    }
                },
            )

            val route = assertIs<SourceProblemRoute.OpenTheory>(
                source.pipelineRoute(
                    providers,
                    routePureRealToTheory = true,
                    routeLinearToTheory = true,
                ),
            )

            assertEquals(PreparedExecutionKind.FINITE_LINEAR, route.preparedPlan.kind)
            assertEquals(IntVariableOwner.CP, route.request.componentPlan.intOwner(0))
            assertEquals(FactorOwner.THEORY, route.request.componentPlan.factorOwner(0))
            assertSame(product, route.request.model.factors.single())
        }
    }

    @Test
    fun `routing should keep resource declines during encoder reinstallation after bound closure`() {
        for (interruption in listOf("none", "installer", "cancellation", "work")) {
            val source = Problem(
                0,
                2,
                arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
                arrayOf(
                    Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 2),
                    Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0),
                ),
                openIntHi = booleanArrayOf(true, true),
            )
            val objective = LinearObjective(intCoefficients = longArrayOf(1, 0), constant = 7)
            var boundsComplete = false
            var initialInstallations = 0
            var laterInstallations = 0
            var cancelled = false
            var charged = 0L
            var limit = Long.MAX_VALUE
            val stop = object : ExecutionControl() {
                override fun isCancelled(): Boolean = cancelled || charged >= limit
                override val accounting: WorkMeter get() = WorkMeter { charged += it }
            }
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    val selected = BuiltInEncoderProvider.select(factor, target)
                    if (target == EncodingTarget.POLYNOMIAL || !selected.enforcesSource) {
                        selected
                    } else {
                        Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
                            val decline = selected.install(view, encoding)
                            if (!boundsComplete) {
                                initialInstallations++
                                decline
                            } else {
                                laterInstallations++
                                when (interruption) {
                                    "installer" -> EncoderDecline.RESOURCE

                                    "cancellation" -> {
                                        cancelled = true
                                        decline
                                    }

                                    "work" -> {
                                        encoding.cancellation.charge(1_000_000)
                                        decline
                                    }

                                    else -> decline
                                }
                            }
                        }
                    }
                },
            )

            val route = source.pipelineRoute(
                providers,
                objective,
                maximize = true,
                boundCancellation = stop,
                onLpStats = {
                    assertTrue(initialInstallations > 0)
                    boundsComplete = true
                    if (interruption == "work") limit = charged + 1_000_000
                },
            )

            assertTrue(boundsComplete)
            assertTrue(laterInstallations > 0)
            val prepared = if (interruption == "none") {
                assertIs<SourceProblemRoute.OpenTheory>(route, interruption).preparedPlan.also {
                    assertEquals(IntVariableOwner.THEORY, assertNotNull(it.componentPlan).intOwner(1))
                }
            } else {
                assertIs<SourceProblemRoute.UnsupportedOpen>(route, interruption).preparedPlan.also {
                    assertEquals(PreparedPlanDecline.RESOURCE, it.decline)
                    assertNull(it.componentPlan)
                }
            }
            val bounded = assertNotNull(prepared.model)
            assertEquals(2L, bounded.intBounds.upper(0))
            assertNotNull(prepared.factorProjections).requireSource(bounded)
        }
    }

    @Test
    fun `finite ownership selection should decline when the containing stop follows bound publication`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(ExactLinear.of(
                intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.GE, BigFraction.ONE,
            )),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1), constant = 7)
        var boundsComplete = false
        var stopObserved = false
        val stop = ExecutionControl {
            if (boundsComplete) {
                stopObserved = true
                true
            } else false
        }

        val route = assertIs<SourceProblemRoute.UnsupportedOpen>(
            source.pipelineRoute(
                objective = objective,
                maximize = true,
                boundCancellation = stop,
                onLpStats = { boundsComplete = true },
            ),
        )

        assertTrue(stopObserved)
        assertEquals(PreparedPlanDecline.RESOURCE, route.preparedPlan.decline)
        assertNull(route.preparedPlan.componentPlan)
        assertSame(source, route.preparedPlan.model)
    }

    @Test
    fun `complete linear encodings should charge each invocation and retain their private rows`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
            openIntHi = booleanArrayOf(true),
        )
        val installations = mutableMapOf<EncodingTarget, Int>()
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }
        val providers = FactorProjectionProviders(
            encoder = EncoderProvider { factor, target ->
                val selected = BuiltInEncoderProvider.select(factor, target)
                if (target == EncodingTarget.POLYNOMIAL) {
                    selected
                } else {
                    Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
                        assertSame(source.factors.single(), view)
                        assertEquals(target, encoding.target)
                        assertEquals(0, encoding.sourceFactorIndex)
                        installations[target] = (installations[target] ?: 0) + 1
                        encoding.cancellation.charge(1000)
                        val decline = selected.install(view, encoding)
                        if (decline == null && target == EncodingTarget.LINEAR) {
                            val auxiliary = encoding.realAuxiliary()
                            encoding.linearFormula(
                                LinearEncodingFormula.Comparison(
                                    EncodingAffineExpression(
                                        listOf(
                                            EncodingLinearTerm.auxiliary(auxiliary, BigFraction.ONE),
                                        ),
                                    ),
                                    LinearOp.EQ,
                                    BigFraction.ZERO,
                                ),
                            )
                        }
                        decline
                    }
                }
            },
        )
        val projections = providers.prepare(source)

        for (invocation in 1..2) {
            val plan = source.componentPlan(projections, cancellation = stop)

            assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
            assertEquals(invocation, installations[EncodingTarget.LINEAR])
            assertEquals(0, installations[EncodingTarget.DIFFERENCE] ?: 0)
            assertTrue(charged >= invocation * 1000L)
            val fragment = assertNotNull(plan.encodedTheoryFragment(source))
            assertEquals(2, fragment.factors.single().linearRows.size)
            assertEquals(1, fragment.numRealVars)
            assertTrue(fragment.factors.all { assertIs<EncodedTheoryFactor>(it).attribution.sourceFactorIndex == 0 })
        }
    }

    @Test
    fun `shared clauses should keep full encodings while omitted finite factors install their selected scope`() {
        for (sharedClause in listOf(false, true)) {
            val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
            val excluded: Factor = if (sharedClause) {
                Clause(intArrayOf(0))
            } else {
                Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 1)
            }
            val source = Problem(
                1,
                2,
                arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
                arrayOf(row, excluded),
                openIntHi = booleanArrayOf(true, false),
            )
            val installations = mutableMapOf<Pair<EncodingTarget, Int>, Int>()
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    val selected = BuiltInEncoderProvider.select(factor, target)
                    if (target == EncodingTarget.POLYNOMIAL) {
                        selected
                    } else {
                        Encoder(selected.support) { view, encoding ->
                            val key = target to encoding.sourceFactorIndex
                            installations[key] = (installations[key] ?: 0) + 1
                            selected.install(view, encoding)
                        }
                    }
                },
            )

            val plan = source.componentPlan(providers.prepare(source))

            assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
            assertEquals(if (sharedClause) FactorOwner.SHARED else FactorOwner.CP, plan.factorOwner(1))
            assertEquals(if (sharedClause) 1 else 2, installations[EncodingTarget.LINEAR to 0])
            assertEquals(0, installations[EncodingTarget.DIFFERENCE to 0] ?: 0)
            assertEquals(1, installations[EncodingTarget.LINEAR to 1])
            assertEquals(0, installations[EncodingTarget.DIFFERENCE to 1] ?: 0)
            val fragment = assertNotNull(plan.encodedTheoryFragment(source))
            assertFalse(plan.factorEncoded(1))
            assertEquals(if (sharedClause) 2 else 1, fragment.numFactors)
            assertSame(row, assertIs<EncodedTheoryFactor>(fragment.factors.first()).source)
            assertEquals(
                if (sharedClause) listOf(0, 1) else listOf(0),
                fragment.factors.map {
                    assertIs<EncodedTheoryFactor>(it).attribution.sourceFactorIndex
                },
            )
        }
    }

    @Test
    fun `reused shared clause encodings should preserve private definitions and source witnesses`() {
        for (positive in listOf(false, true)) {
            val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
            val clause = Clause(intArrayOf(if (positive) 0 else 1))
            val source = Problem(
                1,
                1,
                arrayOf(IntDomain(0, 2)),
                arrayOf<Factor>(row, clause),
                openIntHi = booleanArrayOf(true),
            )
            var clauseInstallations = 0
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    val selected = BuiltInEncoderProvider.select(factor, target)
                    when {
                        factor === clause && target == EncodingTarget.LINEAR -> Encoder(EncoderSupport.UNSUPPORTED)
                        factor !== clause || target != EncodingTarget.DIFFERENCE -> selected
                        else -> Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
                            clauseInstallations++
                            val guard = encoding.guard()
                            encoding.define(guard, LinearEncodingFormula.Relation(assertNotNull(view.linearForm)))
                            encoding.linearFormula(LinearEncodingFormula.Guard(guard))
                            null
                        }
                    }
                },
            )

            val plan = source.componentPlan(providers.prepare(source))
            val fragment = assertNotNull(plan.encodedTheoryFragment(source))
            val retained = assertIs<EncodedTheoryFactor>(fragment.factors[1])
            val result = plan.search(source, emptyMap()).use {
                assertIs<ComponentResult.Consistent>(it.session.initialize())
                it.session.solve(source.numBoolVars)
            }

            assertEquals(1, clauseInstallations)
            assertSame(clause, retained.source)
            assertEquals(1, retained.attribution.linearGuards.size)
            val witness = assertIs<SearchResult.Satisfied>(result).model
            assertEquals(positive, witness.valueOf(SearchBoolValue(0)))
            assertTrue(assertNotNull(witness.valueOf(SearchExactIntValue(SourceIntId(0)))?.toLongExact()) >= 1L)
        }
    }

    @Test
    fun `incomplete full component installation should be retried for the selected scope`() {
        for (decline in listOf(EncoderDecline.UNSUPPORTED, EncoderDecline.RESOURCE)) {
            val source = Problem(
                0,
                1,
                arrayOf(IntDomain(0, 2)),
                arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
                openIntHi = booleanArrayOf(true),
            )
            val installations = mutableMapOf<EncodingTarget, Int>()
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    val selected = BuiltInEncoderProvider.select(factor, target)
                    if (target == EncodingTarget.POLYNOMIAL) {
                        selected
                    } else {
                        Encoder(selected.support) { view, encoding ->
                            val invocation = (installations[target] ?: 0) + 1
                            installations[target] = invocation
                            if (target == EncodingTarget.LINEAR && invocation == 1) {
                                selected.install(view, encoding)
                                decline
                            } else {
                                selected.install(view, encoding)
                            }
                        }
                    }
                },
            )

            val plan = source.componentPlan(providers.prepare(source))

            assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
            assertEquals(2, installations[EncodingTarget.LINEAR])
            assertEquals(1, installations[EncodingTarget.DIFFERENCE])
            assertEquals(1, assertNotNull(plan.encodedTheoryFragment(source)).numFactors)
        }
    }

    @Test
    fun `transient containing stop should not reuse an earlier completed component encoding`() {
        for (sharedClause in listOf(false, true)) {
            val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
            val factors = if (sharedClause) arrayOf<Factor>(row, Clause(intArrayOf(0))) else arrayOf<Factor>(row)
            val source = Problem(
                if (sharedClause) 1 else 0,
                1,
                arrayOf(IntDomain(0, 2)),
                factors,
                openIntHi = booleanArrayOf(true),
            )
            var installations = 0
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    val selected = BuiltInEncoderProvider.select(factor, target)
                    if (target == EncodingTarget.POLYNOMIAL) {
                        selected
                    } else {
                        Encoder(selected.support) { view, encoding ->
                            installations++
                            encoding.cancellation.charge(1000)
                            selected.install(view, encoding)
                        }
                    }
                },
            )
            val projections = providers.prepare(source)
            var completedWork = 0L
            for (limited in listOf(false, true)) {
                var charged = 0L
                var pendingStop = false
                val stopAt = if (sharedClause) completedWork else completedWork - 1
                val stop = object : ExecutionControl() {
                    override fun isCancelled(): Boolean = pendingStop.also { pendingStop = false }
                    override val accounting: WorkMeter get() = WorkMeter {
                        charged += it
                        if (limited && charged >= stopAt) pendingStop = true
                    }
                }

                val plan = source.componentPlan(projections, cancellation = stop)

                assertEquals(if (limited) factors.size * 2 else factors.size, installations)
                assertTrue(charged >= factors.size * 1000L)
                if (limited) {
                    assertEquals(ProblemPipeline.UNSUPPORTED_OPEN, plan.theoryPipeline)
                    assertEquals(EncoderDecline.RESOURCE, plan.encodingDecline)
                    assertNull(plan.encodedTheoryFragment(source))
                    assertFalse(stop())
                } else {
                    assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
                    completedWork = charged
                }
            }
        }
    }

    @Test
    fun `unchanged routing should keep completed encoder work and source objective`() {
        val source = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(
                Linear(
                    intVars = intArrayOf(),
                    intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.EQ,
                    bound = 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        for ((objective, maximize) in listOf(
            null to false,
            LinearObjective(realCoefficients = doubleArrayOf(1.0), constant = 7) to false,
            LinearObjective(realCoefficients = doubleArrayOf(1.0), constant = 7) to true,
        )) {
            var installations = 0
            var charged = 0L
            var completedWork = 0L
            var completedInstallations = 0
            val stop = object : ExecutionControl() {
                override fun isCancelled(): Boolean = false
                override val accounting: WorkMeter get() = WorkMeter { charged += it }
            }
            val providers = FactorProjectionProviders(
                encoder = EncoderProvider { factor, target ->
                    val selected = BuiltInEncoderProvider.select(factor, target)
                    if (target != EncodingTarget.LINEAR || !selected.enforcesSource) {
                        selected
                    } else {
                        Encoder(EncoderSupport.EQUIVALENT) { view, encoding ->
                            installations++
                            encoding.cancellation.charge(1)
                            selected.install(view, encoding)
                        }
                    }
                },
            )

            val route = assertIs<SourceProblemRoute.OpenTheory>(
                source.pipelineRoute(
                    providers,
                    objective,
                    maximize,
                    routePureRealToTheory = true,
                    boundCancellation = stop,
                    onLpStats = {
                        completedWork = charged
                        completedInstallations = installations
                    },
                ),
            )

            assertTrue(completedInstallations > 0)
            assertEquals(completedInstallations, installations)
            assertEquals(completedWork, charged)
            assertSame(objective, route.preparedPlan.objective)
            assertEquals(maximize, route.preparedPlan.maximize)
        }
    }

    @Test
    fun `open source preparation should keep selected deduction on its compact finite view`() {
        val open = Bits(3).also { it.set(1) }
        val row = AllDifferent(intArrayOf(0, 2), 0, 3)
        val source = Problem(
            0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(1, 0, 0),
                longArrayOf(1, 0, 2),
                open,
                open,
            ),
            factors = arrayOf(row, Linear(intArrayOf(1), intArrayOf(1), LinearOp.GE, 0)),
        )
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider { factor ->
                if (factor !== row) {
                    BuiltInPropagationProjectionProvider.select(factor)
                } else {
                    PropagationProjection(
                        PropagationCapability.INERT,
                        AssignmentCheckCapability.SOURCE_CERTIFICATION,
                        "The source relation is checked at a complete point.",
                    ) { NoPropagator }
                }
            },
        )

        val prepared = assertIs<OpenSourcePreparation.Planned>(
            source.prepareOpenSource(
                config = com.eignex.klause.presolve.PresolveConfig.NONE,
                projections = providers.prepare(source),
            ),
        )
        val view = prepared.plan.cpProjection(prepared.model, prepared.plan.cpSourceDomains(prepared.model))

        assertEquals(IntDomain(0, 2), view.problem.rootIntDomain(1))
    }

    @Test
    fun `complete admission should not require an available scorer`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = FactorProjectionProviders(scoring = ScoringProjectionProvider { null })

        val plan = source.prepareExecutionPlan(providers, preferFinite = true)

        assertTrue(plan.capabilities.admission(ExecutionStrategy.COMPLETE).runnable)
        val local = plan.capabilities.admission(ExecutionStrategy.LOCAL_SEARCH)
        assertFalse(local.runnable)
        assertEquals(ExecutionDeclineCause.HEURISTIC_PROJECTION, local.declines.single().cause)
        assertEquals(0, local.declines.single().factorIndex)
    }

    @Test
    fun `unsupported deduction should identify its source factor during admission`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
        )
        val providers = FactorProjectionProviders(propagation = PropagationProjectionProvider { null })

        val admitted = source.prepareExecutionPlan(providers, preferFinite = true).capabilities
            .admission(ExecutionStrategy.COMPLETE)

        assertFalse(admitted.runnable)
        assertEquals(ExecutionDeclineCause.FINITE_PROJECTION, admitted.declines.single().cause)
        assertEquals(0, admitted.declines.single().factorIndex)
    }

    @Test
    fun `inert clause projection should keep exact source enumeration`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0))))
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                PropagationProjection(
                    PropagationCapability.INERT,
                    AssignmentCheckCapability.SOURCE_CERTIFICATION,
                    "The original clause is checked at a complete point.",
                ) { NoPropagator }
            },
        )
        val plan = source.prepareExecutionPlan(providers, preferFinite = true)
        val ownership = assertNotNull(plan.componentPlan)

        val view = ownership.cpProjection(source, emptyMap()).problem
        val witnesses = BacktrackSolver(view).enumerate().toList()

        assertTrue(plan.capabilities.admission(ExecutionStrategy.COMPLETE).runnable)
        assertEquals(FactorOwner.CP, ownership.factorOwner(0))
        assertEquals(listOf(true), witnesses.map { it.boolValue(0) })
    }

    @Test
    fun `objective and conditioned plans should keep selected finite deduction`() {
        val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(
                row,
                Linear(
                    intVars = intArrayOf(),
                    intCoeffs = doubleArrayOf(),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.EQ,
                    bound = 1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider { factor ->
                if (factor !== row) {
                    BuiltInPropagationProjectionProvider.select(factor)
                } else {
                    PropagationProjection(
                        PropagationCapability.INERT,
                        AssignmentCheckCapability.SOURCE_CERTIFICATION,
                        "The source row is checked at a complete point.",
                    ) { NoPropagator }
                }
            },
        )
        val sourcePlan = source.prepareExecutionPlan(providers, preferFinite = true)

        val objective = sourcePlan.withObjective(LinearObjective(intCoefficients = longArrayOf(1)))
        val conditioned = assertNotNull(objective.prepareConditionedLinearQuery())
        val view = assertNotNull(conditioned.componentPlan).cpProjection(source, mapOf(0 to IntDomain(0, 2)))

        assertSame(sourcePlan.factorProjections, objective.factorProjections)
        assertSame(sourcePlan.factorProjections, conditioned.factorProjections)
        assertEquals(IntDomain(0, 2), view.problem.rootIntDomain(0))
    }

    @Test
    fun `polynomial finite views should select by original factor identity`() {
        val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(ContinuousProduct(0, 0, 1), row),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(2.0, 4.0),
        )
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider { factor ->
                if (factor !== row) {
                    BuiltInPropagationProjectionProvider.select(factor)
                } else {
                    PropagationProjection(
                        PropagationCapability.INERT,
                        AssignmentCheckCapability.SOURCE_CERTIFICATION,
                        "The finite source row is checked at a complete point.",
                    ) { NoPropagator }
                }
            },
        )

        val plan = source.prepareExecutionPlan(providers)
        val finite = assertNotNull(plan.polynomialModel).finite.bake(assertNotNull(plan.finiteFactorProjections))

        assertEquals(PreparedExecutionKind.POLYNOMIAL, plan.kind)
        assertEquals(IntDomain(0, 2), finite.rootIntDomain(0))
        assertEquals(setOf(1L, 2L), BacktrackSolver(finite).enumerate().map { it.intValue(0) }.toSet())
    }

    @Test
    fun `polynomial decomposition should keep original factor indices and integer embedding`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            arrayOf(
                ContinuousProduct(0, 0, 2),
                AllDifferent(intArrayOf(0, 1), 0, 3),
                RealProduct(1, 0, 1, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
            ),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, Double.NEGATIVE_INFINITY, 2.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, 2.0),
        )

        val route = assertIs<SourceProblemRoute.PolynomialTheory>(source.pipelineRoute())
        val plan = route.preparedPlan

        assertSame(source, plan.originalSource)
        assertSame(plan, route.request.preparedPlan)
        assertEquals(
            listOf(1),
            plan.components.single {
                it.responsibility == ComponentResponsibility.FINITE
            }.factorIndices,
        )
        assertEquals(
            listOf(0, 2),
            plan.components.single {
                it.responsibility == ComponentResponsibility.COMPLETION
            }.factorIndices,
        )
        assertEquals(4, plan.polynomialIntegerCoordinate(1))
        assertEquals(
            listOf(0, 1),
            plan.components.single {
                it.responsibility == ComponentResponsibility.FINITE
            }.integerCoordinates,
        )
        assertSame(source.factors[1], assertNotNull(plan.polynomialModel).finite.factors.single())
    }

    @Test
    fun `polynomial snapshots should keep declaration identities separate from auxiliary coordinates`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Real) (declare-const b Bool) (assert (= (* (ite b x 1) x) 2))",
        )
        val source = PolynomialRealProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.sourceRealCount,
            parsed.sourceBoolCount,
            parsed.realVarNames,
            parsed.boolVarNames,
        )

        val request = source.pipelineRequest()
        val plan = request.preparedPlan

        assertSame(source, plan.originalSource)
        assertTrue(assertNotNull(plan.model).numRealVars > plan.sourceRealCount)
        assertEquals(0, plan.realCoordinate(source.realVarNames.getValue("x")))
        assertEquals(0, plan.booleanCoordinate(source.boolVarNames.getValue("b")))
        assertFailsWith<IllegalArgumentException> { plan.realCoordinate(plan.sourceRealCount) }
    }

    @Test
    fun `conditioned linear preparation should preserve finite owners beside exact real completion`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            arrayOf(
                AllDifferent(intArrayOf(0, 1), 0, 3),
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val initial = source.prepareExecutionPlan(preferFinite = true)

        val prepared = assertNotNull(initial.prepareConditionedLinearQuery())
        val ownership = assertNotNull(prepared.componentPlan)

        assertSame(source, prepared.originalSource)
        assertEquals(IntVariableOwner.CP, ownership.intOwner(0))
        assertEquals(FactorOwner.CP, ownership.factorOwner(0))
        assertEquals(FactorOwner.THEORY, ownership.factorOwner(1))
        assertEquals(ProblemPipeline.EXACT_LIRA, ownership.theoryPipeline)
    }

    @Test
    fun `nonlinear source declarations should keep interleaved exact numeric coordinates`() {
        val source = assertIs<NonlinearIntegerProblem>((
            SmtLib.parse(
                "(declare-const x Int) (declare-const r Real) (declare-const z Int) (assert (= (* x z) r))",
            )).source.originalSource)

        val plan = source.prepareExecutionPlan()

        assertSame(source, plan.originalSource)
        assertEquals(PreparedExecutionKind.NONLINEAR_INTEGER, plan.kind)
        kotlin.test.assertNull(plan.model)
        assertEquals(0, plan.integerCoordinate(0))
        assertEquals(2, plan.integerCoordinate(1))
        assertEquals(1, plan.realCoordinate(0))
        kotlin.test.assertNull(plan.finiteIntegerCoordinate(1))
    }
}
