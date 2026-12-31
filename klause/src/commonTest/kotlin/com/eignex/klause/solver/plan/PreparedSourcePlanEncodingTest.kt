package com.eignex.klause.solver.plan

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.linear.search
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBoolValue
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.pipelineRoute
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
import com.eignex.klause.theory.TheoryEncoding
import com.eignex.klause.theory.replacedEncoders
import com.eignex.klause.theory.wrappedEncoders
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.toLongExact
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedSourcePlanEncodingTest {
    // One integer column that is open above.
    private fun openColumn(vararg factors: Factor, numBoolVars: Int = 0) =
        Problem(numBoolVars, 1, arrayOf(IntDomain(0, 2)), arrayOf(*factors), openIntHi = booleanArrayOf(true))

    // Runs `install` around every built-in encoder but the polynomial ones.
    private fun arithmeticEncoders(install: (Encoder, Factor, TheoryEncoding) -> EncoderDecline?) =
        wrappedEncoders({ _, target, _ -> target != EncodingTarget.POLYNOMIAL }, { it.support }, install)

    @Test
    fun `selected complete linear encoding should override a nonlinear factor representation`() {
        for (support in listOf(EncoderSupport.DIRECT, EncoderSupport.EQUIVALENT)) {
            val product = Product.real(0, 0, 0)
            val source = realProblem(
                product,
                intDomains = arrayOf(IntDomain(0, 2)),
                realLower = doubleArrayOf(0.0),
                realUpper = doubleArrayOf(1.0),
            )
            val providers = replacedEncoders(
                { factor, target -> factor === product && target == EncodingTarget.LINEAR },
                support = support,
            ) { _, encoding ->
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

            val route = assertIs<SourceProblemRoute.OpenTheory>(source.pipelineRoute(providers))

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
            val stop = ExecutionControl(Cancellation { cancelled || charged >= limit }, WorkMeter { charged += it })
            val providers = wrappedEncoders(
                { _, target, selected -> target != EncodingTarget.POLYNOMIAL && selected.enforcesSource },
            ) { selected, view, encoding ->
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
    fun `complete linear encodings should charge each invocation and retain their private rows`() {
        val source = openColumn(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1))
        val installations = mutableMapOf<EncodingTarget, Int>()
        var charged = 0L
        val stop = ExecutionControl(accounting = WorkMeter { charged += it })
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
            val providers = arithmeticEncoders { selected, view, encoding ->
                val key = encoding.target to encoding.sourceFactorIndex
                installations[key] = (installations[key] ?: 0) + 1
                selected.install(view, encoding)
            }

            val plan = source.componentPlan(providers.prepare(source))

            assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
            assertEquals(if (sharedClause) FactorOwner.SHARED else FactorOwner.CP, plan.factorOwner(1))
            assertEquals(1, installations[EncodingTarget.LINEAR to 0])
            assertEquals(0, installations[EncodingTarget.DIFFERENCE to 0] ?: 0)
            assertEquals(if (sharedClause) 1 else 0, installations[EncodingTarget.LINEAR to 1] ?: 0)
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
            val source = openColumn(row, clause, numBoolVars = 1)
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
            val source = openColumn(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1))
            val installations = mutableMapOf<EncodingTarget, Int>()
            val providers = arithmeticEncoders { selected, view, encoding ->
                val invocation = (installations[encoding.target] ?: 0) + 1
                installations[encoding.target] = invocation
                if (encoding.target == EncodingTarget.LINEAR && invocation == 1) {
                    selected.install(view, encoding)
                    decline
                } else {
                    selected.install(view, encoding)
                }
            }

            val plan = source.componentPlan(providers.prepare(source))

            assertEquals(ProblemPipeline.EXACT_LIRA, plan.theoryPipeline)
            assertEquals(1, installations[EncodingTarget.LINEAR])
            assertEquals(1, installations[EncodingTarget.DIFFERENCE])
            assertEquals(1, assertNotNull(plan.encodedTheoryFragment(source)).numFactors)
        }
    }

    @Test
    fun `transient containing stop should not reuse an earlier completed component encoding`() {
        for (sharedClause in listOf(false, true)) {
            val row = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
            val factors = if (sharedClause) arrayOf<Factor>(row, Clause(intArrayOf(0))) else arrayOf<Factor>(row)
            val source = openColumn(*factors, numBoolVars = if (sharedClause) 1 else 0)
            var installations = 0
            val providers = arithmeticEncoders { selected, view, encoding ->
                installations++
                encoding.cancellation.charge(1000)
                selected.install(view, encoding)
            }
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
        val source = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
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
            val stop = ExecutionControl(accounting = WorkMeter { charged += it })
            val providers = wrappedEncoders(
                { _, target, selected -> target == EncodingTarget.LINEAR && selected.enforcesSource },
            ) { selected, view, encoding ->
                installations++
                encoding.cancellation.charge(1)
                selected.install(view, encoding)
            }

            val route = assertIs<SourceProblemRoute.OpenTheory>(
                source.pipelineRoute(
                    providers,
                    objective,
                    maximize,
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
}
