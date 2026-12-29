package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IncrementalLiraCoreCompleteCheckTest {
    @Test
    fun `repeated missing bound side rejections should back off partial strict margin bound escalations`() {
        var injectRejection = true
        var spentWork = 0L
        var workLimit = Long.MAX_VALUE
        val stop = ExecutionControl(Cancellation { spentWork >= workLimit })
        val context = LpSolveContext(
            engineFactory = TrackingLpFactory { solver, allowance ->
                solver.resolveBounds(allowance)?.let { res ->
                    if (!injectRejection) {
                        res
                    } else {
                        FloatLpResult(
                            basis = Basis(IntArray(0), emptyArray()),
                            objective = 0.0,
                            duals = DoubleArray(res.duals.size) { 1.0 },
                            primal = DoubleArray(res.primal.size),
                            optimal = true,
                            exactState = res.exactState,
                        )
                    }
                }
            },
        )
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
            cancellation = stop,
            certificationObserver = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (cost is LpCertifierCost.Metered) spentWork += cost.work
                }

                override fun observeExactInput(accepted: Boolean) = Unit
                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
                override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                    spentWork += metrics.work
                }

                override fun observeContinuation(metrics: ExactContinuationMetrics) {
                    spentWork += metrics.work
                }
            },
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val checks = 24
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(checks + 4))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.GE,
                        BigFraction.ONE,
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            // Calibrate one rejected bound escalation, then cap the logical allowance well below unbacked-off work.
            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = true, requirePositiveMargin = true, stop = stop),
            )
            val oneRejectionWork = spentWork
            assertTrue(oneRejectionWork > 0L)
            spentWork = 0L
            workLimit = oneRejectionWork * 14L

            for (step in 1..checks) {
                val lit = Lit.make(step, true)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lit)))
                assertTrue(core.atLevel(session.decisionLevel))
                core.enqueueAssertion(
                    assertNotNull(
                        core.normalizeRelation(
                            listOf(realTerm(z, 1)),
                            LinearOp.LE,
                            BigFraction.ofLong((checks + 2 - step).toLong()),
                            false,
                        ),
                    ),
                    SearchAtomPremise.Asserted(SearchDecision.Bool(lit)),
                    session.decisionLevel,
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(
                        session,
                        partialConflictOnly = true,
                        requirePositiveMargin = true,
                        stop = stop,
                    ),
                )
            }

            session.popTo(0)
            core.retract(0)
            injectRejection = false
            val litA = Lit.make(checks + 1, true)
            val litB = Lit.make(checks + 2, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litA)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litA)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litB)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ONE, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litB)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true, stop = stop),
            )
            assertEquals(
                setOf(Lit.make(checks + 1, false), Lit.make(checks + 2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `complete check should recover interior point while backed off`() {
        var injectRejection = true
        val context = LpSolveContext(
            engineFactory = TrackingLpFactory { solver, allowance ->
                solver.resolveBounds(allowance)?.let { res ->
                    if (!injectRejection) {
                        res
                    } else {
                        FloatLpResult(
                            basis = Basis(IntArray(0), emptyArray()),
                            objective = 0.0,
                            duals = DoubleArray(res.duals.size) { 1.0 },
                            primal = DoubleArray(res.primal.size),
                            optimal = true,
                            exactState = res.exactState,
                        )
                    }
                }
            },
        )
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val warmup = STRICT_MARGIN_BOUND_BACKOFF_THRESHOLD + 2
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(warmup + 2))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.GE,
                        BigFraction.ONE,
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            for (step in 1..warmup) {
                val lit = Lit.make(step, true)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lit)))
                assertTrue(core.atLevel(session.decisionLevel))
                core.enqueueAssertion(
                    assertNotNull(
                        core.normalizeRelation(
                            listOf(realTerm(z, 1)),
                            LinearOp.LE,
                            BigFraction.ofLong((warmup + 2 - step).toLong()),
                            false,
                        ),
                    ),
                    SearchAtomPremise.Asserted(SearchDecision.Bool(lit)),
                    session.decisionLevel,
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(session, partialConflictOnly = true, requirePositiveMargin = true),
                )
            }

            session.popTo(0)
            core.retract(0)
            injectRejection = false
            val litC = Lit.make(warmup + 1, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litC)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ZERO, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litC)),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litC)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true),
            )
            val wVal = solved.primal[core.realColumn(w)]
            assertTrue(solved.marginSatisfied && wVal > BigFraction.ZERO && wVal < BigFraction.ONE)
        }
    }

    @Test
    fun `complete check should finish within logical work allowance without repeating rejected bound escalation`() {
        var injectRejection = true
        var spentWork = 0L
        var workLimit = Long.MAX_VALUE
        val stop = ExecutionControl(Cancellation { spentWork >= workLimit })
        val context = LpSolveContext(
            engineFactory = TrackingLpFactory { solver, allowance ->
                solver.resolveBounds(allowance)?.let { res ->
                    if (!injectRejection) {
                        res
                    } else {
                        FloatLpResult(
                            basis = Basis(IntArray(0), emptyArray()),
                            objective = 0.0,
                            duals = DoubleArray(res.duals.size) { 1.0 },
                            primal = DoubleArray(res.primal.size) { if (it == 0) 0.0 else Double.NaN },
                            optimal = true,
                            exactState = res.exactState,
                        )
                    }
                }
            },
            refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
        )
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            effort = { LpEffortProfile(continuation = ExactContinuationLimits(maxRows = 0, maxColumns = 0)) },
            solveContext = context,
            cancellation = stop,
            certificationObserver = object : LpCertificationObserver {
                override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                    if (cost is LpCertifierCost.Metered) spentWork += cost.work
                }

                override fun observeExactInput(accepted: Boolean) = Unit
                override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit
                override fun observeBasisVerification(metrics: ExactBasisMetrics) {
                    spentWork += metrics.work
                }

                override fun observeContinuation(metrics: ExactContinuationMetrics) {
                    spentWork += metrics.work
                }
            },
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.Leading, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val checks = 16
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(checks + 4))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.GE,
                        BigFraction.ONE,
                        true,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(Lit.make(0, true))),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true, stop = stop),
            )
            val oneCompleteWork = spentWork
            assertTrue(oneCompleteWork > 0L)
            spentWork = 0L
            workLimit = oneCompleteWork * 12L

            for (step in 1..checks) {
                val lit = Lit.make(step, true)
                assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lit)))
                assertTrue(core.atLevel(session.decisionLevel))
                core.enqueueAssertion(
                    assertNotNull(
                        core.normalizeRelation(
                            listOf(realTerm(z, 1)),
                            LinearOp.LE,
                            BigFraction.ofLong((checks + 2 - step).toLong()),
                            false,
                        ),
                    ),
                    SearchAtomPremise.Asserted(SearchDecision.Bool(lit)),
                    session.decisionLevel,
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(
                        session,
                        partialConflictOnly = false,
                        requirePositiveMargin = true,
                        stop = stop,
                    ),
                )
            }

            session.popTo(0)
            core.retract(0)
            injectRejection = false
            val litA = Lit.make(checks + 1, true)
            val litB = Lit.make(checks + 2, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litA)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, false)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litA)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litB)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(core.normalizeRelation(listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ONE, true)),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litB)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = true, stop = stop),
            )
            assertEquals(
                setOf(Lit.make(checks + 1, false), Lit.make(checks + 2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    @Test
    fun `partial relaxation should defer uncertified conflict to a complete exact check`() {
        val factory = persistentEngineFactory { request ->
            val delegate = RevisedSimplex(request.model, request.cancellation, pricing = request.pricing)
            object : PersistentLpSolver by delegate {
                override val infeasibleRay: DoubleArray? get() = null
                override val infeasibleBasis: Basis? get() = null
                override fun solve(warm: Basis?): FloatLpResult? = null
                override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? = null
                override fun continuationBasis(model: LpModel): Basis? =
                    if (model.m == 3 && model.n == 3) {
                        Basis(
                            intArrayOf(3, 4, 5),
                            arrayOf(
                                VarStatus.FREE,
                                VarStatus.FREE,
                                VarStatus.FREE,
                                VarStatus.BASIC,
                                VarStatus.BASIC,
                                VarStatus.BASIC,
                            ),
                        )
                    } else {
                        delegate.continuationBasis(model)
                    }
            }
        }
        val context = LpSolveContext(engineFactory = factory)
        val lp = LpPropagator(
            policy = object : LpSearchPolicy {
                override val eagerAssertionScopes: Boolean get() = false
            },
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, marginPosition = MarginPosition.None, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val session = SearchSession(listOf(core.lp), atoms = SearchAtomRegistry(3))
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertTrue(core.install())

            val litA = Lit.make(0, true)
            val litB = Lit.make(1, true)
            val litC = Lit.make(2, true)
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litA)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 1)),
                        LinearOp.LE,
                        BigFraction.ONE,
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litA)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litB)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(y, 1), realTerm(z, 1)),
                        LinearOp.LE,
                        BigFraction.ONE,
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litB)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(litC)))
            assertTrue(core.atLevel(session.decisionLevel))
            core.enqueueAssertion(
                assertNotNull(
                    core.normalizeRelation(
                        listOf(realTerm(x, 1), realTerm(y, 2), realTerm(z, 1)),
                        LinearOp.GE,
                        BigFraction.ofLong(3),
                        false,
                    ),
                ),
                SearchAtomPremise.Asserted(SearchDecision.Bool(litC)),
                session.decisionLevel,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = true, requirePositiveMargin = false),
            )

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, requirePositiveMargin = false),
            )
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }
}
