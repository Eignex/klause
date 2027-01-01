package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpEffortProfile
import com.eignex.klause.lp.bounding.LpPropagator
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
import com.eignex.klause.lp.engine.TrackingLpFactory
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.realTerm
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
        assertRejectionsBackOff(
            partial = true,
            checks = 24,
            affordable = 14L,
            rejectedPrimal = { 0.0 },
            refinementLimits = null,
            effort = LpEffortProfile(),
        )
    }

    @Test
    fun `complete check should recover interior point while backed off`() {
        val factory = RejectingFactory { 0.0 }
        val context = LpSolveContext(
            engineFactory = factory.factory,
        )
        val lp = LpPropagator(
            policy = DeferredAssertions,
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val warmup = STRICT_MARGIN_BOUND_BACKOFF_THRESHOLD + 2
            val session = core.startSession(warmup + 2)

            core.decide(session, Lit.make(0, true))
            core.assertRelation(session, Lit.make(0, true), listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE)
            core.assertRelation(
                session,
                Lit.make(0, true),
                listOf(realTerm(x, 1), realTerm(y, 1)),
                LinearOp.GE,
                BigFraction.ONE,
                strict = true,
            )
            for (step in 1..warmup) {
                val lit = Lit.make(step, true)
                core.decide(session, lit)
                core.assertRelation(
                    session,
                    lit,
                    listOf(realTerm(z, 1)),
                    LinearOp.LE,
                    BigFraction.ofLong((warmup + 2 - step).toLong()),
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(session, partialConflictOnly = true),
                )
            }

            session.popTo(0)
            core.retract(0)
            factory.rejecting = false
            val litC = Lit.make(warmup + 1, true)
            core.decide(session, litC)
            core.assertRelation(session, litC, listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ZERO, strict = true)
            core.assertRelation(session, litC, listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE, strict = true)
            assertIs<ComponentResult.Consistent>(core.flushPending(session))
            val solved = assertIs<RelaxationSolveOutcome.Feasible>(
                core.solveRelaxation(session, partialConflictOnly = false),
            )
            val wVal = solved.primal[core.realColumn(w)]
            assertTrue(solved.marginSatisfied && wVal > BigFraction.ZERO && wVal < BigFraction.ONE)
        }
    }

    @Test
    fun `complete check should finish within logical work allowance without repeating rejected bound escalation`() {
        assertRejectionsBackOff(
            partial = false,
            checks = 16,
            affordable = 12L,
            rejectedPrimal = { if (it == 0) 0.0 else Double.NaN },
            refinementLimits = LpRefinementLimits(maxRounds = 0, maxCoordinates = 0),
            effort = LpEffortProfile(continuation = ExactContinuationLimits(maxRows = 0, maxColumns = 0)),
        )
    }

    // Calibrates one rejected bound escalation, then allows `affordable` of them for more checks than that.
    @Suppress("LongParameterList")
    private fun assertRejectionsBackOff(
        partial: Boolean,
        checks: Int,
        affordable: Long,
        rejectedPrimal: (Int) -> Double,
        refinementLimits: LpRefinementLimits?,
        effort: LpEffortProfile,
    ) {
        val factory = RejectingFactory(rejectedPrimal)
        var spentWork = 0L
        var workLimit = Long.MAX_VALUE
        val stop = ExecutionControl(Cancellation { spentWork >= workLimit })
        val context = LpSolveContext(
            engineFactory = factory.factory,
            refinementLimits = refinementLimits,
        )
        val lp = LpPropagator(
            policy = DeferredAssertions,
            effort = { effort },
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
        IncrementalLiraCore(lp = lp, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val w = core.addRealVariable()
            val session = core.startSession(checks + 4)

            core.decide(session, Lit.make(0, true))
            core.assertRelation(session, Lit.make(0, true), listOf(realTerm(x, 1)), LinearOp.GE, BigFraction.ONE)
            core.assertRelation(
                session,
                Lit.make(0, true),
                listOf(realTerm(x, 1), realTerm(y, 1)),
                LinearOp.GE,
                BigFraction.ONE,
                strict = true,
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = partial, stop = stop),
            )
            val oneRejectionWork = spentWork
            assertTrue(oneRejectionWork > 0L)
            spentWork = 0L
            workLimit = oneRejectionWork * affordable

            for (step in 1..checks) {
                val lit = Lit.make(step, true)
                core.decide(session, lit)
                core.assertRelation(
                    session,
                    lit,
                    listOf(realTerm(z, 1)),
                    LinearOp.LE,
                    BigFraction.ofLong((checks + 2 - step).toLong()),
                )
                assertIs<ComponentResult.Consistent>(core.flushPending(session))
                assertIs<RelaxationSolveOutcome.Indeterminate>(
                    core.solveRelaxation(
                        session,
                        partialConflictOnly = partial,
                        stop = stop,
                    ),
                )
            }

            session.popTo(0)
            core.retract(0)
            factory.rejecting = false
            val litA = Lit.make(checks + 1, true)
            val litB = Lit.make(checks + 2, true)
            core.decide(session, litA)
            core.assertRelation(session, litA, listOf(realTerm(w, 1)), LinearOp.LE, BigFraction.ONE)
            core.decide(session, litB)
            core.assertRelation(session, litB, listOf(realTerm(w, 1)), LinearOp.GE, BigFraction.ONE, strict = true)
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false, stop = stop),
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
                    if (model.m == 3 && model.n == 4) {
                        Basis(
                            intArrayOf(4, 5, 6),
                            arrayOf(
                                VarStatus.AT_LOWER,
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
            policy = DeferredAssertions,
            solveContext = context,
        )
        IncrementalLiraCore(lp = lp, solveContext = { context }).use { core ->
            val x = core.addRealVariable()
            val y = core.addRealVariable()
            val z = core.addRealVariable()
            val session = core.startSession(3)

            val litA = Lit.make(0, true)
            val litB = Lit.make(1, true)
            val litC = Lit.make(2, true)
            core.decide(session, litA)
            core.assertRelation(session, litA, listOf(realTerm(x, 1), realTerm(y, 1)), LinearOp.LE, BigFraction.ONE)
            core.decide(session, litB)
            core.assertRelation(session, litB, listOf(realTerm(y, 1), realTerm(z, 1)), LinearOp.LE, BigFraction.ONE)
            core.decide(session, litC)
            core.assertRelation(
                session,
                litC,
                listOf(realTerm(x, 1), realTerm(y, 2), realTerm(z, 1)),
                LinearOp.GE,
                BigFraction.ofLong(3),
            )
            assertIs<ComponentResult.Consistent>(core.flushPending(session))

            assertIs<RelaxationSolveOutcome.Indeterminate>(
                core.solveRelaxation(session, partialConflictOnly = true),
            )

            val conflict = assertIs<RelaxationSolveOutcome.Conflict>(
                core.solveRelaxation(session, partialConflictOnly = false),
            )
            assertEquals(
                setOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false)),
                assertNotNull(conflict.explanation).literals.toSet(),
            )
        }
    }

    // Answers every resolve with an optimum that no exact check accepts while `rejecting`.
    private class RejectingFactory(private val rejectedPrimal: (Int) -> Double) {
        var rejecting = true
        val factory = TrackingLpFactory { solver, allowance ->
            solver.resolveBounds(allowance)?.let { res ->
                if (!rejecting) {
                    res
                } else {
                    FloatLpResult(
                        basis = Basis(IntArray(0), emptyArray()),
                        objective = 0.0,
                        duals = DoubleArray(res.duals.size) { 1.0 },
                        primal = DoubleArray(res.primal.size, rejectedPrimal),
                        optimal = true,
                        exactState = res.exactState,
                    )
                }
            }
        }
    }
}
