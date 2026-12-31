package com.eignex.klause.lp.bnb

import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.bnb.binaryKnapsackModel
import com.eignex.klause.bnb.closesExactGap
import com.eignex.klause.bnb.fallbackNodeLp
import com.eignex.klause.bnb.refutationOutcome
import com.eignex.klause.bnb.rootNode
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.lp.lp
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class BnbNodeLpCertifierTest {
    private fun infeasiblePairModel() = exactModel(
        columns = listOf(
            exactColumn(0L, 1L, integral = false),
            exactColumn(0L, integral = false),
            exactColumn(0L, integral = false),
        ),
        matrix = listOf(
            listOf(
                ExactLpEntry(0, ExactLpNumber.of(1L)),
                ExactLpEntry(1, ExactLpNumber.of(-1L)),
            ),
        ),
        rhs = longArrayOf(0L, -2L),
        objective = ExactLpObjective(
            listOf(ExactLpNumber.of(1L), ExactLpNumber.of(0L), ExactLpNumber.of(0L)),
        ),
    )

    @Test
    fun `numerical certifier caches float certificate for identical working model and duals`() {
        val model = binaryKnapsackModel()
        val solveContext = LpSolveContext.finite(true)
        val sink = SolveStatsSink("cert-test", LpRoute.NODE)
        val certifier = BnbDualBoundCertifier(
            solveContext = solveContext,
            numericalMode = true,
            sink = sink,
            objectiveConstant = 10L,
            retainCitations = false,
        )
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val root = rootNode()
            val outcome = driver.solveNodeFloat(root, null, ExecutionControl.Never, sink.lp)
            val res = assertNotNull(outcome.result)
            val workingModel = assertNotNull(driver.solver.state.ownerWorkingModel())

            val (bound, exact) = certifier.computeDualBound(
                workingModel, res, hasObjective = true, ExecutionControl.Never,
            )
            val cached = certifier.floatCertificate(workingModel, res.duals, ExecutionControl.Never)

            assertNull(exact)
            assertTrue(bound <= 3.0 + 1e-6 && bound >= 2.0 - 1e-6, "expected shifted bound in [2, 3], got $bound")
            assertNotNull(cached)
            assertSame(cached, certifier.floatCertificate(workingModel, res.duals, ExecutionControl.Never))

            certifier.clearCache()
            val recomputed = certifier.floatCertificate(workingModel, res.duals, ExecutionControl.Never)
            assertNotNull(recomputed)
            assertFalse(cached === recomputed)
        }
    }

    @Test
    fun `exact certifier produces exact lower bound with constant offset`() {
        val model = binaryKnapsackModel()
        val solveContext = LpSolveContext.finite(false)
        val sink = SolveStatsSink("cert-exact-test", LpRoute.NODE)
        val unshiftedCertifier = BnbDualBoundCertifier(
            solveContext = solveContext,
            numericalMode = false,
            sink = sink,
            objectiveConstant = 0L,
            roundExactIntegralBound = true,
        )
        val shiftedCertifier = BnbDualBoundCertifier(
            solveContext = solveContext,
            numericalMode = false,
            sink = sink,
            objectiveConstant = 5L,
            roundExactIntegralBound = true,
        )
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val root = rootNode()
            val outcome = driver.solveNodeFloat(root, null, ExecutionControl.Never, sink.lp)
            val res = assertNotNull(outcome.result)
            val workingModel = assertNotNull(driver.solver.state.ownerWorkingModel())

            val (_, baseExact) = unshiftedCertifier.computeDualBound(
                workingModel, res, hasObjective = true, ExecutionControl.Never,
            )
            val (shiftedBound, shiftedExact) = shiftedCertifier.computeDualBound(
                workingModel, res, hasObjective = true, ExecutionControl.Never,
            )

            assertNotNull(baseExact)
            assertNotNull(shiftedExact)
            assertEquals(baseExact + BigFraction.ofLong(5L), shiftedExact)
            assertEquals(shiftedExact.toDouble(), shiftedBound, 1e-6)
            assertTrue(shiftedBound <= shiftedExact.toDouble() + 1e-9)
        }
    }

    @Test
    fun `relaxedDualBound weakens lower bound by active row slack`() {
        val model = exactModel(
            columns = listOf(
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(-1L)))),
            rhs = longArrayOf(-5L),
            objective = ExactLpObjective(listOf(ExactLpNumber.of(1L), ExactLpNumber.of(0L))),
        )
        val solveContext = LpSolveContext.finite(true)
        val sink = SolveStatsSink("slack-cert-test", LpRoute.NODE)
        val certifier = BnbDualBoundCertifier(
            solveContext = solveContext,
            numericalMode = true,
            sink = sink,
            retainCitations = true,
        )
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val outcome = driver.solveNodeFloat(rootNode(), null, ExecutionControl.Never, sink.lp)
            val res = assertNotNull(outcome.result)
            val workingModel = assertNotNull(driver.solver.state.ownerWorkingModel())
            val cert = assertNotNull(certifier.floatCertificate(workingModel, res.duals, ExecutionControl.Never))

            val strict = assertNotNull(relaxedDualBound(workingModel, cert, null))
            val relaxed = assertNotNull(relaxedDualBound(workingModel, cert, doubleArrayOf(0.5)))

            assertEquals(5.0, strict, 1e-4)
            assertTrue(strict <= 5.0, "expected outward-rounded strict bound <= 5.0, got $strict")
            assertEquals(4.5, relaxed, 1e-4)
            assertTrue(relaxed <= 4.5, "expected relaxed bound <= 4.5, got $relaxed")
            assertTrue(relaxed < strict - 0.49, "expected slack to weaken bound from $strict to $relaxed")
            assertNull(relaxedDualBound(workingModel, cert, doubleArrayOf(0.5, 0.5)))
        }
    }

    @Test
    fun `checkInfeasibleRay distinguishes refuted and unwidened refuted slack infeasibility`() {
        val model = infeasiblePairModel()
        val solveContext = LpSolveContext.finite(true)
        val sink = SolveStatsSink("ray-test", LpRoute.NODE)
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val outcome = driver.solveNodeFloat(rootNode(), null, ExecutionControl.Never, sink.lp)
            assertEquals(LpFloatTermination.INFEASIBLE_CANDIDATE, outcome.termination)

            assertEquals(NodeInfeasibleCheck.REFUTED, driver.checkInfeasibleRay(ExecutionControl.Never))
            assertEquals(
                NodeInfeasibleCheck.UNWIDENED_REFUTED,
                driver.checkInfeasibleRay(ExecutionControl.Never, doubleArrayOf(1.5, 1.5)),
            )
            assertEquals(
                NodeInfeasibleCheck.REFUTED,
                driver.checkInfeasibleRay(ExecutionControl.Never, doubleArrayOf(0.25, 0.25)),
            )
        }
    }

    @Test
    fun `confirmInfeasibleRay preserves warm basis only on unwidened refuted when basis not discarded`() {
        val sink = SolveStatsSink("ray-confirm-test", LpRoute.NODE)
        val root = rootNode(bound = -10.0)
        var keptWarm = false
        val unwidened = confirmInfeasibleRay(
            infeasibleCheck = NodeInfeasibleCheck.UNWIDENED_REFUTED,
            basisDiscarded = false,
            iters = 3,
            sink = sink,
            stop = ExecutionControl.Never,
            classify = { NodeInfeasibleCheck.UNREFUTED },
            fallback = { retain ->
                keptWarm = retain
                root.fallbackNodeLp(3, null)
            },
        )
        assertIs<BnbNodeLpResult.Optimal>(unwidened)
        assertTrue(unwidened.isFallback)
        assertTrue(keptWarm)

        confirmInfeasibleRay(
            infeasibleCheck = NodeInfeasibleCheck.UNWIDENED_REFUTED,
            basisDiscarded = true,
            iters = 2,
            sink = sink,
            stop = ExecutionControl.Never,
            classify = { NodeInfeasibleCheck.UNREFUTED },
            fallback = { retain ->
                keptWarm = retain
                root.fallbackNodeLp(2, null)
            },
        )
        assertFalse(keptWarm)
    }

    @Test
    fun `solveExactNodeLp returns certified optimum and exact infeasibility`() {
        val solveContext = LpSolveContext.Production
        val sink = SolveStatsSink("exact-solve-test", LpRoute.NODE)
        val certifier = BnbDualBoundCertifier(solveContext, numericalMode = false, sink = sink)
        BnbNodeLpDriver.open(binaryKnapsackModel(), solveContext, ExecutionControl.Never).use { driver ->
            val root = rootNode()
            val result = solveExactNodeLp(
                driver = driver,
                certifier = certifier,
                node = root,
                warm = null,
                numColumns = 4,
                claim = LpClaim.ATTAINED_OPTIMUM,
                sink = sink,
                stop = ExecutionControl.Never,
                fallback = { res, iters -> root.fallbackNodeLp(iters, res?.primal) },
            )
            val opt = assertIs<BnbNodeLpResult.Optimal>(result)
            assertNotNull(opt.exactBound)
            assertTrue(opt.certifiedBound <= -7.0 + 1e-6)
        }

        BnbNodeLpDriver.open(infeasiblePairModel(), solveContext, ExecutionControl.Never).use { driver ->
            val root = rootNode()
            val result = solveExactNodeLp(
                driver = driver,
                certifier = certifier,
                node = root,
                warm = null,
                numColumns = 1,
                claim = LpClaim.FEASIBLE_COMPLETION,
                sink = sink,
                stop = ExecutionControl.Never,
                fallback = { res, iters -> root.fallbackNodeLp(iters, res?.primal) },
            )
            val inf = assertIs<BnbNodeLpResult.Infeasible>(result)
            assertTrue(inf.exactCertified)
        }
    }

    @Test
    fun `settleRootFloatLp classifies infeasible and optimal root solves`() {
        val solveContext = LpSolveContext.finite(true)
        val sink = SolveStatsSink("root-settle-test", LpRoute.ROOT)
        val certifier = BnbDualBoundCertifier(solveContext, numericalMode = true, sink = sink)

        BnbNodeLpDriver.open(infeasiblePairModel(), solveContext, ExecutionControl.Never).use { driver ->
            val outcome = driver.solveRootFloat(ExecutionControl.Never, sink.lp)
            val settled = settleRootFloatLp(driver, certifier, outcome, true, 0.0, sink, ExecutionControl.Never)
            assertEquals(RootLpSettlement.Infeasible, settled)
        }

        BnbNodeLpDriver.open(binaryKnapsackModel(), solveContext, ExecutionControl.Never).use { driver ->
            val outcome = driver.solveRootFloat(ExecutionControl.Never, sink.lp)
            val raw = assertNotNull(outcome.result)
            val settled = settleRootFloatLp(driver, certifier, outcome, true, 2.0, sink, ExecutionControl.Never)
            val opt = assertIs<RootLpSettlement.Optimal>(settled)
            assertEquals(raw.objective + 2.0, opt.result.objective, 1e-9)
        }
    }

    @Test
    fun `closesExactGap requires exact endpoints when requireExact is true`() {
        assertFalse(
            closesExactGap(10.0, null, 10.0, BigFraction.ofLong(10L), requireExact = true) { inc, bnd -> bnd >= inc },
        )
        assertTrue(
            closesExactGap(10.0, null, 10.0, null, requireExact = false) { inc, bnd -> bnd >= inc },
        )
        assertFalse(
            closesExactGap(Double.POSITIVE_INFINITY, null, 10.0, null, requireExact = false) { inc, bnd -> bnd >= inc },
        )
    }

    @Test
    fun `refutationOutcome maps nullable boolean refutation states`() {
        assertNull(false.refutationOutcome(ExecutionControl.Never))
        assertIs<BnbPropagationOutcome.Infeasible>(true.refutationOutcome(ExecutionControl.Never))
        val declined = assertIs<BnbPropagationOutcome.Indeterminate>(
            (null as Boolean?).refutationOutcome(ExecutionControl.Never),
        )
        assertEquals(TerminationReason.RepresentationDeclined, declined.reason)
        val cancelled = assertIs<BnbPropagationOutcome.Indeterminate>(
            (null as Boolean?).refutationOutcome(ExecutionControl { true }),
        )
        assertEquals(TerminationReason.Cancelled, cancelled.reason)
    }
}
