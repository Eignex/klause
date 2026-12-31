package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactBasisLimits
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LeafLinearEncoding
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkStep
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

// Fresh assembly supplies an independent comparison for the retained layout and solver.
internal fun leafRealFeasibility(
    problem: Problem,
    objective: LinearObjective?,
    sample: Sample,
    context: LpSolveContext = LpSolveContext.Production,
    toleranceCheck: ((Sample) -> Boolean)? = null,
    sourceEncoding: LeafLinearEncoding? = null,
): LeafRealResult {
    problem.emptyRealDomainLeaf()?.let { return it }
    val encoded = sourceEncoding
        ?: DirectLeafLinearEncoding(problem).takeIf { problem.hasDirectLinearLeafSupport() }
        ?: return LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val domains = object : RelaxationDomains {
        override fun intDomain(varId: Int): IntDomain = sample.intValue(varId).let { IntDomain(it, it) }
        override fun boolValue(varId: Int): Boolean = sample.boolValue(varId)
    }
    val relaxation = CpToLpRelaxation(problem, objective, projections = null).build(domains)
    val pricing = LpPricingOptions()
    return relaxation.solveLeaf(
        problem, objective, sample, encoded, ExecutionControl.Never, toleranceCheck, context, sink = null,
        solve = { accept ->
            solveAndCertify(
                model, context = context, pricing = pricing, floatAccept = accept,
                floatOffset = objectiveConstant.toDouble(),
                claim = if (objective == null) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                acceptFloatInfeasibility = toleranceCheck.permitsToleranceOptimum(),
            )
        },
        polish = { target ->
            retryRefusedFloatLeaf(this, problem, sample, target, ExecutionControl.Never, context, pricing, null)
        },
    )
}

// Its real columns are fixed to zero and one, which the row of near equal 5000 bit coefficients refutes.
private fun opposedWideRowProblem(): Problem {
    val scale = BIG_ONE shl 5000
    return realProblem(
        Linear.exact(intArrayOf(Term.ofRealVar(0), Term.ofRealVar(1)),
            listOf(BigFraction.ofInteger(scale + BIG_ONE), BigFraction.ofInteger(scale)),
            LinearOp.EQ, BigFraction.ZERO),
        Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(0), LinearOp.EQ, 0L),
        Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(1), LinearOp.EQ, 1L),
        realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
        realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
    )
}

class LeafRealSolverTest {
    @Test
    fun `leaf entry points should use caller funded exact scalar allowances`() {
        val problem = opposedWideRowProblem()
        val sample = Sample(booleanArrayOf(), longArrayOf())
        val context = LpSolveContext(
            refinementLimits = LpRefinementLimits(maxBits = 16384),
            exactContinuationLimits = ExactContinuationLimits(maxBits = 16384),
        )

        val fresh = leafRealFeasibility(problem, null, sample, context = context)
        val retained = LeafRealSolver(problem, null, context = context).use { it.solve(sample) }
        val cursor = LeafRealSolver(problem, null, context = context).use { owner ->
            owner.openSolve(sample).use { assertIs<WorkStep.Completed<LeafRealResult>>(it.advance()).value }
        }

        assertEquals(LpVerdict.INFEASIBLE, fresh.verdict)
        assertEquals(LpVerdict.INFEASIBLE, retained.verdict)
        assertEquals(LpVerdict.INFEASIBLE, cursor.verdict)
    }

    @Test
    fun `numerical leaves should refute a wide row beyond exact certificate limits`() {
        val problem = opposedWideRowProblem()
        val sample = Sample(booleanArrayOf(), longArrayOf())
        val limited = LpSolveContext(
            refinementLimits = LpRefinementLimits(maxBits = 4096),
            exactContinuationLimits = ExactContinuationLimits(maxBits = 4096),
            reconstructionLimits = ReconstructionLimits(maxBits = 4096),
            basisLimits = ExactBasisLimits(
                factor = RationalBasisLimits(bits = 4096),
                verification = ReconstructionLimits(maxBits = 4096),
            ),
        )
        val cases = listOf(limited to LpVerdict.INDETERMINATE, LpSolveContext.finite(true) to LpVerdict.INFEASIBLE)
        for ((context, verdict) in cases) {
            val result = leafRealFeasibility(problem, null, sample, context = context, toleranceCheck = { true })

            assertEquals(verdict, result.verdict)
        }
    }

    @Test
    fun `exact leaf requests should require exact infeasibility evidence`() {
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.GE, 4L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val veto = LpCertificationPolicy { _, _ -> false }
        val exact = LpSolveContext(certificationPolicy = veto)
        val numerical = exact.copy(numericalDeductions = true)
        val cases = listOf<Pair<LpSolveContext, ((Sample) -> Boolean)?>>(
            exact to { true },
            numerical to null,
            numerical to FiniteSourceAcceptance({ true }, permitsToleranceOptimum = false),
        )
        val sample = Sample(booleanArrayOf(), longArrayOf())

        for ((context, check) in cases) {
            assertEquals(LpVerdict.INDETERMINATE,
                leafRealFeasibility(problem, null, sample, context = context, toleranceCheck = check).verdict)
            LeafRealSolver(problem, null, context = context).use { owner ->
                assertEquals(LpVerdict.INDETERMINATE, owner.solve(sample, toleranceCheck = check).verdict)
                owner.openSolve(sample, toleranceCheck = check).use { cursor ->
                    val step = assertIs<WorkStep.Completed<LeafRealResult>>(cursor.advance())
                    assertEquals(LpVerdict.INDETERMINATE, step.value.verdict)
                }
            }
        }
    }

    @Test
    fun `numerical leaves should refute a checked float ray without exact evidence`() {
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.GE, 4L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val context = LpSolveContext(
            certificationPolicy = LpCertificationPolicy { _, _ -> false },
            numericalDeductions = true,
        )
        val sample = Sample(booleanArrayOf(), longArrayOf())
        val objectives = listOf(null, LinearObjective(realCoefficients = doubleArrayOf(1.0)))

        for (objective in objectives) {
            val fresh = leafRealFeasibility(problem, objective, sample, context = context, toleranceCheck = { true })
            assertEquals(LpVerdict.INFEASIBLE, fresh.verdict)
            LeafRealSolver(problem, objective, context = context).use { owner ->
                assertEquals(LpVerdict.INFEASIBLE, owner.solve(sample, toleranceCheck = { true }).verdict)
                owner.openSolve(sample, toleranceCheck = { true }).use { cursor ->
                    var step = cursor.advance(1L)
                    while (step is WorkStep.Paused) step = cursor.advance(1L)
                    assertEquals(LpVerdict.INFEASIBLE,
                        assertIs<WorkStep.Completed<LeafRealResult>>(step).value.verdict)
                }
            }
        }
    }

    @Test
    fun `releasing pending completion should permit fresh pins without stale coordinates`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(2.0), LinearOp.EQ, 2.0),
            intDomains = arrayOf(IntDomain(0L, 1L)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val first = Sample(booleanArrayOf(), longArrayOf(0L))
        val next = Sample(booleanArrayOf(), longArrayOf(1L))
        LeafRealSolver(problem, objective).use { owner ->
            val pending = owner.openSolve(first)
            assertIs<WorkStep.Paused>(pending.advance(shouldPause = { true }))
            assertFailsWith<IllegalStateException> { owner.solve(next) }

            owner.releaseSolvers()
            val result = owner.solve(next)

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            assertEquals(0.5, result.reals.single())
            assertEquals(BigFraction.ofDouble(0.5), result.exactReals?.single())
            assertFailsWith<IllegalStateException> { pending.advance() }
        }
    }

    @Test
    fun `leaf completion should enforce affine powers before accepting tolerance`() {
        for (exponent in listOf(0, 1)) {
            val factor = Power(
                Power.Coordinate.Real(SourceRealId(0)),
                exponent,
                Power.Coordinate.Real(SourceRealId(1)),
            )
            val problem = realProblem(factor, realLower = doubleArrayOf(2.0, 3.0), realUpper = doubleArrayOf(2.0, 3.0))
            val sample = Sample(booleanArrayOf(), longArrayOf())

            val fresh = leafRealFeasibility(problem, null, sample, toleranceCheck = { true })
            LeafRealSolver(problem, null).use { owner ->
                val retained = owner.solve(sample, toleranceCheck = { true })

                assertEquals(LpVerdict.INFEASIBLE, fresh.verdict)
                assertEquals(LpVerdict.INFEASIBLE, retained.verdict)
            }
        }
    }

    @Test
    fun `leaf completion should stay indeterminate on a nonlinear real power`() {
        val factor = Power(
            Power.Coordinate.Real(SourceRealId(0)),
            2,
            Power.Coordinate.Real(SourceRealId(1)),
        )
        val problem = realProblem(factor, realLower = doubleArrayOf(1.0, 2.0), realUpper = doubleArrayOf(1.0, 2.0))
        val sample = Sample(booleanArrayOf(), longArrayOf())

        val fresh = leafRealFeasibility(problem, null, sample, toleranceCheck = { true })
        LeafRealSolver(problem, null).use { owner ->
            val retained = owner.solve(sample, toleranceCheck = { true })

            assertEquals(LpVerdict.INDETERMINATE, fresh.verdict)
            assertEquals(LpVerdict.INDETERMINATE, retained.verdict)
        }
    }

    @Test
    fun `leaf feasibility should stay indeterminate on a continuous square`() {
        val problem = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(1.0, 2.0),
            realUpper = doubleArrayOf(1.0, 2.0),
        )
        val sample = Sample(booleanArrayOf(), longArrayOf())

        val fresh = leafRealFeasibility(problem, null, sample)
        LeafRealSolver(problem, null).use { owner ->
            val retained = owner.solve(sample, toleranceCheck = { true })

            assertEquals(LpVerdict.INDETERMINATE, fresh.verdict)
            assertEquals(LpVerdict.INDETERMINATE, retained.verdict)
        }
    }

    @Test
    fun `mixed leaf with an unrepresentable integer cost should stay indeterminate`() {
        val problem = realProblem(
            intDomains = arrayOf(IntDomain(0L, 1L)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(9007199254740993L),
            realCoefficients = doubleArrayOf(1.0),
        )
        val sample = Sample(booleanArrayOf(), longArrayOf(0L))

        LeafRealSolver(problem, objective).use { owner ->
            val result = owner.solve(sample)

            assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        }
    }

    @Test
    fun `retained solver should match fresh exact refutations on fractional rows`() {
        val problem = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(0.1), LinearOp.EQ, 0.010000000000000002),
            realLower = doubleArrayOf(0.1),
            realUpper = doubleArrayOf(0.1),
        )
        var captured: LpModel? = null
        val factory = persistentEngineFactory { request ->
            if (captured == null) captured = request.model
            request.production()
        }
        val sample = Sample(
            BooleanArray(problem.numBoolVars) { true },
            LongArray(problem.numIntVars) { problem.finiteIntDomain(it).min },
        )
        val fresh = leafRealFeasibility(problem, null, sample)

        LeafRealSolver(problem, null, context = LpSolveContext(factory)).use { owner ->
            val actual = owner.solve(sample)
            val reconstructed = solveAndCertify(assertNotNull(captured), componentSplit = false)

            assertEquals(LpVerdict.INFEASIBLE, fresh.verdict)
            assertEquals(fresh.verdict, reconstructed.verdict)
            assertEquals(fresh.verdict, actual.verdict)
            assertEquals(fresh.refutingFactors.toSet(), actual.refutingFactors.toSet())
        }
    }

    @Test
    fun `retained solver should match fresh verdicts as leaf product rows change`() {
        val problem = realProblem(
            Product.mixed(0, 0, 1),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0), intArrayOf(1), LinearOp.EQ, 6L),
            intDomains = arrayOf(IntDomain(1, 3)),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(5.0, 8.0),
        )
        for (values in listOf(listOf(1L, 3L, 2L, 1L), listOf(1L, 2L, 1L))) {
            LeafRealSolver(problem, null).use { owner ->
                for (value in values) {
                    val sample = Sample(booleanArrayOf(), longArrayOf(value))
                    val actual = owner.solve(sample)
                    val fresh = leafRealFeasibility(problem, null, sample)

                    assertEquals(fresh.verdict, actual.verdict)
                    assertEquals(if (value == 1L) LpVerdict.INFEASIBLE else LpVerdict.ATTAINED_OPTIMUM, actual.verdict)
                    if (value != 1L) {
                        assertEquals(fresh.exactReals, actual.exactReals)
                        assertEquals(listOf(BigFraction.ofLong(6L / value), BigFraction.ofLong(6L)), actual.exactReals)
                    } else {
                        assertEquals(fresh.refutingFactors.toSet(), actual.refutingFactors.toSet())
                    }
                }
            }
        }
    }

    @Test
    fun `reified siblings should not reuse a boundary witness`() {
        val problem = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        LeafRealSolver(problem, objective).use { owner ->
            for (pin in listOf(true, false, true, false)) {
                val sample = Sample(booleanArrayOf(pin), longArrayOf())
                val actual = owner.solve(sample)
                val fresh = leafRealFeasibility(problem, objective, sample)

                assertEquals(fresh.verdict, actual.verdict)
                val value = assertNotNull(actual.exactReals).single()
                if (pin) assertEquals(BigFraction.ZERO, value) else assertTrue(value > BigFraction.ZERO)
            }
        }
    }

    @Test
    fun `cancelled solve should leave the solver usable for another solve`() {
        val problem = realProblem(
            Linear(longArrayOf(1), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.EQ, 2L),
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        LeafRealSolver(problem, null).use { owner ->
            assertEquals(
                listOf(BigFraction.ofLong(2L)),
                owner.solve(Sample(booleanArrayOf(), longArrayOf(0))).exactReals,
            )
            assertEquals(
                LpVerdict.INDETERMINATE,
                owner.solve(Sample(booleanArrayOf(), longArrayOf(2)), ExecutionControl { true }).verdict,
            )
            owner.releaseSolvers()
            assertEquals(listOf(BigFraction.ONE), owner.solve(Sample(booleanArrayOf(), longArrayOf(1))).exactReals)
        }
    }
}
