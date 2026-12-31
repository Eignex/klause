package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.generalEngineFactory
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.util.WorkStep
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LeafRealSolverNumericalOptimumTest {
    @Test
    fun `float leaf optimum should stand only when its tolerance check accepts it`() {
        // 3x = 1 with x in [0, 2], minimizing x; every exact certifier is vetoed, so only float evidence can decide.
        val problem = realProblem(
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(3.0), intArrayOf(0), LinearOp.EQ, 1L),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val vetoed = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })
        val cases = listOf<Pair<((Sample) -> Boolean)?, LpVerdict>>(
            null to LpVerdict.INDETERMINATE,
            { _: Sample -> false } to LpVerdict.INDETERMINATE,
            { _: Sample -> true } to LpVerdict.TOLERANCE_OPTIMUM,
        )
        for ((check, verdict) in cases) {
            val result = leafRealFeasibility(
                problem,
                LinearObjective(realCoefficients = doubleArrayOf(1.0)),
                Sample(booleanArrayOf(), longArrayOf()),
                context = vetoed,
                toleranceCheck = check,
            )

            assertEquals(verdict, result.verdict)
            if (verdict == LpVerdict.TOLERANCE_OPTIMUM) assertEquals(1.0 / 3.0, result.reals.single(), 1e-9)
        }
    }

    @Test
    fun `float leaf optimum should be refused when a small reduced cost spans an unbounded column`() {
        // min −9e-13·x + 1·y with x ≤ 1e18 through a row, no upper column bound on x, and fixed y = 0: the unit
        // cost on y keeps cost scaling off, so a float optimum at x = 0 prices x below even the cleanup's
        // tolerance while leaving −9e5 unreached.
        val problem = realProblem(
            Linear(
                longArrayOf(),
                intArrayOf(),
                doubleArrayOf(1.0),
                intArrayOf(0),
                LinearOp.LE,
                1_000_000_000_000_000_000L,
            ),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 0.0),
        )
        val vetoed = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })

        val result = leafRealFeasibility(
            problem,
            LinearObjective(realCoefficients = doubleArrayOf(-9e-13, 1.0)),
            Sample(booleanArrayOf(), longArrayOf()),
            context = vetoed,
            toleranceCheck = { true },
        )

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
    }

    @Test
    fun `float leaf optimum should be refused when rounding understates a row implied range`() {
        // min 1e5·y + c·w + c·x − 1e5, y + w + x ≥ 1, 1e-8·x − a − Σu − b ≤ −2e-5, w ≤ 1500: in doubles the u vanish
        // beside a and b, so the row implies x ≤ −2000 below its own lower bound; that negative range must not
        // cancel w's wrong reduced cost.
        val uCount = 100
        val numReals = 5 + uCount
        val realLower = DoubleArray(numReals)
        val realUpper = DoubleArray(numReals) { 2e-7 }
        realLower[0] = Double.NEGATIVE_INFINITY
        realUpper[0] = Double.POSITIVE_INFINITY
        realUpper[1] = 1500.0
        realUpper[2] = Double.POSITIVE_INFINITY
        realUpper[3] = 4e9
        realLower[4] = -4.2e9
        realUpper[4] = -4e9
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Linear(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, 1.0, 1.0), intArrayOf(0, 1, 2), LinearOp.GE, 1L),
                realRow(
                    IntArray(numReals - 2) { it + 2 },
                    DoubleArray(numReals - 2) { if (it == 0) 1e-8 else -1.0 },
                    LinearOp.LE,
                    -2e-5,
                ),
            ),
            numRealVars = numReals,
            realLower = realLower,
            realUpper = realUpper,
        )
        val c = 99999.99999991
        val objective = LinearObjective(
            constant = -100_000L,
            realCoefficients = DoubleArray(numReals) {
                when {
                    it == 0 -> 1e5
                    it <= 2 -> c
                    else -> 0.0
                }
            },
        )
        val vetoed = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, _ -> false })

        val result = leafRealFeasibility(
            problem,
            objective,
            Sample(booleanArrayOf(), longArrayOf()),
            context = vetoed,
            toleranceCheck = { true },
        )

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
    }

    @Test
    fun `retained tolerance retries should return matching verdicts across pinned leaves`() {
        fun row(op: LinearOp, rhs: Double) = realRow(intArrayOf(0), doubleArrayOf(1.0), op, rhs)
        val nominal = realProblem(
            row(LinearOp.GE, 1.000000075),
            row(LinearOp.LE, 0.999999925),
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val widenedProblem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            row(LinearOp.GE, 1.0),
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val widened = LeafToleranceModel(
            widenedProblem,
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            reconstruct = { it },
            witnessOnly = false,
            restoreReals = { _, reals, _ -> reals },
        )
        val acceptance = FiniteSourceAcceptance(
            accepts = { sample -> sample.intValue(0) == 1L && sample.approximateRealValue(0) in 0.999999..1.000001 },
            permitsToleranceOptimum = true,
            leafToleranceModel = { widened },
        )

        LeafRealSolver(nominal, null, context = LpSolveContext.finite(true)).use { owner ->
            val first = owner.solve(Sample(booleanArrayOf(), longArrayOf(0L)), toleranceCheck = acceptance)
            val second = owner.solve(Sample(booleanArrayOf(), longArrayOf(1L)), toleranceCheck = acceptance)
            val third = owner.solve(Sample(booleanArrayOf(), longArrayOf(0L)), toleranceCheck = acceptance)

            assertEquals(LpVerdict.INFEASIBLE, first.verdict)
            assertEquals(LpVerdict.TOLERANCE_OPTIMUM, second.verdict)
            assertEquals(1.0, second.reals.single(), 1e-6)
            assertEquals(LpVerdict.INFEASIBLE, third.verdict)
        }
    }

    @Test
    fun `refused numerical leaf optima should recover across leaf entry points`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-117.04), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val factory = generalEngineFactory(
            others = persistentEngineFactory { request ->
                val delegate = request.production()
                object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? {
                        val solved = delegate.solve(warm) ?: return null
                        val primal = solved.primal.copyOf()
                        primal[0] = 1.021410599634374e-7
                        return FloatLpResult(
                            solved.basis, solved.objective, solved.duals, primal, optimal = solved.optimal,
                        )
                    }
                }
            },
        ) { _, create ->
            val delegate = create()
            object : LpSolver by delegate {
                override fun solve(warm: Basis?): FloatLpResult? {
                    val solved = delegate.solve(warm) ?: return null
                    if (solved.primal.size <= 1) return solved
                    val primal = solved.primal.copyOf()
                    primal[0] = 1.021410599634374e-7
                    return FloatLpResult(
                        solved.basis, solved.objective, solved.duals, primal, optimal = solved.optimal,
                    )
                }
            }
        }
        val context = LpSolveContext(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = 1e-7,
        )
        val leaf = Sample(booleanArrayOf(), longArrayOf(0L))
        val accept = FiniteSourceAcceptance(
            accepts = { sample -> sample.approximateRealValue(0) <= 1e-7 },
            permitsToleranceOptimum = true,
        )
        val entryPoints = listOf<Pair<String, () -> LeafRealResult>>(
            "fresh" to { leafRealFeasibility(problem, objective, leaf, context = context, toleranceCheck = accept) },
            "retained" to {
                LeafRealSolver(problem, objective, context = context).use {
                    it.solve(leaf, toleranceCheck = accept)
                }
            },
            "opened" to {
                LeafRealSolver(problem, objective, context = context).use { owner ->
                    owner.openSolve(leaf, toleranceCheck = accept).use {
                        assertIs<WorkStep.Completed<LeafRealResult>>(it.advance()).value
                    }
                }
            },
        )

        for ((entryPoint, run) in entryPoints) {
            val result = run()

            assertEquals(LpVerdict.TOLERANCE_OPTIMUM, result.verdict, entryPoint)
            assertEquals(0.0, result.reals.single(), 1e-9, entryPoint)
        }
    }

    @Test
    fun `scaled numerical leaf optima should polish to unscaled feasibility`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-117.04), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val context = LpSolveContext(
            engineFactory = persistentEngineFactory { request ->
                val delegate = request.production()
                object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? {
                        val solved = delegate.solve(warm) ?: return null
                        val primal = solved.primal.copyOf()
                        primal[0] = 1.021410599634374e-7
                        return FloatLpResult(
                            solved.basis, solved.objective, solved.duals, primal, optimal = solved.optimal,
                        )
                    }
                }
            },
            numericalDeductions = true,
            feasibilityTolerance = 1e-7,
        )
        val leaf = Sample(booleanArrayOf(), longArrayOf(0L))
        val polishOnly = FiniteSourceAcceptance(
            accepts = { sample -> sample.approximateRealValue(0) <= 1.28e-5 },
            permitsToleranceOptimum = true,
            unscaledAccept = { sample -> sample.approximateRealValue(0) <= 1e-7 },
        )

        val result = LeafRealSolver(problem, objective, context = context).use {
            it.solve(leaf, toleranceCheck = polishOnly)
        }

        assertEquals(LpVerdict.TOLERANCE_OPTIMUM, result.verdict)
        assertEquals(0.0, result.reals.single(), 1e-9)
    }

    @Test
    fun `scaled numerical leaf optima should stand when no unscaled point exists`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-117.04), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 0.0),
            intDomains = arrayOf(IntDomain(0, 1)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val context = LpSolveContext(
            engineFactory = persistentEngineFactory { request ->
                val delegate = request.production()
                object : PersistentLpSolver by delegate {
                    override fun solve(warm: Basis?): FloatLpResult? {
                        val solved = delegate.solve(warm) ?: return null
                        val primal = solved.primal.copyOf()
                        primal[0] = 1.021410599634374e-7
                        return FloatLpResult(
                            solved.basis, solved.objective, solved.duals, primal, optimal = solved.optimal,
                        )
                    }
                }
            },
            numericalDeductions = true,
            feasibilityTolerance = 1e-7,
        )
        val leaf = Sample(booleanArrayOf(), longArrayOf(0L))
        val fallbackScaled = FiniteSourceAcceptance(
            accepts = { sample -> sample.approximateRealValue(0) <= 1.28e-5 },
            permitsToleranceOptimum = true,
            unscaledAccept = { false },
        )

        val result = LeafRealSolver(problem, objective, context = context).use {
            it.solve(leaf, toleranceCheck = fallbackScaled)
        }

        assertEquals(LpVerdict.TOLERANCE_OPTIMUM, result.verdict)
        assertEquals(1.021410599634374e-7, result.reals.single(), 1e-12)
    }

    @Test
    fun `refused leaf optima on outward rounded inequality bounds should recover inward`() {
        val tol = BigFraction.of(bigIntOf(1), bigIntOf(10_000_000))
        val upperX = BigFraction.ONE + tol
        val peakY = BigFraction.ofLong(2) + BigFraction.ofLong(3) * tol
        val rightX = BigFraction.ofLong(3)
        val rightY = BigFraction.MINUS_ONE + tol
        val chordSlope = (rightY - peakY) * (rightX - upperX).reciprocal()
        val problem = realProblem(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.LE, upperX),
            Linear.exact(
                intArrayOf(Term.ofRealVar(1), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ofLong(-2)),
                LinearOp.LE,
                tol,
            ),
            Linear.exact(
                intArrayOf(Term.ofRealVar(1), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, BigFraction.ofLong(-2)),
                LinearOp.GE,
                tol.negated(),
            ),
            Linear.exact(
                intArrayOf(Term.ofRealVar(1), Term.ofRealVar(0)),
                listOf(BigFraction.ONE, chordSlope.negated()),
                LinearOp.LE,
                peakY - chordSlope * upperX,
            ),
            realLower = doubleArrayOf(-2.0, -10.0),
            realUpper = doubleArrayOf(3.0, 10.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, -1.0))
        val accept = FiniteSourceAcceptance(
            accepts = { sample ->
                val x = BigFraction.ofDouble(sample.approximateRealValue(0)) ?: return@FiniteSourceAcceptance false
                val y = BigFraction.ofDouble(sample.approximateRealValue(1)) ?: return@FiniteSourceAcceptance false
                x <= upperX && (y - BigFraction.ofLong(2) * x).abs() <= tol
            },
            permitsToleranceOptimum = true,
        )
        val context = LpSolveContext.finite(true)
        val leaf = Sample(booleanArrayOf(), longArrayOf())

        LeafRealSolver(problem, objective, context = context).use { owner ->
            val solved = owner.solve(leaf, toleranceCheck = accept)
            val opened = owner.openSolve(leaf, toleranceCheck = accept).use { cursor ->
                var step = cursor.advance(workLimit = 1L)
                while (step is WorkStep.Paused) step = cursor.advance(workLimit = 1L)
                assertIs<WorkStep.Completed<LeafRealResult>>(step).value
            }

            for (result in listOf(solved, opened)) {
                assertEquals(LpVerdict.TOLERANCE_OPTIMUM, result.verdict)
                assertEquals(1.0, result.reals[0], 1e-6)
                assertEquals(2.0, result.reals[1], 1e-6)
            }
        }
    }

    @Test
    fun `inward leaf recovery should scale objective loss against the full source objective`() {
        val tol = BigFraction.of(bigIntOf(1), bigIntOf(10_000_000))
        val upperX = BigFraction.ONE + tol
        val problem = realProblem(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.LE, upperX),
            intDomains = arrayOf(IntDomain(1L, 1L)),
            realLower = doubleArrayOf(0.0, 1e16),
            realUpper = doubleArrayOf(10.0, 1e16),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(500L),
            constant = -9_999_999_999_999_500L,
            realCoefficients = doubleArrayOf(-1000.0, 1.0),
        )
        val accept = FiniteSourceAcceptance(
            accepts = { sample -> sample.approximateRealValue(0) <= 1.0 + 9.9e-8 },
            permitsToleranceOptimum = true,
        )
        val leaf = Sample(booleanArrayOf(), longArrayOf(1L))

        LeafRealSolver(problem, objective, context = LpSolveContext.finite(true)).use { owner ->
            val result = owner.solve(leaf, toleranceCheck = accept)

            assertEquals(LpVerdict.FEASIBLE, result.verdict)
            assertTrue(result.toleranceCompletion)
            assertEquals(1.0, result.reals[0], 1e-6)
        }
    }
}
