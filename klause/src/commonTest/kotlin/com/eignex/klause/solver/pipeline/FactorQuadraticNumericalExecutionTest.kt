package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.openBounds
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.SourceWitnessValidator
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

class FactorQuadraticNumericalExecutionTest : RuntimeInitializedTest() {
    private val tolerance = SourceTolerance(absolute = oneOver(1_000_000))
    private val numericalSemantics = SourceSemantics(SourceFormat.IR, feasibilityTolerance = tolerance).resolve()

    private fun Problem.numerical(): Problem = withSourceSemantics(numericalSemantics)

    private fun runQuadratic(
        problem: Problem,
        objective: QuadraticObjectiveSpec,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
        engine: FiniteEngine = FiniteEngine.BACKTRACK,
        nodeBudget: NodeBudget? = null,
        callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
        validator: SourceWitnessValidator? = null,
    ): SourceExecutionResult {
        val base = SourceAttachment(problem)
        val attachment = if (validator == null) base else base.withWitnessValidator(validator)
        val invocation = SourceSetup.prepare(SourceSetupRequest(attachment, engine, objective, sense))
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)
        assertSame(problem, invocation.preparedPlan?.originalSource ?: problem)
        val request = if (nodeBudget == null) {
            SourceExecutionRequest(invocation)
        } else {
            SourceExecutionRequest(
                invocation,
                com.eignex.klause.solver.source.ExecutionOptions(),
                nodeBudget = nodeBudget,
            )
        }
        return SourceSetup.execute(request, callbacks)
    }

    private fun rationalValue(value: SourceValue): BigFraction = assertIs<SourceValue.Rational>(value).value

    private fun sampled(assignment: OpenTheoryAssignment): Sample =
        assertIs<OpenTheoryAssignment.Sampled>(assignment).sample

    @Test
    fun `quadratic objective with rational coefficients and constant should preserve exact objective evaluation`() {
        val problem = realProblem(realLower = doubleArrayOf(-2.0), realUpper = doubleArrayOf(2.0)).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.of(bigIntOf(1), bigIntOf(2)), x, x),
                QuadraticObjectiveTerm(SemanticRational.of(bigIntOf(-1), bigIntOf(2)), x),
            ),
            SemanticRational.of(bigIntOf(7), bigIntOf(4)),
        )

        val result = runQuadratic(problem, objective)
        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val witness = sampled(optimal.point)

        assertEquals(1, witness.numRealVars)
        assertTrue(abs(witness.approximateRealValue(0) - 0.5) <= 1e-3)
        assertTrue(abs(rationalValue(optimal.value).toDouble() - 1.625) <= 1e-5)
    }

    @Test
    fun `maximized real quadratic objective should report source direction optimum`() {
        val problem = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0)).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val convex = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x),
            ),
        )
        val concave = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x, x),
                QuadraticObjectiveTerm(SemanticRational.ONE, x),
            ),
        )

        val maxConvex = assertIs<SourceAnswer.Optimal>(
            runQuadratic(problem, convex, ObjectiveSense.MAXIMIZE).answer,
        )
        val maxConcave = assertIs<SourceAnswer.Optimal>(
            runQuadratic(problem, concave, ObjectiveSense.MAXIMIZE).answer,
        )

        assertTrue(abs(sampled(maxConvex.point).approximateRealValue(0) - (-1.0)) <= 1e-3)
        assertTrue(abs(rationalValue(maxConvex.value).toDouble() - 2.0) <= 1e-5)
        assertTrue(abs(sampled(maxConcave.point).approximateRealValue(0) - 0.5) <= 1e-3)
        assertTrue(abs(rationalValue(maxConcave.value).toDouble() - 0.25) <= 1e-5)
    }

    @Test
    fun `bounded integer quadratic objective should solve numerically and project original coordinates`() {
        val problem = intProblem(
            arrayOf(IntDomain(-2, 3), IntDomain(-2, 3)),
            AllDifferent(intArrayOf(0, 1)),
        ).numerical()
        val i = QuadraticVariable.Int(SourceIntId(0))
        val j = QuadraticVariable.Int(SourceIntId(1))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, i, i),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-3), i),
                QuadraticObjectiveTerm(SemanticRational.ONE, j, j),
            ),
        )

        val result = runQuadratic(problem, objective)
        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val witness = sampled(optimal.point)

        assertEquals(2, witness.numIntVars)
        assertEquals(0, witness.numRealVars)
        assertNotEquals(witness.intValue(0), witness.intValue(1))
        assertEquals(BigFraction.ofLong(-2), rationalValue(optimal.value))
    }

    @Test
    fun `mixed bounded integer and real quadratic objective should optimize numerically`() {
        val problem = realProblem(
            intDomains = arrayOf(IntDomain(0, 2)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        ).numerical()
        val i = QuadraticVariable.Int(SourceIntId(0))
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), i, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(2), i, i),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), i),
            ),
            SemanticRational.ONE,
        )

        val result = runQuadratic(problem, objective)
        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val witness = sampled(optimal.point)

        assertEquals(1, witness.numIntVars)
        assertEquals(1, witness.numRealVars)
        assertEquals(1L, witness.intValue(0))
        assertTrue(abs(witness.approximateRealValue(0) - 1.0) <= 1e-3)
        assertTrue(abs(rationalValue(optimal.value).toDouble()) <= 1e-5)
    }

    @Test
    fun `mixed open integer and real quadratic objective should optimize numerically`() {
        val bounds = IntBounds.fromModelBounds(
            lowerBounds = longArrayOf(0L),
            upperBounds = longArrayOf(0L),
            openLo = null,
            openHi = Bits(1).apply { set(0) },
        )
        val problem = Problem.of(
            numBoolVars = 0,
            intBounds = bounds,
            factors = arrayOf(realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.25)),
            numRealVars = 1,
            realLower = doubleArrayOf(-1.0),
            realUpper = doubleArrayOf(1.0),
        ).numerical()
        val i = QuadraticVariable.Int(SourceIntId(0))
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, i, i),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-3), i),
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x),
            ),
        )

        val result = runQuadratic(problem, objective)
        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val witness = sampled(optimal.point)

        assertEquals(1, witness.numIntVars)
        assertEquals(1, witness.numRealVars)
        assertTrue(witness.intValue(0) in setOf(1L, 2L))
        assertTrue(abs(witness.approximateRealValue(0) - 0.5) <= 1e-3)
        assertTrue(abs(rationalValue(optimal.value).toDouble() - (-2.25)) <= 1e-5)
    }

    @Test
    fun `boolean quadratic objective should handle squares and cross terms`() {
        val problem = intProblem(emptyArray<IntDomain>(), numBoolVars = 2).numerical()
        val b0 = QuadraticVariable.Bool(SourceBoolId(0))
        val b1 = QuadraticVariable.Bool(SourceBoolId(1))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ofLong(3), b0, b1),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), b0, b0),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), b1),
            ),
        )

        val result = runQuadratic(problem, objective)
        val optimal = assertIs<SourceAnswer.Optimal>(result.answer)
        val witness = sampled(optimal.point)

        assertEquals(2, witness.numBoolVars)
        assertEquals(0, witness.numIntVars)
        assertEquals(0, witness.numRealVars)
        assertEquals(true, witness.boolValue(0))
        assertEquals(false, witness.boolValue(1))
        assertEquals(BigFraction.ofLong(-2), rationalValue(optimal.value))
    }

    @Test
    fun `infeasible factor models with quadratic objective should report infeasible numerically`() {
        val infeasibleReal = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        ).numerical()
        val infeasibleInt = intProblem(
            arrayOf(IntDomain(0, 1)),
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 2L),
        ).numerical()
        val realSquare = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, QuadraticVariable.Real(SourceRealId(0)),
                QuadraticVariable.Real(SourceRealId(0)))),
        )
        val intSquare = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, QuadraticVariable.Int(SourceIntId(0)),
                QuadraticVariable.Int(SourceIntId(0)))),
        )

        assertEquals(SourceAnswer.Infeasible, runQuadratic(infeasibleReal, realSquare).answer)
        assertEquals(SourceAnswer.Infeasible, runQuadratic(infeasibleInt, intSquare).answer)
    }

    @Test
    fun `unbounded bilinear quadratic objective should report unbounded with original coordinates`() {
        val problem = realProblem(
            realLower = doubleArrayOf(1.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val y = QuadraticVariable.Real(SourceRealId(1))
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x, y)),
        )

        val result = runQuadratic(problem, objective, nodeBudget = NodeBudget(64))
        val unbounded = assertIs<SourceAnswer.Unbounded>(result.answer)
        val witness = sampled(unbounded.point)

        assertEquals(2, witness.numRealVars)
        assertTrue(witness.approximateRealValue(0) >= 1.0 - 1e-6)
        assertTrue(witness.approximateRealValue(1) >= -1e-6)
    }

    @Test
    fun `unbounded open integer bilinear quadratic objective should report unbounded`() {
        val problem = Problem.of(
            0,
            openBounds(2),
            arrayOf(
                Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 1L),
                Linear(longArrayOf(1), intArrayOf(1), LinearOp.GE, 0L),
            ),
        ).numerical()
        val i = QuadraticVariable.Int(SourceIntId(0))
        val j = QuadraticVariable.Int(SourceIntId(1))
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, i, j)),
        )

        val result = runQuadratic(problem, objective, ObjectiveSense.MAXIMIZE, nodeBudget = NodeBudget(64))
        val unbounded = assertIs<SourceAnswer.Unbounded>(result.answer)
        val witness = sampled(unbounded.point)

        assertEquals(2, witness.numIntVars)
        assertEquals(0, witness.numRealVars)
        assertTrue(witness.intValue(0) >= 1L)
        assertTrue(witness.intValue(1) >= 0L)
    }

    @Test
    fun `curved unbounded quadratic objective should remain bounded or undecided without exact fallback`() {
        val problem = realProblem(
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        ).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, x, x)),
        )

        val result = runQuadratic(problem, objective, ObjectiveSense.MAXIMIZE, nodeBudget = NodeBudget(6))

        assertTrue(result.answer is SourceAnswer.Incumbent || result.answer is SourceAnswer.Undecided)
        (result.answer as? SourceAnswer.Incumbent)?.let {
            assertEquals(1, sampled(it.point).numRealVars)
        }
    }

    @Test
    fun `callbacks and witness validators should receive projected original coordinates`() {
        val problem = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0)).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x),
            ),
        )
        val linearSamples = mutableListOf<Sample>()
        val quadraticSamples = mutableListOf<Sample>()
        var validatedCount = 0
        val validator = SourceWitnessValidator { assignment, _ ->
            val sample = sampled(assignment)
            assertEquals(1, sample.numRealVars)
            validatedCount++
            SourceEvidenceCheck.Checked
        }

        val result = runQuadratic(
            problem,
            objective,
            callbacks = SourceExecutionCallbacks(
                onLinearIncumbent = { linearSamples += it.sample },
                onQuadraticIncumbent = { quadraticSamples += it.incumbent.sample },
            ),
            validator = validator,
        )

        assertIs<SourceAnswer.Optimal>(result.answer)
        assertTrue(linearSamples.isNotEmpty())
        assertTrue(linearSamples.all { it.numRealVars == 1 })
        assertEquals(linearSamples.size, quadraticSamples.size)
        assertTrue(quadraticSamples.all { it.numRealVars == 1 })
        assertTrue(validatedCount > 0)
    }

    @Test
    fun `source strategy quadratic optimize should return quadratic optimum on tolerant factor model`() {
        val problem = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0)).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), x),
            ),
        )

        val execution = BacktrackSolver.source(problem).optimize(objective, FiniteEngine.BACKTRACK)

        val optimal = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(1, optimal.incumbent.sample.numRealVars)
        assertTrue(abs(optimal.incumbent.sample.approximateRealValue(0) - 0.5) <= 1e-3)
        assertTrue(abs(assertIs<BigFraction>(optimal.incumbent.value.rational).toDouble() - (-0.25)) <= 1e-5)
    }

    @Test
    fun `quadratic objective scaling should preserve original source row tolerance scales`() {
        val bounded = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(0.5), LinearOp.GE, 0.75e-6),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(0.0),
        ).numerical()
        val openBounds = IntBounds.fromModelBounds(
            lowerBounds = longArrayOf(0L),
            upperBounds = longArrayOf(0L),
            openLo = null,
            openHi = Bits(1).apply { set(0) },
        )
        val open = Problem.of(
            numBoolVars = 0,
            intBounds = openBounds,
            factors = arrayOf(realRow(intArrayOf(0), doubleArrayOf(0.5), LinearOp.GE, 0.75e-6)),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(0.0),
        ).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val i = QuadraticVariable.Int(SourceIntId(0))
        val boundedObjective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ofLong(100), x, x)),
        )
        val openObjective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ofLong(100), x, x),
                QuadraticObjectiveTerm(SemanticRational.ONE, i, i),
            ),
        )

        val boundedAnswer = assertIs<SourceAnswer.Optimal>(runQuadratic(bounded, boundedObjective).answer)
        val openAnswer = assertIs<SourceAnswer.Optimal>(runQuadratic(open, openObjective).answer)

        assertEquals(BigFraction.ZERO, rationalValue(boundedAnswer.value))
        assertEquals(BigFraction.ZERO, rationalValue(openAnswer.value))
    }

    @Test
    fun `local search on numerical quadratic objective should return checked incumbent without claiming optimal`() {
        val problem = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0)).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, x, x)),
        )

        val result = runQuadratic(
            problem,
            objective,
            engine = FiniteEngine.LOCAL_SEARCH,
            nodeBudget = NodeBudget(50),
        )

        val answer = assertIs<SourceAnswer.Incumbent>(result.answer)
        assertTrue(rationalValue(answer.value) <= BigFraction.ONE)
    }

    @Test
    fun `alns on numerical quadratic objective should find a source-checked incumbent`() {
        val problem = realProblem(realLower = doubleArrayOf(-1.0), realUpper = doubleArrayOf(1.0)).numerical()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, x, x)),
        )

        val result = runQuadratic(problem, objective, engine = FiniteEngine.ALNS, nodeBudget = NodeBudget(50))

        val answer = assertIs<SourceAnswer.Incumbent>(result.answer)
        assertTrue(rationalValue(answer.value) <= BigFraction.ONE)
    }

    @Test
    fun `alns on discrete numerical quadratic objective should find an improving incumbent`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 3), IntDomain(0, 3)), emptyArray()).numerical()
        val x0 = QuadraticVariable.Int(SourceIntId(0))
        val x1 = QuadraticVariable.Int(SourceIntId(1))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x0, x0),
                QuadraticObjectiveTerm(SemanticRational.ONE, x1, x1),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), x0, x1),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), x0),
            ),
        )

        val result = runQuadratic(problem, objective, engine = FiniteEngine.ALNS, nodeBudget = NodeBudget(100))

        val answer = assertIs<SourceAnswer.Incumbent>(result.answer)
        assertTrue(rationalValue(answer.value) <= BigFraction.ZERO)
    }

    @Test
    fun `alns on discrete numerical quadratic objective should stay deterministic and within node budget`() {
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 3), IntDomain(0, 3)), emptyArray()).numerical()
        val x0 = QuadraticVariable.Int(SourceIntId(0))
        val x1 = QuadraticVariable.Int(SourceIntId(1))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, x0, x0),
                QuadraticObjectiveTerm(SemanticRational.ONE, x1, x1),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), x0, x1),
                QuadraticObjectiveTerm(SemanticRational.ofLong(-2), x0),
            ),
        )
        val firstBudget = NodeBudget(40)
        val secondBudget = NodeBudget(40)

        val first = runQuadratic(problem, objective, engine = FiniteEngine.ALNS, nodeBudget = firstBudget)
        val second = runQuadratic(problem, objective, engine = FiniteEngine.ALNS, nodeBudget = secondBudget)

        val firstAnswer = assertIs<SourceAnswer.Incumbent>(first.answer)
        val secondAnswer = assertIs<SourceAnswer.Incumbent>(second.answer)
        assertEquals(rationalValue(firstAnswer.value), rationalValue(secondAnswer.value))
        assertEquals(firstBudget.spent, secondBudget.spent)
        assertTrue(firstBudget.spent <= 56L, "expected ALNS spend near budget 40, got ${firstBudget.spent}")
    }
}
