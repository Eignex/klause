package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.asSampleLift
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RealLinearEliminationTest {

    @Test
    fun `free singleton real column in equality is eliminated and reconstructed with objective offset`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.EQ, 6.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(3.0, 1.0))

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertEquals(0, prepared.problem.factors.size)
        val reducedObj = assertNotNull(prepared.objective)
        assertEquals(0.0, reducedObj.realCoefficientValues[0])
        assertEquals(-5.0, reducedObj.realCoefficientValues[1])
        assertEquals(BigFraction.ofLong(18L), prepared.mapping.objectiveAdjustment.offset)

        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = LongArray(0),
            reals = doubleArrayOf(0.0, 2.5),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofDouble(2.5)!!),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertEquals(1.0, lifted.reals[0], 1e-12)
        assertEquals(2.5, lifted.reals[1], 1e-12)
        assertEquals(BigFraction.ONE, assertNotNull(lifted.exactReals)[0])
        assertEquals(
            objective.evaluate(lifted),
            reducedObj.evaluate(reducedSample) + prepared.mapping.objectiveAdjustment.offset.toDouble(),
            1e-12,
        )
    }

    @Test
    fun `bounded slack real column in equality folds into inequality and clamps on reconstruction`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), LinearOp.EQ, 5.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), LinearOp.LE, 4.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertEquals(2, prepared.problem.factors.size)
        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = LongArray(0),
            reals = doubleArrayOf(0.0, 2.0, 3.0 + 1e-7),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofLong(2L), BigFraction.ofDouble(3.0 + 1e-7)!!),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertTrue(lifted.reals[0] >= 0.0)
        assertTrue(abs(lifted.reals[0] + lifted.reals[1] + lifted.reals[2] - 5.0) <= 1e-6)
    }

    @Test
    fun `doubleton real equality transfers bounds onto partner and substitutes out of other rows`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), LinearOp.EQ, 4.0),
            realRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), LinearOp.LE, 3.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.LE, 8.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(1.0, 10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertEquals(2, prepared.problem.factors.size)
        assertTrue(prepared.problem.realLower[1] >= 2.0 - 1e-12)
        assertTrue(prepared.problem.realUpper[1] <= 4.0 + 1e-12)

        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = LongArray(0),
            reals = doubleArrayOf(0.0, 3.0, 2.5),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofLong(3L), BigFraction.ofDouble(2.5)!!),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertEquals(0.5, lifted.reals[0], 1e-12)
        assertEquals(4.0, 2.0 * lifted.reals[0] + lifted.reals[1], 1e-12)
        assertTrue(lifted.reals[0] + lifted.reals[2] <= 3.0 + 1e-12)
    }

    @Test
    fun `implied free real column in multi-term equality substitutes within fill-in cap`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), LinearOp.EQ, 10.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 6.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(20.0, 3.0, 3.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertEquals(2, prepared.problem.factors.size)
        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = LongArray(0),
            reals = doubleArrayOf(0.0, 2.0, 2.0),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofLong(2L), BigFraction.ofLong(2L)),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertEquals(6.0, lifted.reals[0], 1e-12)
        assertEquals(10.0, lifted.reals[0] + lifted.reals[1] + lifted.reals[2], 1e-12)
        assertTrue(lifted.reals[0] - lifted.reals[1] <= 6.0 + 1e-12)
    }

    @Test
    fun `one-sided real singleton inequality with open relaxing side is projected and reconstructed`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(2.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertEquals(0, prepared.problem.factors.size)
        val liftedHigh = prepared.mapping.reconstructFrom(
            prepared.problem,
            Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0, 1.0)),
        )
        assertEquals(2.0, liftedHigh.reals[0], 1e-12)
        assertTrue(liftedHigh.reals[0] + liftedHigh.reals[1] <= 5.0 + 1e-12)

        val liftedTight = prepared.mapping.reconstructFrom(
            prepared.problem,
            Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0, 4.0)),
        )
        assertEquals(1.0, liftedTight.reals[0], 1e-12)
        assertTrue(liftedTight.reals[0] + liftedTight.reals[1] <= 5.0 + 1e-12)
    }

    @Test
    fun `recession ray lifting clamps projected real singleton moving into its finite bound`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(0.5, 1.0), LinearOp.GE, 0.5),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(mpsSemantics.resolve())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 0.0))

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertTrue(prepared.changed)
        assertEquals(0, prepared.problem.factors.size)
        val liftedDir = assertNotNull(
            prepared.rebuild.liftDirection(
                listOf(BigFraction.ONE, BigFraction.ZERO),
                numSourceReals = 2,
            )?.first,
        )
        assertEquals(listOf(BigFraction.ONE, BigFraction.ZERO), liftedDir)
    }

    @Test
    fun `exact mode leaves real equalities untouched`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), LinearOp.EQ, 6.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 10.0),
        )

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine,+singleton-column").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.changed)
        assertEquals(1, prepared.problem.factors.size)
    }

    @Test
    fun `pure real continuous model marks discrete-only passes ineligible`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        assertFalse(PresolvePass.PROBE_OPEN_RANGES.namespaceEligible(problem))
        assertFalse(PresolvePass.PROBE.namespaceEligible(problem))
        assertFalse(PresolvePass.BREAK_SYMMETRIES.namespaceEligible(problem))
        assertFalse(PresolvePass.BREAK_OBJECTIVE_SYMMETRIES.namespaceEligible(problem))
        assertFalse(PresolvePass.DERIVE_XOR_UNITS.namespaceEligible(problem))
        assertFalse(PresolvePass.MERGE_AMO_CLIQUES.namespaceEligible(problem))
        assertTrue(PresolvePass.ELIMINATE_AFFINE_SINGLETONS.namespaceEligible(problem))
        assertTrue(PresolvePass.PROJECT_SINGLETON_INEQUALITIES.namespaceEligible(problem))
    }

    @Test
    fun `doubleton real equality skips ill-conditioned bound transfer`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1e6, 1.0), LinearOp.EQ, 0.0),
            realRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 100.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(2, prepared.problem.factors.size)
    }

    @Test
    fun `real equality substitution refuses to shrink target row equilibrated scale`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1e6, 1.0), LinearOp.EQ, 0.0),
            realRow(intArrayOf(0, 2), doubleArrayOf(1e6, 1.0), LinearOp.LE, 1.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(2, prepared.problem.factors.size)
    }

    @Test
    fun `real equality substitution preserves small nonzero residual on unbounded domain`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 0.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0 + 1.0 / (1L shl 44)), LinearOp.GE, 1.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
    }

    @Test
    fun `real equality substitution declines inexact division that rounds a coefficient to zero on unbounded domain`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(3.0, 1.0), LinearOp.EQ, 0.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 0.3333333333333333), LinearOp.GE, 1.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(2, prepared.problem.factors.size)
    }

    @Test
    fun `doubleton real equality declines bound transfer with large cancellation error`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(3.0, 1.0), LinearOp.EQ, 13510798882111486.0),
            realRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), LinearOp.GE, 0.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(4503599627370495.0, 1.5, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(2, prepared.problem.factors.size)
    }

    @Test
    fun `real objective rewrite declines inexact division on unbounded domain`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(3.0, 1.0), LinearOp.EQ, 0.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        ).withSourceSemantics(mpsSemantics.resolve())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1e16, 3333333333333333.5))

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(1, prepared.problem.factors.size)
    }

    @Test
    fun `real objective rewrite declines offset accumulation that loses precision`() {
        val twoPow53 = 9_007_199_254_740_992.0
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, twoPow53),
            realRow(intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 1.0),
            realRow(intArrayOf(4, 5), doubleArrayOf(1.0, 1.0), LinearOp.EQ, -twoPow53),
            realLower = DoubleArray(6) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(6) { Double.POSITIVE_INFINITY },
        ).withSourceSemantics(mpsSemantics.resolve())
        val objective = LinearObjective(realCoefficients = DoubleArray(6) { 1.0 })

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        val reducedObj = assertNotNull(prepared.objective)
        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = LongArray(0),
            reals = doubleArrayOf(0.0, 0.0, 0.5, 0.5, 0.0, 0.0),
            exactReals = listOf(
                BigFraction.ZERO, BigFraction.ZERO,
                BigFraction.ofDouble(0.5)!!, BigFraction.ofDouble(0.5)!!,
                BigFraction.ZERO, BigFraction.ZERO,
            ),
        )
        val total = reducedObj.evaluate(reducedSample) + prepared.mapping.objectiveAdjustment.offset.toDouble()
        assertEquals(1.0, total, 1e-12)
    }

    @Test
    fun `free singleton real elimination rejects subnormal pivot and nonfinite lift drops exact reals`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1e-308, 1.0), LinearOp.EQ, 2.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 1.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(1, prepared.problem.factors.size)

        val overflowRebuild = SourceRebuilds(
            listOf(
                RebuildStep.RealAffineValue(
                    variable = 0,
                    constTerm = 2.0,
                    termRefs = intArrayOf(Term.ofRealVar(1)),
                    termCoeffs = doubleArrayOf(-1.0),
                    divisor = 1e-308,
                ),
            ),
        )
        val lift = assertNotNull(overflowRebuild.asSampleLift())
        val lifted = lift(
            Sample(
                bools = BooleanArray(0),
                ints = LongArray(0),
                reals = doubleArrayOf(0.0, 0.0),
                exactReals = listOf(BigFraction.ZERO, BigFraction.ZERO),
            ),
        )
        assertFalse(lifted.reals[0].isFinite())
        assertNull(lifted.exactReals)
    }

    @Test
    fun `mixed integer and real affine elimination preserves integer objective rewrite`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 2),
                realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 4.0),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 10.0),
            semantics = mpsSemantics.resolve(),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(5L, 1L),
            realCoefficients = doubleArrayOf(3.0, 1.0),
        )

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(0, prepared.problem.factors.size)
        val reducedObj = assertNotNull(prepared.objective)
        assertEquals(0L, reducedObj.intCoefficientValues[0])
        assertEquals(6L, reducedObj.intCoefficientValues[1])
        assertEquals(0.0, reducedObj.realCoefficientValues[0])
        assertEquals(-2.0, reducedObj.realCoefficientValues[1])

        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = longArrayOf(0L, 3L),
            reals = doubleArrayOf(0.0, 1.5),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofDouble(1.5)!!),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertEquals(5L, lifted.ints[0])
        assertEquals(2.5, lifted.reals[0], 1e-12)
        val expectedObj = objective.evaluate(lifted)
        val reducedEval = reducedObj.evaluate(reducedSample) + prepared.mapping.objectiveAdjustment.offset.toDouble()
        assertEquals(expectedObj, reducedEval, 1e-12)
    }

    @Test
    fun `mixed int and real projected singleton lifts recession direction asymptotically`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(Long.MAX_VALUE), null, null),
            factors = arrayOf(
                realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(2.0, Double.POSITIVE_INFINITY),
            semantics = mpsSemantics.resolve(),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L),
            realCoefficients = doubleArrayOf(0.0, -1.0),
        )

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+singleton-column").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertTrue(prepared.changed)
        assertEquals(0, prepared.problem.factors.size)
        val (liftedReals, liftedInts) = assertNotNull(
            prepared.rebuild.liftDirection(
                realDirection = listOf(BigFraction.ZERO, BigFraction.ONE),
                intDirection = listOf(BigFraction.ZERO),
                numSourceReals = 2,
                numSourceInts = 1,
            ),
        )
        assertEquals(listOf(BigFraction.MINUS_ONE, BigFraction.ONE), liftedReals)
        assertEquals(listOf(BigFraction.ZERO), liftedInts)
    }

    @Test
    fun `real equality substitution preserves defining-row feasibility slack against target scale shrinkage`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 0.0),
            realRow(intArrayOf(0, 1), doubleArrayOf(10.0, 11.0), LinearOp.GE, 8e-6),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, -1.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 0.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine,+strengthen").withEffort(maxRounds = 2),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertEquals(2, prepared.problem.factors.size)
    }

    @Test
    fun `mixed real int and bool equality rewrites all objective terms and reconstructs accurately`() {
        val problem = Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(5L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(2.0),
                    realVars = intArrayOf(0, 1),
                    realCoeffs = doubleArrayOf(1.0, 4.0),
                    op = LinearOp.EQ,
                    bound = 10.0,
                    boolLits = intArrayOf(Lit.make(0, true)),
                    boolCoeffs = doubleArrayOf(3.0),
                ),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 5.0),
            semantics = mpsSemantics.resolve(),
        )
        val objective = LinearObjective(
            boolWeights = longArrayOf(7L),
            intCoefficients = longArrayOf(5L),
            realCoefficients = doubleArrayOf(2.0, 1.0),
        )

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertEquals(0, prepared.problem.factors.size)
        val reducedObj = assertNotNull(prepared.objective)
        assertEquals(1L, reducedObj.boolWeightValues[0])
        assertEquals(1L, reducedObj.intCoefficientValues[0])
        assertEquals(0.0, reducedObj.realCoefficientValues[0])
        assertEquals(-7.0, reducedObj.realCoefficientValues[1])
        assertEquals(20.0, prepared.mapping.objectiveAdjustment.offset.toDouble(), 1e-12)

        val reducedSample = Sample(
            bools = booleanArrayOf(true),
            ints = longArrayOf(2L),
            reals = doubleArrayOf(0.0, 0.5),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofDouble(0.5)!!),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertEquals(1.0, lifted.reals[0], 1e-12)
        val expectedObj = objective.evaluate(lifted)
        val reducedEval = reducedObj.evaluate(reducedSample) + prepared.mapping.objectiveAdjustment.offset.toDouble()
        assertEquals(expectedObj, reducedEval, 1e-12)
    }

    @Test
    fun `implied free real column in mixed equality rewrites real and integer objective and substitutes target`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L), longArrayOf(2L), null, null),
            factors = arrayOf(
                Linear.real(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(2.0),
                    realVars = intArrayOf(0, 1),
                    realCoeffs = doubleArrayOf(1.0, 1.0),
                    op = LinearOp.EQ,
                    bound = 10.0,
                ),
                realRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 9.0),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(20.0, 3.0),
            semantics = mpsSemantics.resolve(),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(5L),
            realCoefficients = doubleArrayOf(2.0, 3.0),
        )

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertTrue(prepared.changed)
        assertTrue(prepared.problem.factors.all { 0 !in it.variables.reals })
        val reducedObj = assertNotNull(prepared.objective)
        assertEquals(0.0, reducedObj.realCoefficientValues[0])
        assertEquals(1.0, reducedObj.realCoefficientValues[1])
        assertEquals(1L, reducedObj.intCoefficientValues[0])
        assertEquals(20.0, prepared.mapping.objectiveAdjustment.offset.toDouble(), 1e-12)

        val reducedSample = Sample(
            bools = BooleanArray(0),
            ints = longArrayOf(1L),
            reals = doubleArrayOf(0.0, 2.5),
            exactReals = listOf(BigFraction.ZERO, BigFraction.ofDouble(2.5)!!),
        )
        val lifted = prepared.mapping.reconstructFrom(prepared.problem, reducedSample)
        assertEquals(5.5, lifted.reals[0], 1e-12)
        assertEquals(10.0, lifted.reals[0] + lifted.reals[1] + 2.0 * lifted.ints[0], 1e-12)
        assertEquals(
            objective.evaluate(lifted),
            reducedObj.evaluate(reducedSample) + prepared.mapping.objectiveAdjustment.offset.toDouble(),
            1e-12,
        )
    }

    @Test
    fun `objective-bearing slack real column is not eliminated when clamping could shift objective`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), LinearOp.EQ, 6.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, -1.0), LinearOp.LE, 4.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(4.0, 5.0, 5.0),
        ).withSourceSemantics(mpsSemantics.resolve())
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1e9, 0.0, 0.0))

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            linearObjective = objective,
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertFalse(prepared.changed)
        assertTrue(prepared.problem.factors.any { 0 in it.variables.reals })
    }

    @Test
    fun `bounded non-implied-free real column appearing in multiple rows is not multi-aggregated`() {
        val tol = checkNotNull(mpsSemantics.feasibilityTolerance).absolute.toDouble()
        val problem = realProblem(
            realRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), LinearOp.EQ, 6.0),
            realRow(intArrayOf(0, 3), doubleArrayOf(1.0, 1.0), LinearOp.LE, 3.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.GE, 6.0 + 2.5 * tol),
            realLower = doubleArrayOf(0.0, 0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(4.0, 5.0, 5.0, 5.0),
        ).withSourceSemantics(mpsSemantics.resolve())

        val prepared = PresolvePipeline.prepareSource(
            problem = problem,
            config = PresolveConfig.parse("off,+affine").withEffort(maxRounds = 1),
            allowRealColumnReductions = true,
        )

        assertFalse(prepared.infeasible)
        assertFalse(prepared.changed)
    }
}
