package com.eignex.klause.lowering

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.tolerantAcceptance
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceExtension.Piecewise.Segment
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.solveLp
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.presolve.tolerantSemantics
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigFraction.Companion.ofLong
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class LinearSourceExtensionLoweringTest {
    @Test
    fun `fixed signs should bound a repeated absolute sum without sign choices`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 1, 3), sourceVariable("y", false, -3, -1),
                sourceVariable("w", false, 0, 20)),
            emptyList(), null, tolerantSemantics(SourceFormat.LP), emptySet(),
            listOf(LinearSourceExtension.AbsoluteSum(2, listOf(0, 1, 0))),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), false, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = doubleArrayOf(2.0, -1.0, -1.0))

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(0.0, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `widening through zero should admit either sign up to the relative result limit`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0, 3), sourceVariable("y", false, -3, -1),
                sourceVariable("w", false, 0, 20)),
            emptyList(), null, tolerantSemantics(SourceFormat.MPS, absolute = 4, relative = 5), emptySet(),
            listOf(LinearSourceExtension.AbsoluteSum(2, listOf(0, 1))),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never)).model
        val costs = DoubleArray(model.numRealVars).apply { this[2] = -1.0 }
        val objective = LinearObjective(realCoefficients = costs)
        for (x in listOf(-0.25, 0.25)) {
            val lower = model.realLower.copyOf()
            val upper = model.realUpper.copyOf()
            lower[0] = x
            upper[0] = x
            lower[1] = -1.0
            upper[1] = -1.0
            val pinned = model.withRealBounds(lower, upper)
            val solver = BacktrackSolver.withLp(pinned.bake(), LpSolveContext.finite(numerical = true))
            val params = BacktrackParams(
                randomSeed = 0L, maxDecisions = 100L, toleranceCheck = tolerantAcceptance(pinned),
            )

            val result = solver.minimize(objective, params)

            assertEquals(-1.875, assertIs<MinimizeResult.Optimal>(result).objective, 1e-9)
        }
    }

    @Test
    fun `a fixed sign sum should keep the absolute result band`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 1, 3), sourceVariable("w", false, 0, 10)),
            emptyList(), null, tolerantSemantics(SourceFormat.MPS, absolute = 4), emptySet(),
            listOf(LinearSourceExtension.AbsoluteSum(1, listOf(0))),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, -1.0))

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(-0.25, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `eight continuous SOS2 members should have total support at most two before branching`() {
        val source = LinearSourceProblem(
            List(8) { sourceVariable("x$it", false, 0, 1) },
            emptyList(), null, tolerantSemantics(SourceFormat.MPS), emptySet(),
            listOf(LinearSourceExtension.OrderedSet((0..7).toList(), adjacentPair = true)),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), false, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = DoubleArray(8) { -1.0 })

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(-2.0, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `a fixed zero between signed SOS2 members should keep their supports disjoint`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, -2, 0), sourceVariable("z", false, 0, 0),
                sourceVariable("y", false, 0, 4)),
            emptyList(), null, tolerantSemantics(SourceFormat.LP), emptySet(),
            listOf(LinearSourceExtension.OrderedSet(listOf(0, 1, 2), adjacentPair = true)),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), false, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = doubleArrayOf(2.0, 0.0, -1.0))

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(-4.0, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `inactive SOS2 members should retain zero slack alongside widened active bounds`() {
        val source = LinearSourceProblem(
            List(5) { sourceVariable("x$it", false, 0, 2) },
            emptyList(), null, tolerantSemantics(SourceFormat.LP, absolute = 4, relative = 4), emptySet(),
            listOf(LinearSourceExtension.OrderedSet((0..4).toList(), adjacentPair = true)),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 0.0, -1.0, 0.0, -1.0))

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(-3.0, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `the nine square points should support the objective before segment selection`() {
        val segments = List(8) { i ->
            val start = i.toLong()
            Segment(start.takeIf { i > 0 }?.let { ofLong(it) }, (start + 1).takeIf { i < 7 }?.let { ofLong(it) },
                ofLong(2 * start + 1), ofLong(-start * (start + 1)))
        }
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0, 8), sourceVariable("y", false, 0, 64)),
            emptyList(), null, tolerantSemantics(SourceFormat.LP), emptySet(),
            listOf(LinearSourceExtension.Piecewise(0, 1, segments)),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), false, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-8.0, 1.0))

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(-16.0, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `an isolated graph value should anchor support parallel to an extrapolation ray`() {
        val segments = listOf(
            Segment(null, BigFraction.ZERO, BigFraction.MINUS_ONE, BigFraction.ZERO),
            Segment(BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO, ofLong(-2)),
            Segment(BigFraction.ZERO, null, BigFraction.ONE, BigFraction.ZERO),
        )
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false), sourceVariable("y", false)),
            emptyList(), null, tolerantSemantics(SourceFormat.LP), emptySet(),
            listOf(LinearSourceExtension.Piecewise(0, 1, segments)),
        )
        val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), false, ExecutionControl.Never)).model
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 1.0))

        val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

        assertEquals(-2.0, solveLp(root.model).objectiveValue, 1e-9)
    }

    @Test
    fun `jump support should include widened segment ends and the result band`() {
        val segments = listOf(
            Segment(null, BigFraction.ONE, ofLong(2), BigFraction.ZERO),
            Segment(BigFraction.ONE, null, BigFraction.ZERO, BigFraction.MINUS_ONE),
        )
        for ((policy, maximum) in listOf(
            tolerantSemantics(SourceFormat.MPS, absolute = 4) to 2.75,
            tolerantSemantics(SourceFormat.MPS, relative = 5) to 3.6,
        )) {
            val source = LinearSourceProblem(
                listOf(sourceVariable("x", false), sourceVariable("y", false, -10, 10)),
                emptyList(), null, policy, emptySet(), listOf(LinearSourceExtension.Piecewise(0, 1, segments)),
            )
            val model = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never)).model
            val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, -1.0))

            val root = CpToLpRelaxation(model, objective).build(RootDomains(model))

            assertEquals(-maximum, solveLp(root.model).objectiveValue, 1e-9)
        }
    }
}
