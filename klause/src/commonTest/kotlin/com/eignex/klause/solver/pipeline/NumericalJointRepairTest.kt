package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class NumericalJointRepairTest {
    @Test
    fun `repair changes coupled integers and completes the continuous residual`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(1, 1), null, null),
            factors = arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
                Linear(intArrayOf(1), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
            ), numRealVars = 1, realLower = doubleArrayOf(0.5), realUpper = doubleArrayOf(1.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val repair = NumericalJointRepair(model, objective, TheoryParams(maxFlips = 2), accept = { sample, _ ->
            sample.intValue(0) == 1L && sample.intValue(1) == 1L && sample.approximateRealValue(0) == 1.0
        }, external = { null })

        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }

        val sample = assertNotNull(assertIs<MinimizeResult.BestFound>(result).assignment)
        assertEquals(listOf(1L, 1L), sample.ints.toList())
        assertEquals(1.0, sample.approximateRealValue(0))
    }

    private fun bestFound(repair: NumericalJointRepair): Sample {
        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }
        return assertNotNull(assertIs<MinimizeResult.BestFound>(result).assignment)
    }

    @Test
    fun `repair moves general integers to their cheapest completion`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(9, 9), null, null),
            factors = arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 0.0),
                Linear(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), intArrayOf(), doubleArrayOf(), LinearOp.EQ, 2.0),
            ), numRealVars = 1, realLower = doubleArrayOf(4.5), realUpper = doubleArrayOf(8.0))

        val sample = bestFound(NumericalJointRepair(model, LinearObjective(intCoefficients = longArrayOf(1, 1)),
            TheoryParams(maxFlips = 6), accept = { sample, _ ->
                sample.intValue(0) >= 4.5 && sample.intValue(0) - sample.intValue(1) == 2L
            }, external = { null }))

        assertEquals(listOf(5L, 3L), sample.ints.toList())
    }

    @Test
    fun `repair applies a guarded row of unbounded activity once its guard holds`() {
        val guard = Lit.make(0, true)
        fun row(bound: Long, activatorLit: Int) = Linear.exact(
            intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.LE, BigFraction.ofLong(bound),
            reification = if (activatorLit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
            activatorLit = activatorLit)
        val model = Problem(1, intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(row(8, Lit.NONE), row(5, guard)), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))

        val sample = bestFound(NumericalJointRepair(model,
            LinearObjective(boolWeights = longArrayOf(-10), realCoefficients = doubleArrayOf(-1.0)),
            TheoryParams(maxFlips = 6), accept = { sample, _ ->
                sample.approximateRealValue(0) <= if (sample.boolValue(0)) 5.0 else 8.0
            }, external = { null }))

        assertEquals(true, sample.boolValue(0))
        assertEquals(5.0, sample.approximateRealValue(0))
    }

    @Test
    fun `repair keeps a guarded strict row off its boundary`() {
        val tolerance = SourceTolerance(absolute = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000)))
        val row = Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.LE,
            BigFraction.ofLong(5), strict = true, reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true))
        val model = Problem(1, intBounds = IntBounds.fromModelBounds(longArrayOf(), longArrayOf(), null, null),
            factors = arrayOf(row), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(5.0),
            semantics = SourceSemantics(SourceFormat.MPS, feasibilityTolerance = tolerance).resolve())

        val sample = bestFound(NumericalJointRepair(model,
            LinearObjective(boolWeights = longArrayOf(-10), realCoefficients = doubleArrayOf(-1.0)),
            TheoryParams(maxFlips = 6), accept = { sample, _ ->
                !sample.boolValue(0) || sample.approximateRealValue(0) < 5.0
            }, external = { null }))

        assertEquals(true, sample.boolValue(0))
    }

    @Test
    fun `repair chooses a side of a disequality`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(9), null, null),
            factors = arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 0.0),
                Linear(longArrayOf(1), intArrayOf(0), LinearOp.NE, 3),
            ), numRealVars = 1, realLower = doubleArrayOf(2.5), realUpper = doubleArrayOf(8.0))

        val sample = bestFound(NumericalJointRepair(model, LinearObjective(intCoefficients = longArrayOf(1)),
            TheoryParams(maxFlips = 6), accept = { sample, _ -> sample.intValue(0) > 3L }, external = { null }))

        assertEquals(4L, sample.intValue(0))
    }

    @Test
    fun `source rejection leaves the result unknown`() {
        val model = Problem(0, intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null),
            factors = arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 0.0),
            ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val repair = NumericalJointRepair(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            TheoryParams(maxFlips = 2), accept = { _, _ -> false }, external = { null })

        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }

        assertIs<MinimizeResult.Unknown>(result)
    }

    @Test
    fun `repair completes a pinned pose admitted by the source bands`() {
        val bounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(1), null, null)
        fun row(op: LinearOp, rhs: Double) =
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), op, rhs)
        val nominal = Problem(0, intBounds = bounds, numRealVars = 1, realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0), factors = arrayOf(
                row(LinearOp.GE, 1.000000075), row(LinearOp.LE, 0.999999925),
            ))
        val bands = nominal.withFactors(arrayOf(row(LinearOp.EQ, 1.0)))
        val repair = NumericalJointRepair(nominal, LinearObjective(intCoefficients = longArrayOf(1)),
            TheoryParams(maxFlips = 1), accept = { sample, _ -> sample.approximateRealValue(0) == 1.0 },
            leafToleranceModel = {
                LeafToleranceModel(bands, null, { it }, witnessOnly = false) { _, reals, _ -> reals }
            }, external = { null })

        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }

        val sample = assertNotNull(assertIs<MinimizeResult.BestFound>(result).assignment)
        assertEquals(1.0, sample.approximateRealValue(0))
    }

    @Test
    fun `first witness dive finds witness when naive root rounding is infeasible across disjoint rows`() {
        val count = 6
        val bounds = IntBounds.fromModelBounds(LongArray(count) { 0L }, LongArray(count) { 1L }, null, null)
        val factors = Array<Factor>(count) { id ->
            Linear(intArrayOf(id), doubleArrayOf(1.0), intArrayOf(id), doubleArrayOf(-1.0), LinearOp.GE, 0.0)
        }
        val model = Problem(
            0,
            intBounds = bounds,
            factors = factors,
            numRealVars = count,
            realLower = DoubleArray(count) { 0.3 },
            realUpper = DoubleArray(count) { 1.0 },
        )
        val objective = LinearObjective(intCoefficients = LongArray(count) { 1L })
        val repair = NumericalJointRepair(
            model,
            objective,
            TheoryParams(maxFlips = 6),
            accept = { sample, _ ->
                (0 until count).all { id ->
                    sample.intValue(id) == 1L && sample.approximateRealValue(id) >= 0.3 - 1e-6
                }
            },
            external = { null },
        )

        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }

        val sample = assertNotNull(assertIs<MinimizeResult.BestFound>(result).assignment)
        assertEquals(List(count) { 1L }, sample.ints.toList())
    }

    @Test
    fun `unpinned dive recovers when fixing root zero variables blocks feasibility`() {
        val bounds = IntBounds.fromModelBounds(longArrayOf(0, 0, 0), longArrayOf(1, 1, 1), null, null)
        val model = Problem(
            0,
            intBounds = bounds,
            factors = arrayOf(
                Linear(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), intArrayOf(), doubleArrayOf(), LinearOp.LE, 1.5),
                Linear(intArrayOf(0, 1, 2), doubleArrayOf(2.0, 1.0, 1.0), intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.GE, 0.0),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(1.5),
            realUpper = doubleArrayOf(2.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(10, 1, 1))
        val repair = NumericalJointRepair(
            model,
            objective,
            TheoryParams(maxFlips = 6),
            accept = { sample, _ ->
                val y0 = sample.intValue(0)
                val y1 = sample.intValue(1)
                val y2 = sample.intValue(2)
                val r = sample.approximateRealValue(0)
                y1 + y2 <= 1L && 2 * y0 + y1 + y2 >= r - 1e-6 && r >= 1.5 - 1e-6
            },
            external = { null },
        )

        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }

        val sample = assertNotNull(assertIs<MinimizeResult.BestFound>(result).assignment)
        assertEquals(1L, sample.intValue(0))
    }

    @Test
    fun `first witness dive still rejects candidates refused by original source validation`() {
        val count = 6
        val bounds = IntBounds.fromModelBounds(LongArray(count) { 0L }, LongArray(count) { 1L }, null, null)
        val factors = Array<Factor>(count) { id ->
            Linear(intArrayOf(id), doubleArrayOf(1.0), intArrayOf(id), doubleArrayOf(-1.0), LinearOp.GE, 0.0)
        }
        val model = Problem(
            0,
            intBounds = bounds,
            factors = factors,
            numRealVars = count,
            realLower = DoubleArray(count) { 0.3 },
            realUpper = DoubleArray(count) { 1.0 },
        )
        val repair = NumericalJointRepair(
            model,
            LinearObjective(intCoefficients = LongArray(count) { 1L }),
            TheoryParams(maxFlips = 6),
            accept = { _, _ -> false },
            external = { null },
        )

        val result = repair.neighborhood(adaptive = false).use { search ->
            while (!search.advance(ExecutionControl.Never, 50_000)) Unit
            search.minimizeResult(TerminationReason.BudgetExhausted)
        }

        assertIs<MinimizeResult.Unknown>(result)
    }
}
