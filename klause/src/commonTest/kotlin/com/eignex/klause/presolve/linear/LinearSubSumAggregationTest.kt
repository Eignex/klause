package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.tolerantSemantics
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearSubSumAggregationTest {
    private class MatrixPassRun(
        val problem: Problem,
        val changed: Boolean,
        val infeasible: Boolean,
        val dropped: List<Int>,
        val added: List<Factor>,
    ) {
        val isEmpty: Boolean get() = !changed && !infeasible
    }

    private fun aggregate(
        problem: Problem,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassRun {
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false),
        )
        val res = LinearSubSumAggregation.aggregateOnMatrix(matrix, matrix.newCursor(), control)
        return collectRun(problem, matrix, res.changed, res.infeasible)
    }

    private fun sparsify(
        problem: Problem,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassRun {
        val matrix = assertNotNull(
            PresolveMatrixCodec.load(problem, control = ExecutionControl.Never, foldSingleVar = false),
        )
        val res = LinearSubSumAggregation.sparsifyOnMatrix(matrix, matrix.newCursor(), control)
        return collectRun(problem, matrix, res.changed, res.infeasible)
    }

    private fun collectRun(
        problem: Problem,
        matrix: PresolveMatrix,
        changed: Boolean,
        infeasible: Boolean,
    ): MatrixPassRun {
        if (infeasible || matrix.infeasible) {
            return MatrixPassRun(problem, changed = true, infeasible = true, dropped = emptyList(), added = emptyList())
        }
        if (!changed) {
            return MatrixPassRun(
                problem, changed = false, infeasible = false, dropped = emptyList(), added = emptyList(),
            )
        }
        val dropped = ArrayList<Int>()
        val added = ArrayList<Factor>()
        for (slot in 0 until problem.factors.size) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
                continue
            }
            if (matrix.originOrNull(slot) === problem.factors[slot] ||
                matrix.factorOrNull(slot) === problem.factors[slot]
            ) {
                continue
            }
            val row = matrix.rowOrNull(slot) ?: continue
            dropped.add(slot)
            added.addAll(PresolveMatrixCodec.materializeRow(row))
        }
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        return MatrixPassRun(materialized, changed = true, infeasible = false, dropped = dropped, added = added)
    }

    @Test
    fun `a three column definition should contract its target in both schedules`() {
        for (lane in PresolveLane.entries) {
            val problem = Problem(
                0, 3, Array(3) { IntDomain(0, 10) },
                listOf(sumDef(), Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 7)),
            )
            val config = PresolveConfig.parse("off,+aggregate")

            val reduced = when (lane) {
                PresolveLane.SOURCE -> Presolver.runSource(problem, config).problem
                PresolveLane.FINITE -> Presolver.run(problem.bake(), config).problem
            }

            val target = reduced.factors.filterIsInstance<Linear>().single { it.vars.contentEquals(intArrayOf(0)) }
            assertEquals(7L, target.integerConstants?.bound)
        }
    }

    @Test
    fun `dense unsuccessful candidates should let cheapest independent reductions land within budget`() {
        val count = 256
        val factors = List(count) { i ->
            Linear(intArrayOf(1, i + 2, i + 3), intArrayOf(i, count, count + 1), LinearOp.EQ, 0)
        } + listOf(
            Linear(intArrayOf(1, -1, -1), intArrayOf(count + 2, count + 3, count + 4), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 1, 1), intArrayOf(count + 3, count + 4, count + 5), LinearOp.LE, 3),
        )
        val problem = Problem(0, count + 6, Array(count + 6) { IntDomain(0, 2) }, factors)
        val budget = PresolveBudget(40L * factors.size)

        val run = aggregate(problem, budget.orSpent(ExecutionControl.Never))

        assertEquals(listOf(factors.lastIndex), run.dropped)
        assertEquals(setOf(count + 2, count + 5), (run.added.single() as Linear).vars.toSet())
        assertTrue(budget.spent() in 1L..(40L * factors.size + 256L))
    }

    @Test
    fun `cancellation during candidate scans should retain completed equivalent rewrites`() {
        val targets = List(64) {
            Linear(intArrayOf(1, 1, 1), intArrayOf(1, 2, 3), LinearOp.LE, 3)
        }
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 2) }, listOf(sumDef()) + targets)
        val fullBudget = PresolveBudget(Long.MAX_VALUE)
        val complete = aggregate(problem, fullBudget.orSpent(ExecutionControl.Never))
        val budget = PresolveBudget(fullBudget.spent() - 64)

        val run = aggregate(problem, budget.orSpent(ExecutionControl.Never))

        assertEquals(targets.size, complete.added.size)
        assertTrue(run.added.size in 1 until targets.size)
        assertTrue(budget.spent() in budget.allowance..(budget.allowance + 63))
        assertTrue(0 !in run.dropped)
        assertEquals(
            feasible(problem.factors, LongArray(4), LongArray(4) { 2 }),
            feasible(run.problem.factors, LongArray(4), LongArray(4) { 2 }),
        )
    }

    @Test
    fun `a declared sub-sum should fold into a declared target row`() {
        val equality = sumDef()
        val inequality = Linear(intArrayOf(1, 1, 1), intArrayOf(1, 2, 3), LinearOp.LE, 10)
        val definition = object : Factor by equality, Propagator by equality.propagatorProjection() {}
        val target = object : Factor by inequality, Propagator by inequality.propagatorProjection() {}

        val out = run(definition, target)

        val reduced = theInequality(out)
        assertEquals(setOf(0, 3), reduced.vars.toSet())
        assertEquals(10L, reduced.integerConstants?.bound)
    }

    @Test
    fun `a retained non-unit equality should cancel two target terms without eliminating columns`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val target = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        val reader = Linear(intArrayOf(1), intArrayOf(0), LinearOp.NE, 0)
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(-5, 5) },
            listOf(equality, target, reader),
            openIntLo = BooleanArray(3) { true },
            openIntHi = BooleanArray(3) { true },
        )
        val context = PresolveContext(
            objectiveIntCoeffs = mapOf(0 to 2L, 1 to -3L, 2 to 5L),
            solutionSetSensitive = true,
        )

        val reduced = Presolver.runSource(
            problem, PresolveConfig.parse("off,+sparsify").withEffort(maxRounds = 1), context,
        )

        val replacement = reduced.problem.factors.filterIsInstance<Linear>().single { it.op == LinearOp.LE }
        assertEquals(listOf(2), replacement.vars.toList())
        assertEquals(listOf(-3L), replacement.integerConstants?.coeffs?.toList())
        assertEquals(-2L, replacement.integerConstants?.bound)
        assertTrue((0..2).all { !reduced.problem.intBounds.hasLower(it) && !reduced.problem.intBounds.hasUpper(it) })
        assertEquals(
            feasible(problem.factors, LongArray(3) { -5 }, LongArray(3) { 5 }),
            feasible(reduced.problem.factors, LongArray(3) { -5 }, LongArray(3) { 5 }),
        )
    }

    @Test
    fun `signed and fractional row ratios should preserve every comparison`() {
        for (op in LinearOp.entries) {
            for (sign in listOf(-1, 1)) {
                val equality = Linear(
                    intArrayOf(4 * sign, 6 * sign, 5 * sign),
                    intArrayOf(0, 1, 2),
                    LinearOp.EQ,
                    7 * sign,
                )
                val target = Linear(intArrayOf(2, 3, 4), intArrayOf(0, 1, 2), op, 5)
                val problem = Problem(0, 3, Array(3) { IntDomain(-2, 2) }, listOf(equality, target))

                val run = sparsify(problem)

                assertEquals(listOf(1), run.dropped)
                val replacement = run.added.single() as Linear
                assertEquals(1, replacement.vars.size)
                assertEquals(target.op, replacement.op)
                assertEquals(
                    feasible(problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }),
                    feasible(run.problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }),
                )
            }
        }
    }

    @Test
    fun `complete declared single rows should support sparsification`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val target = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        val factors = listOf(equality, target).map { object : Factor by it {} }
        val problem = Problem(0, 3, Array(3) { IntDomain(-5, 5) }, factors)

        val run = sparsify(problem)

        assertEquals(listOf(1), run.dropped)
        assertEquals(listOf(2), (run.added.single() as Linear).vars.toList())
    }

    @Test
    fun `partial multi-row alternative and activated declarations should not authorize row subtraction`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val target = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        for (row in listOf(equality, target)) {
            val activated = LinearRow.ofColumns(row.vars, intArrayOf(), row.constants, row.op, activator = 0)
            for (form in listOf(
                LinearForm.Relaxation(row.linearRows),
                LinearForm.Conjunction(row.linearRows + row.linearRows),
                LinearForm.Disjunction(row.linearRows),
                LinearForm.Conjunction(listOf(activated)),
            )) {
                val wrapper = object : Factor by row {
                    override val linearForm: LinearForm = form
                }
                val factors = if (row === equality) listOf(wrapper, target) else listOf(equality, wrapper)
                val problem = Problem(1, 3, Array(3) { IntDomain(-5, 5) }, factors)

                assertTrue(sparsify(problem).isEmpty)
            }
        }
    }

    @Test
    fun `fill-in and zero terms should not masquerade as a strict nonzero reduction`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        for (target in listOf(
            Linear(intArrayOf(4, 6, 0), intArrayOf(0, 3, 2), LinearOp.LE, 12),
            Linear(intArrayOf(4, 6), intArrayOf(0, 3), LinearOp.LE, 12),
            Linear(intArrayOf(4, 7, 11), intArrayOf(0, 1, 3), LinearOp.LE, 12),
        )) {
            val problem = Problem(0, 4, Array(4) { IntDomain(-5, 5) }, listOf(equality, target))

            assertTrue(sparsify(problem).isEmpty)
        }
    }

    @Test
    fun `partially overlapping set-partitioning equalities should reject fill-in while contained ones contract`() {
        val overlapping = intProblem(
            Array(5) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 3, 4), LinearOp.EQ, 1),
        )
        assertTrue(sparsify(overlapping).isEmpty)

        val contained = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 1),
        )
        val run = sparsify(contained)
        assertEquals(listOf(1), run.dropped)
        val replacement = run.added.single() as Linear
        assertEquals(listOf(2, 3), replacement.vars.toList())
        assertEquals(listOf(1L, 1L), replacement.integerConstants?.coeffs?.toList())
        assertEquals(0L, replacement.integerConstants?.bound)
    }

    @Test
    fun `wide and real-bearing rows should remain outside integer row sparsification`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val target = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        for (row in listOf(equality, target)) {
            val constants = checkNotNull(row.integerConstants)
            val wide = Linear(
                row.vars,
                Array(3) { bigIntOf(constants.coeff(it)) * bigIntOf(Long.MAX_VALUE) },
                row.op,
                bigIntOf(constants.bound),
            )
            val real = Linear(constants.coeffs, row.vars, doubleArrayOf(1.0), intArrayOf(0), row.op, constants.bound)
            for (unsupported in listOf(wide, real)) {
                val factors = if (row === equality) listOf(unsupported, target) else listOf(equality, unsupported)
                val problem = Problem(
                    0,
                    3,
                    Array(3) { IntDomain(-5, 5) },
                    factors,
                    numRealVars = 1,
                    realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
                    realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
                )

                assertTrue(sparsify(problem).isEmpty)
            }
        }
    }

    @Test
    fun `unsafe coefficient growth and arithmetic should leave target factors intact`() {
        val cases = listOf(
            longArrayOf(2, 3, 5) to longArrayOf(Long.MIN_VALUE, 6, 7),
            longArrayOf(2, 3, 5) to longArrayOf(Long.MAX_VALUE, 6, 7),
            longArrayOf(2, 3, 100) to longArrayOf(200, 300, 1),
            longArrayOf(2, 3, 999_999_999_999_999) to longArrayOf(4, 6, 7),
            longArrayOf(2, 3, 999_999_999_999_999) to longArrayOf(20_000, 30_000, 7),
        )
        for ((coefficients, targetCoefficients) in cases) {
            val equality = Linear(coefficients, intArrayOf(0, 1, 2), LinearOp.EQ, 7)
            val target = Linear(targetCoefficients, intArrayOf(0, 1, 2), LinearOp.LE, 12)
            val problem = Problem(0, 3, Array(3) { IntDomain(-5, 5) }, listOf(equality, target))

            assertTrue(sparsify(problem).isEmpty)
        }
    }

    @Test
    fun `complete cancellation should preserve constant comparisons`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        for (op in LinearOp.entries) {
            val target = Linear(intArrayOf(4, 6, 10), intArrayOf(0, 1, 2), op, 12)
            val problem = Problem(0, 3, Array(3) { IntDomain(-2, 2) }, listOf(equality, target))

            val run = sparsify(problem)

            // 4x + 6y + 10z = 14, so target reduces to 0 <op> -2: refutes for LE/EQ, drops as tautology for GE/NE.
            if (op == LinearOp.LE || op == LinearOp.EQ) {
                assertTrue(run.infeasible, "$op should refute")
                assertTrue(feasible(problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }).isEmpty())
            } else {
                assertFalse(run.infeasible, "$op should not refute")
                assertEquals(listOf(1), run.dropped)
                assertTrue(run.added.isEmpty())
                assertEquals(
                    feasible(problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }),
                    feasible(run.problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }),
                )
            }
        }
    }

    @Test
    fun `bound overflow should discard an otherwise sparse replacement`() {
        val equality = Linear(longArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 999_999_999_999_999)
        val target = Linear(longArrayOf(20_000, 30_000, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        val problem = Problem(0, 3, Array(3) { IntDomain(-2, 2) }, listOf(equality, target))

        assertTrue(sparsify(problem).isEmpty)
    }

    @Test
    fun `sparsification should preserve equality dependencies across repeated passes`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val target = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        val other = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.EQ, 11)
        for (factors in listOf(listOf(equality, target, other), listOf(other, target, equality))) {
            var problem = Problem(0, 3, Array(3) { IntDomain(-2, 2) }, factors)
            val expected = feasible(problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 })
            repeat(3) {
                problem = sparsify(problem).problem

                assertEquals(expected, feasible(problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }))
            }
        }
    }

    @Test
    fun `sparsification input visits should stop within one allowance poll interval`() {
        val width = 128
        val problem = intProblem(
            Array(width) { IntDomain(0, 2) },
            Linear(IntArray(width) { 2 }, IntArray(width) { it }, LinearOp.EQ, 0),
        )
        val budget = PresolveBudget(16)

        val run = sparsify(problem, budget.orSpent(ExecutionControl.Never))

        assertTrue(run.isEmpty)
        assertTrue(budget.spent() in 16L..79L)
    }

    @Test
    fun `sparsification cancellation should publish only completed rows and retain their premise`() {
        val equality = Linear(intArrayOf(2, 3, 5), intArrayOf(0, 1, 2), LinearOp.EQ, 7)
        val target = Linear(intArrayOf(4, 6, 7), intArrayOf(0, 1, 2), LinearOp.LE, 12)
        val problem = Problem(0, 3, Array(3) { IntDomain(-2, 2) }, listOf(equality) + List(16) { target })
        val completeBudget = PresolveBudget(Long.MAX_VALUE)
        val complete = sparsify(problem, completeBudget.orSpent(ExecutionControl.Never))
        val budget = PresolveBudget(completeBudget.spent() * 3 / 4)

        val run = sparsify(problem, budget.orSpent(ExecutionControl.Never))

        assertEquals(16, complete.added.size)
        assertTrue(run.added.size in 1 until 16)
        assertTrue(0 !in run.dropped)
        assertTrue(budget.spent() in budget.allowance..(budget.allowance + 63))
        assertEquals(
            feasible(problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }),
            feasible(run.problem.factors, LongArray(3) { -2 }, LongArray(3) { 2 }),
        )
    }

    @Test
    fun `dense overlap scans should let independent cheap rewrites land within budget`() {
        val count = 256
        val factors = List(count) { i ->
            Linear(intArrayOf(2, i + 3, i + 4), intArrayOf(i, count, count + 1), LinearOp.EQ, 0)
        } + listOf(
            Linear(intArrayOf(2, 3, 5), intArrayOf(count + 2, count + 3, count + 4), LinearOp.EQ, 7),
            Linear(intArrayOf(4, 6, 7), intArrayOf(count + 2, count + 3, count + 4), LinearOp.LE, 12),
        )
        val problem = Problem(0, count + 5, Array(count + 5) { IntDomain(-2, 2) }, factors)
        val budget = PresolveBudget(500L * factors.size)

        val run = sparsify(problem, budget.orSpent(ExecutionControl.Never))

        assertEquals(listOf(factors.lastIndex), run.dropped)
        assertTrue(budget.spent() in 1L..(500L * factors.size + 256L))
    }

    @Test
    fun `sparsification should evaluate more than eight distinct ratios when funded`() {
        // 8 single-match ratios (1..8) precede a 10-term match at ratio 9 so the 9th distinct ratio shrinks the row.
        val vars = IntArray(18) { it }
        val eqCoeffs = IntArray(18) { 1 }
        val targetCoeffs = IntArray(18) { i -> if (i < 8) i + 1 else 9 }
        val problem = Problem(
            0, 18, Array(18) { IntDomain(0, 2) },
            listOf(
                Linear(eqCoeffs, vars, LinearOp.EQ, 10),
                Linear(targetCoeffs, vars, LinearOp.LE, 100),
            ),
        )

        val run = sparsify(problem)

        assertEquals(listOf(1), run.dropped)
        val replacement = run.added.single() as Linear
        assertEquals(8, replacement.vars.size)
    }

    @Test
    fun `short grants should resume equality scan and sparsify a wide inequality`() {
        val width = 128
        val vars = IntArray(width) { it }
        val eqCoeffs = IntArray(width) { 1 }
        val ineqCoeffs = IntArray(width) { i ->
            when (i) {
                width - 2 -> 2
                width - 1 -> 3
                else -> 1
            }
        }
        val problem = Problem(
            0,
            width,
            Array(width) { IntDomain(0, 2) },
            listOf(
                Linear(eqCoeffs, vars, LinearOp.EQ, 120),
                Linear(ineqCoeffs, vars, LinearOp.LE, 122),
            ),
        )

        val singleMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val singleRes = LinearSubSumAggregation.sparsifyOnMatrix(
            singleMatrix,
            singleMatrix.newCursor(),
            PresolveBudget(8_192L).orSpent(ExecutionControl.Never),
            SparsifyResume(),
        )
        assertTrue(singleRes.changed)
        assertFalse(singleRes.interrupted)
        val singleRow = assertNotNull(singleMatrix.rowOrNull(1))
        assertEquals(2, singleRow.size)

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val resume = SparsifyResume()
        var finished = false
        for (grant in 0 until 128) {
            val res = LinearSubSumAggregation.sparsifyOnMatrix(
                matrix,
                cursor,
                PresolveBudget(64L).orSpent(ExecutionControl.Never),
                resume,
            )
            if (!res.interrupted) {
                finished = true
                break
            }
        }
        assertTrue(finished)
        val reducedRow = assertNotNull(matrix.rowOrNull(1))
        assertEquals(2, reducedRow.size)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val reduced = materialized.factors.filterIsInstance<Linear>().single { it.op == LinearOp.LE }
        assertEquals(listOf(width - 2, width - 1), reduced.vars.toList())
        assertEquals(listOf(1L, 2L), reduced.integerConstants?.coeffs?.toList())
        assertEquals(2L, reduced.integerConstants?.bound)
    }

    @Test
    fun `external equality edits between short sparsification grants should invalidate cached state`() {
        val width = 128
        val vars = IntArray(width) { it }
        val eqCoeffs = IntArray(width) { 1 }
        val ineqCoeffs = IntArray(width) { i ->
            when (i) {
                width - 2 -> 2
                width - 1 -> 3
                else -> 1
            }
        }
        val problem = Problem(
            0,
            width,
            Array(width) { IntDomain(0, 2) },
            listOf(
                Linear(eqCoeffs, vars, LinearOp.EQ, 120),
                Linear(ineqCoeffs, vars, LinearOp.LE, 122),
            ),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val resume = SparsifyResume()

        // Advance through multiple short grants so equality scan / estimates / pivots are populated.
        repeat(4) {
            val res = LinearSubSumAggregation.sparsifyOnMatrix(
                matrix, cursor, PresolveBudget(64L).orSpent(ExecutionControl.Never), resume,
            )
            assertTrue(res.interrupted)
        }

        // Externally update the equality RHS from 120 to 118 before resuming.
        val updatedEq = Linear(eqCoeffs, vars, LinearOp.EQ, 118)
        val updatedMatrix = assertNotNull(
            PresolveMatrixCodec.load(
                Problem(0, width, Array(width) { IntDomain(0, 2) }, listOf(updatedEq)),
                foldSingleVar = false,
            ),
        )
        val updatedRow = assertNotNull(updatedMatrix.rowOrNull(0))
        matrix.replaceRow(0, updatedRow, foldSingleVar = false)

        val resumed = LinearSubSumAggregation.sparsifyOnMatrix(
            matrix, cursor, ExecutionControl.Never, resume,
        )
        assertTrue(resumed.changed)
        assertFalse(resumed.interrupted)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val reduced = materialized.factors.filterIsInstance<Linear>().single { it.op == LinearOp.LE }
        assertEquals(listOf(width - 2, width - 1), reduced.vars.toList())
        assertEquals(listOf(1L, 2L), reduced.integerConstants?.coeffs?.toList())
        assertEquals(4L, reduced.integerConstants?.bound)
    }

    private fun sumDef() = Linear(intArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0)

    private fun linears(p: Problem) = p.factors.filterIsInstance<Linear>()

    private fun theInequality(p: Problem): Linear = linears(p).single { it.op == LinearOp.LE }

    private fun run(vararg factors: Factor): Problem {
        val p = Problem(0, 4, Array(4) { IntDomain(0, 8) }, factors.toList())
        return aggregate(p).problem
    }

    @Test
    fun `a partial sub-sum should be left untouched`() {
        val p = intProblem(
            Array(4) { IntDomain(0, 8) },
            sumDef(), Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 5),
        )
        assertTrue(aggregate(p).isEmpty)
    }

    @Test
    fun `an unevenly scaled sub-sum should be left untouched`() {
        val p = intProblem(
            Array(4) { IntDomain(0, 8) },
            sumDef(), Linear(intArrayOf(2, 1, 1), intArrayOf(1, 2, 3), LinearOp.LE, 9),
        )
        assertTrue(aggregate(p).isEmpty)
    }

    @Test
    fun `a zero-coefficient partner should not count as a sub-sum partner`() {
        // Multiplier matching must not take `c % 0` on the zero term.
        val p = intProblem(
            Array(4) { IntDomain(0, 8) },
            Linear(intArrayOf(1, 0, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 5),
        )
        assertTrue(aggregate(p).isEmpty)
    }

    @Test
    fun `a used definition should stay valid through later dependencies and repeated passes`() {
        val definition = Linear(intArrayOf(1, -1, -1), intArrayOf(1, 2, 3), LinearOp.EQ, 0)
        val target = Linear(intArrayOf(2, 2, 1), intArrayOf(2, 3, 4), LinearOp.LE, 3)
        val dependency = Linear(intArrayOf(1, -1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 0)
        for (factors in listOf(listOf(definition, target, dependency), listOf(dependency, target, definition))) {
            val problem = Problem(0, 5, Array(5) { IntDomain(0, 2) }, factors)
            val expected = feasible(problem.factors, LongArray(5), LongArray(5) { 2 })
            val first = aggregate(problem)

            var output = first.problem

            assertTrue(first.added.isNotEmpty())
            assertEquals(expected, feasible(output.factors, LongArray(5), LongArray(5) { 2 }))
            repeat(3) {
                output = aggregate(output).problem
                assertEquals(expected, feasible(output.factors, LongArray(5), LongArray(5) { 2 }))
            }
        }
    }

    @Test
    fun `unrepresentable substitutions should retain their original constraints`() {
        val cases = listOf(
            Linear(longArrayOf(1, Long.MIN_VALUE, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0) to
                Linear(longArrayOf(Long.MIN_VALUE, -1), intArrayOf(1, 2), LinearOp.LE, 0),
            Linear(longArrayOf(-1, 1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, Long.MIN_VALUE) to
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 0),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.EQ, 0) to
                Linear(longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE), intArrayOf(1, 2), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 2) to
                Linear(longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE), intArrayOf(1, 2), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 1) to
                Linear(longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE), intArrayOf(1, 2), LinearOp.LE, 0),
            sumDef() to Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, Long.MIN_VALUE),
            sumDef() to Linear(longArrayOf(Long.MAX_VALUE, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        )
        for ((definition, target) in cases) {
            val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) }, listOf(definition, target))

            assertTrue(aggregate(problem).isEmpty)
        }
    }

    @Test
    fun `row sparsification should skip subtraction that widens tolerance scale to admit an invalid integer point`() {
        val semantics = tolerantSemantics(SourceFormat.MPS, absolute = 1L shl 22)
        val policy = assertNotNull(semantics.effective.feasibilityTolerance)
        val problem = intProblem(
            arrayOf(IntDomain(0L, 1_000_000L), IntDomain(0L, 1L)),
            Linear(longArrayOf(1L, -1_000_000L), intArrayOf(0, 1), LinearOp.EQ, 0L),
            Linear(longArrayOf(4L, -1L), intArrayOf(0, 1), LinearOp.LE, 3_999_998L),
        ).withSourceSemantics(semantics)
        val invalid = Sample(booleanArrayOf(), longArrayOf(1_000_000L, 1L))
        assertIs<Verification.Rejected>(
            verifyCapturedRealTolerance(problem, invalid, policy, ExecutionControl.Never),
        )

        val run = sparsify(problem)
        assertTrue(run.isEmpty)

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+sparsify").withEffort(maxRounds = 1))
        assertTrue(presolved.passesFired.isEmpty())
        assertIs<Verification.Rejected>(
            verifyCapturedRealTolerance(presolved.problem, invalid, policy, ExecutionControl.Never),
        )
    }

    private fun feasible(factors: Array<Factor>, mins: LongArray, maxs: LongArray): Set<List<Long>> {
        val out = HashSet<List<Long>>()
        val assign = mins.copyOf()
        fun holds(): Boolean = factors.all { f ->
            f as Linear
            var sum = BIG_ZERO
            for (j in f.vars.indices) {
                sum += bigIntOf(checkNotNull(f.integerConstants).coeffs[j]) *
                    bigIntOf(assign[f.vars[j]])
            }
            val bound = bigIntOf(checkNotNull(f.integerConstants).bound)
            when (f.op) {
                LinearOp.LE -> sum <= bound
                LinearOp.EQ -> sum == bound
                LinearOp.NE -> sum != bound
                LinearOp.GE -> sum >= bound
            }
        }
        fun recurse(i: Int) {
            if (i == assign.size) {
                if (holds()) out.add(assign.toList())
                return
            }
            var v = mins[i]
            while (v <= maxs[i]) {
                assign[i] = v
                recurse(i + 1)
                v++
            }
        }
        recurse(0)
        return out
    }
}
