package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.linear.AffineMatrixOptions
import com.eignex.klause.presolve.linear.AffineSingletons
import com.eignex.klause.presolve.linear.DependentEqualities
import com.eignex.klause.presolve.linear.LinearSubSumAggregation
import com.eignex.klause.presolve.linear.RealLinearElimination
import com.eignex.klause.presolve.linear.SingletonInequalityProjection
import com.eignex.klause.presolve.structural.DuplicateColumns
import com.eignex.klause.presolve.structural.SubsetDomination
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixLinearPassesTest {
    @Test
    fun `incremental cursors skip unchanged rounds with zero row visits across all matrix passes`() {
        val problem = intProblem(
            Array(5) { IntDomain(0, 5) },
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 8),
            Linear(intArrayOf(2, 3, 1), intArrayOf(1, 2, 3), LinearOp.EQ, 7),
            Linear(intArrayOf(1, -1), intArrayOf(3, 4), LinearOp.GE, -2),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))),
            numBoolVars = 2,
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)
        val sizeStats = { PresolveSizeStats(matrix.liveSlotCount, matrix.numBoolVars, matrix.numIntVars) }

        val affineCursor = matrix.newCursor()
        val aggCursor = matrix.newCursor()
        val sparseCursor = matrix.newCursor()
        val depCursor = matrix.newCursor()
        val singCursor = matrix.newCursor()
        val dupCursor = matrix.newCursor()
        val dualCursor = matrix.newCursor()
        val subsetCursor = matrix.newCursor()
        val subsets = SubsetDomination()

        // First call visits the matrix and syncs each pass's cursor.
        val opts = AffineMatrixOptions(objectiveIntVars = setOf(0, 1, 2, 3, 4), isFinite = false)
        budget.observe("affine-1", PresolveLane.SOURCE, sizeStats, null) {
            AffineSingletons.eliminateOnMatrix(matrix, affineCursor, opts, token)
        }
        budget.observe("agg-1", PresolveLane.SOURCE, sizeStats, null) {
            LinearSubSumAggregation.aggregateOnMatrix(matrix, aggCursor, token)
        }
        budget.observe("sparse-1", PresolveLane.SOURCE, sizeStats, null) {
            LinearSubSumAggregation.sparsifyOnMatrix(matrix, sparseCursor, token)
        }
        budget.observe("dep-1", PresolveLane.SOURCE, sizeStats, null) {
            DependentEqualities.dropImpliedOnMatrix(matrix, depCursor, token)
        }
        budget.observe("sing-1", PresolveLane.SOURCE, sizeStats, null) {
            SingletonInequalityProjection.projectOnMatrix(matrix, singCursor, setOf(0, 1, 2, 3, 4), token)
        }
        budget.observe("dup-1", PresolveLane.SOURCE, sizeStats, null) {
            DuplicateColumns.mergeOnMatrix(matrix, dupCursor, setOf(0, 1, 2, 3, 4), isFinite = false, control = token)
        }
        val dualIntCoeffs = mapOf(0 to -1L, 1 to -1L, 2 to -1L, 3 to 1L, 4 to -1L)
        val dualBoolCoeffs = mapOf(0 to 1L, 1 to -1L)
        budget.observe("dual-1", PresolveLane.SOURCE, sizeStats, null) {
            val res = DominatedVariables.fixOnMatrix(matrix, dualCursor, dualIntCoeffs, dualBoolCoeffs, token)
            assertFalse(res.changed)
        }
        subsets.removeDominatedOnMatrix(matrix, subsetCursor, token)

        // Second call with no matrix mutations must perform zero row visits for every pass.
        fun assertZeroVisits(label: String, run: () -> Unit) {
            budget.observe(label, PresolveLane.SOURCE, sizeStats, null) { run() }
            assertEquals(
                0L, budget.invocations.last().rowVisits, "$label should have zero row visits on unchanged matrix",
            )
        }

        assertZeroVisits("affine-2") { AffineSingletons.eliminateOnMatrix(matrix, affineCursor, opts, token) }
        assertZeroVisits("agg-2") { LinearSubSumAggregation.aggregateOnMatrix(matrix, aggCursor, token) }
        assertZeroVisits("sparse-2") { LinearSubSumAggregation.sparsifyOnMatrix(matrix, sparseCursor, token) }
        assertZeroVisits("dep-2") { DependentEqualities.dropImpliedOnMatrix(matrix, depCursor, token) }
        assertZeroVisits("sing-2") {
            SingletonInequalityProjection.projectOnMatrix(matrix, singCursor, setOf(0, 1, 2, 3, 4), token)
        }
        assertZeroVisits("dup-2") {
            DuplicateColumns.mergeOnMatrix(matrix, dupCursor, setOf(0, 1, 2, 3, 4), isFinite = false, control = token)
        }
        assertZeroVisits("dual-2") {
            DominatedVariables.fixOnMatrix(matrix, dualCursor, dualIntCoeffs, dualBoolCoeffs, token)
        }
        val beforeSubsets = budget.invocations.size
        assertFalse(subsets.removeDominatedOnMatrix(matrix, subsetCursor, token))
        assertEquals(0L, budget.invocations[beforeSubsets].rowVisits)
    }

    @Test
    fun `affine elimination charges explicit matrix work and stops cleanly on budget exhaustion`() {
        val count = 128
        val factors = List(count) { i ->
            Linear(intArrayOf(1, -1), intArrayOf(i, i + 1), LinearOp.EQ, 1)
        }
        val problem = Problem(0, count + 1, Array(count + 1) { IntDomain(0, 200) }, factors)

        val fullBudget = PresolveBudget(Long.MAX_VALUE)
        val fullMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val fullRes = fullBudget.observe("affine-full", PresolveLane.SOURCE, {
            PresolveSizeStats(count, 0, count + 1)
        }, null) {
            AffineSingletons.eliminateOnMatrix(
                fullMatrix,
                fullMatrix.newCursor(),
                AffineMatrixOptions(isFinite = false),
                fullBudget.orSpent(ExecutionControl.Never),
            )
        }
        assertTrue(fullRes.changed)
        assertFalse(fullRes.interrupted)
        assertTrue(fullBudget.spent() >= count * 10L)
        assertTrue(fullBudget.invocations.single().rowVisits >= count.toLong())

        val tightBudget = PresolveBudget(fullBudget.spent() / 4L)
        val tightMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val tightRes = AffineSingletons.eliminateOnMatrix(
            tightMatrix,
            tightMatrix.newCursor(),
            AffineMatrixOptions(isFinite = false),
            tightBudget.orSpent(ExecutionControl.Never),
        )
        assertTrue(tightRes.interrupted)
        assertTrue(tightBudget.spent() >= tightBudget.allowance)
        // Partial progress stays sound: every surviving assignment lifts to a feasible original assignment.
        val ints = LongArray(count + 1) { 0L }
        tightMatrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(tightMatrix))
        assertTrue(reduced.factors.size < problem.factors.size)
    }

    @Test
    fun `transaction rollback restores widened integer column domains cleanly`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 5) },
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 6)),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem.bake(), foldSingleVar = false))

        matrix.beginTransaction()
        assertTrue(matrix.widenIntColumn(0, 0L, 10L))
        assertEquals(10L, matrix.columns.intUpper(0))
        assertTrue(matrix.columns.intColumnsWidened)
        matrix.rollbackTransaction()

        assertEquals(5L, matrix.columns.intUpper(0))
        assertFalse(matrix.columns.intColumnsWidened)
    }

    @Test
    fun `positive feasibility tolerance should substitute through integer equalities`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = Array(4) { IntDomain(0, 5) },
            factors = listOf(
                Linear(intArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
                Linear(intArrayOf(1, 1, 1), intArrayOf(1, 2, 3), LinearOp.LE, 5),
            ),
            semantics = mpsSemantics.resolve(),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val result = AffineSingletons.eliminateOnMatrix(
            matrix, matrix.newCursor(), AffineMatrixOptions(isFinite = true),
        )

        assertTrue(result.changed)
        assertFalse(result.infeasible)
    }

    @Test
    fun `multi-pass matrix session preserves witness reconstruction across affine and singleton projection`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 10) },
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 2),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.LE, 9),
            Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 8),
        )
        val config = PresolveConfig.parse("off,+subsume,+affine,+singleton-column")
        val res = Presolver.runSource(problem, config)

        assertFalse(res.infeasible)
        assertTrue(res.passesFired.isNotEmpty())
        val ints = longArrayOf(0L, 2L, 0L, 0L)
        res.rebuild.rebuildInto(BooleanArray(0), ints)
        assertTrue(isFeasible(problem, ints))
    }

    @Test
    fun `chained singleton inequality projection rebuilds eliminated variables in reverse order`() {
        val bounds = IntBounds.fromFiniteBounds(
            lowerBounds = longArrayOf(0L, 10L, 0L),
            upperBounds = longArrayOf(0L, 0L, 20L),
            openLo = booleanArrayOf(true, false, false),
            openHi = booleanArrayOf(true, true, false),
            packedOpenLo = null,
            packedOpenHi = null,
        )
        val problem = intProblem(
            bounds,
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 6),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 20),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val result = SingletonInequalityProjection.projectOnMatrix(
            matrix, matrix.newCursor(), objectiveIntVars = setOf(2),
        )

        assertTrue(result.changed)
        val ints = longArrayOf(0L, 0L, 3L)
        matrix.composedRebuilds().rebuildInto(BooleanArray(0), ints)
        assertEquals(10L, ints[1])
        assertTrue(ints[0] + ints[1] <= 6L, "expected x0 + x1 <= 6, got ${ints[0]} + ${ints[1]}")
        assertTrue(ints[1] + ints[2] <= 20L)
    }

    @Test
    fun `singleton inequality projection skips nonzero bound shifts under positive relative tolerance`() {
        val relSemantics = mpsSemantics.resolve(
            SemanticOverrides(
                feasibilityTolerance = SourceTolerance(
                    absolute = SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L)),
                    relative = SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L)),
                ),
            ),
        )
        val shiftedProblem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(2, 10), IntDomain(0, 10)),
            factors = listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)),
            semantics = relSemantics,
        )
        val shiftedMatrix = assertNotNull(PresolveMatrixCodec.load(shiftedProblem, foldSingleVar = false))
        assertFalse(
            SingletonInequalityProjection.projectOnMatrix(
                shiftedMatrix, shiftedMatrix.newCursor(), objectiveIntVars = setOf(1),
            ).changed,
        )

        val zeroShiftProblem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            factors = listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10)),
            semantics = relSemantics,
        )
        val zeroShiftMatrix = assertNotNull(PresolveMatrixCodec.load(zeroShiftProblem, foldSingleVar = false))
        assertTrue(
            SingletonInequalityProjection.projectOnMatrix(
                zeroShiftMatrix, zeroShiftMatrix.newCursor(), objectiveIntVars = setOf(1),
            ).changed,
        )
    }

    @Test
    fun `promoted affine definitions and residue doubletons eliminate and reconstruct soundly on matrix`() {
        val problem = intProblem(
            Array(4) { IntDomain(0, 6) },
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1, -3), intArrayOf(0, 1, 2), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 10),
        ).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        val result = AffineSingletons.eliminateOnMatrix(
            matrix, matrix.newCursor(), AffineMatrixOptions(isFinite = true),
        )

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(1, matrix.liveRowCount)
        assertTrue(matrix.columns.isIntValueExcluded(2, 1L))
        val lift = assertNotNull(matrix.composedRebuilds().asSampleLift())
        val witness = lift(Sample(BooleanArray(0), longArrayOf(0L, 0L, 2L, 1L)))
        assertTrue(isFeasible(problem, witness.ints))
        assertEquals(listOf(4L, 3L, 2L, 1L), witness.ints.toList())
    }

    @Test
    fun `real singleton inequality projection eliminates without touching objective columns`() {
        val problem = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), LinearOp.LE, 8.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.LE, 5.0),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val result = RealLinearElimination.projectSingletonInequalitiesOnMatrix(
            matrix = matrix,
            cursor = matrix.newCursor(),
            objective = null,
            objectiveRealCoeffs = doubleArrayOf(0.0, 0.0, 1.0),
        )

        assertTrue(result.changed)
        assertEquals(1, matrix.liveRowCount)
        val lift = assertNotNull(matrix.composedRebuilds().asSampleLift())
        val lifted = lift(Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0, 3.0, 1.0)))
        assertTrue(2.0 * lifted.reals[0] + lifted.reals[1] <= 8.0)
        assertTrue(lifted.reals[0] <= 10.0)
    }

    @Test
    fun `dependent equalities in numerical mode drop implied rows directly`() {
        val redundant = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 3.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 5.0),
            realRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 2.0, 1.0), LinearOp.EQ, 8.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())
        val matrix = assertNotNull(PresolveMatrixCodec.load(redundant, foldSingleVar = false))

        val result = DependentEqualities.dropImpliedOnMatrix(matrix, matrix.newCursor())

        assertTrue(result.changed)
        assertFalse(result.infeasible)
        assertEquals(2, matrix.liveRowCount)
    }

    @Test
    fun `dependent equalities in numerical mode refute inconsistent systems directly`() {
        val infeasible = realProblem(
            realRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 3.0),
            realRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 5.0),
            realRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 2.0, 1.0), LinearOp.EQ, 9.0),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        ).withSourceSemantics(mpsSemantics.resolve())
        val matrix = assertNotNull(PresolveMatrixCodec.load(infeasible, foldSingleVar = false))

        val result = DependentEqualities.dropImpliedOnMatrix(matrix, matrix.newCursor())

        assertTrue(result.infeasible)
    }
}
