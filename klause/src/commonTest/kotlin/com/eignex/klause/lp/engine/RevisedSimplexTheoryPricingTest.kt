package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.BasisUpdate
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.serialArithmeticSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RevisedSimplexTheoryPricingTest {
    @Test
    fun `a containing quota should stop pricing independently of cancellation polling`() {
        var charged = 0L
        val polling = StopPolling(8192).apply { rearm() }
        val source = serialArithmeticSource(ExecutionControl.Never, { (1L - charged).coerceAtLeast(0L) }) {
            charged += it
        }
        val token = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val stopPolling get() = polling
            override val accounting = WorkMeter { charged += it }
            override val admission get() = source
        }
        val updates = ArrayList<Int>()
        val simplex = RevisedSimplex(
            disturbedSupportModel(),
            cancellation = token,
            basisSolverFactory = recordingFactory(updates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
        )

        val result = assertNotNull(simplex.solve())

        assertFalse(result.optimal)
        assertEquals(1, simplex.lastTheoryPricingResourceStops)
        assertTrue(updates.isEmpty())
        assertTrue(charged > 0L)
    }

    @Test
    fun `theory pricing should prefer less transformed non-free support`() {
        val model = disturbedSupportModel()
        val defaultUpdates = ArrayList<Int>()
        val theoryUpdates = ArrayList<Int>()
        val baseline = RevisedSimplex(
            model,
            basisSolverFactory = recordingFactory(defaultUpdates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.LARGEST_PIVOT),
        )
        val candidate = RevisedSimplex(
            model,
            basisSolverFactory = recordingFactory(theoryUpdates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
        )

        val baselineResult = assertNotNull(baseline.solve())
        val candidateResult = assertNotNull(candidate.solve())

        assertEquals(0, defaultUpdates.first())
        assertEquals(1, theoryUpdates.first())
        assertEquals(0L, candidate.lastMetrics.objectiveTransposeSolves)
        assertSourceFeasible(baselineResult)
        assertSourceFeasible(candidateResult)
    }

    @Test
    fun `warm transformed support should outrank source sparsity and ignore free basics`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val minusOne = ExactLpNumber.of(-1L)
        val box = ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(10L)))
        val fixed = ExactLpBounds(ExactLpSide(zero), ExactLpSide(zero))
        val boundedBasic = 0
        val freeBasic = 1
        val sparseCandidate = 2
        val transformedCandidate = 3
        val source = ExactLpModel(
            listOf(
                listOf(ExactLpEntry(0, one), ExactLpEntry(2, one)),
                listOf(ExactLpEntry(0, one), ExactLpEntry(1, one)),
                listOf(ExactLpEntry(0, minusOne)),
                listOf(ExactLpEntry(1, one), ExactLpEntry(2, minusOne)),
            ),
            listOf(minusOne, zero, minusOne),
            listOf(ExactLpColumn(box), ExactLpColumn(ExactLpBounds()), ExactLpColumn(box), ExactLpColumn(box)) +
                List(3) { ExactLpColumn(fixed) },
            List(3) { ExactLpRow() },
            ExactLpObjective(List(7) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val warm = Basis(
            intArrayOf(boundedBasic, freeBasic, model.slackCol(2)),
            arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.AT_LOWER) +
                arrayOf(VarStatus.FIXED, VarStatus.FIXED, VarStatus.BASIC),
            captureEligible = false,
        )
        val defaultUpdates = ArrayList<Int>()
        val theoryUpdates = ArrayList<Int>()
        val baseline = RevisedSimplex(
            model,
            basisSolverFactory = recordingFactory(defaultUpdates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.LARGEST_PIVOT),
        )
        val theory = RevisedSimplex(
            model,
            basisSolverFactory = recordingFactory(theoryUpdates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
        )

        assertTrue(assertNotNull(baseline.solve(warm)).warmStarted)
        assertTrue(assertNotNull(theory.solve(warm)).warmStarted)

        assertEquals(sparseCandidate, defaultUpdates.first())
        assertEquals(transformedCandidate, theoryUpdates.first())
        assertEquals(transformedCandidate, theory.lastTheorySelectedColumn)
    }

    @Test
    fun `a magnitude floor should fall back to ordinary Harris selection`() {
        val b = LpBuilder()
        val x0 = b.addRealVar(0.0, 2e8)
        val x1 = b.addRealVar(0.0, 2e8)
        b.addRealRow(intArrayOf(x0, x1), doubleArrayOf(5e-7, 4e-7), Relation.GE, 1.0)
        val model = b.build(Sense.MINIMIZE)
        val baselineUpdates = ArrayList<Int>()
        val theoryUpdates = ArrayList<Int>()
        val baseline = RevisedSimplex(
            model,
            basisSolverFactory = recordingFactory(baselineUpdates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.LARGEST_PIVOT),
            scalingOptions = LpScalingOptions(enabled = false),
        )
        val theory = RevisedSimplex(
            model,
            basisSolverFactory = recordingFactory(theoryUpdates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
            scalingOptions = LpScalingOptions(enabled = false),
        )

        assertNotNull(baseline.solve())
        assertNotNull(theory.solve())

        assertEquals(baselineUpdates.first(), theoryUpdates.first())
        assertEquals(1, theory.lastTheoryPricingDeclines)
        assertEquals(0, theory.lastTheoryPricingSamples)
    }

    @Test
    fun `capped sampling should accept an update with a freshly prepared spike`() {
        val b = LpBuilder()
        val columns = IntArray(12) { b.addVar(0L, 10L) }
        b.addRow(columns, LongArray(columns.size) { 1L }, Relation.GE, 1L)
        val checked = ArrayList<Int>()
        val simplex = RevisedSimplex(
            b.build(Sense.MINIMIZE),
            basisSolverFactory = recordingFactory(checked, requireFreshSpike = true),
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
        )

        assertNotNull(simplex.solve())

        assertEquals(8, simplex.lastTheoryPricingSamples)
        assertEquals(1, checked.size)
        assertTrue(simplex.lastTheoryPricingWorkOps > simplex.lastTheoryPricingEstimatedFtranWorkOps)
    }

    @Test
    fun `cancellation before the first probe should preserve the current iterate`() {
        var polls = 0
        val updates = ArrayList<Int>()
        val simplex = RevisedSimplex(
            disturbedSupportModel(),
            cancellation = ExecutionControl { ++polls == 2 },
            basisSolverFactory = recordingFactory(updates),
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
        )

        val result = assertNotNull(simplex.solve())

        assertFalse(result.optimal)
        assertEquals(0, simplex.lastTheoryPricingSamples)
        assertEquals(1, simplex.lastTheoryPricingResourceStops)
        assertTrue(updates.isEmpty())
        assertNull(simplex.infeasibleBasis)
    }

    @Test
    fun `a failed sample should fall back to ordinary Harris`() {
        var ftrans = 0
        val updates = ArrayList<Int>()
        val simplex = RevisedSimplex(
            disturbedSupportModel(),
            basisSolverFactory = { matrix ->
                val delegate = KotlinBasisSolver(matrix)
                object : BasisSolver by delegate {
                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        ftrans++
                        if (ftrans == 2) throw BasisArithmeticException("sample decline")
                        delegate.ftran(x, expectedDensity)
                    }

                    override fun update(
                        pivotRow: Int,
                        entering: Int,
                        spike: IndexedVector,
                        pivotEta: IndexedVector?,
                    ): BasisUpdate {
                        updates += entering
                        return delegate.update(pivotRow, entering, spike, pivotEta)
                    }
                }
            },
            pricing = LpPricingOptions(LpZeroObjectivePricing.MIN_BOUND_SUPPORT, 7L),
        )

        assertNotNull(simplex.solve())

        assertEquals(1, simplex.lastTheoryPricingDeclines)
        assertTrue(updates.isNotEmpty())
    }

    @Test
    fun `nonzero objective adoption should disable minimum bound support pricing`() {
        val source = exactCoverModel()
        val trail = LpBoundTrail(source)
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { simplex ->
            assertNotNull(simplex.solve())
            val one = ExactLpNumber.of(1L)
            val zero = ExactLpNumber.of(0L)
            val objective = ExactLpObjective(listOf(one, ExactLpNumber.of(2L), zero))
            assertTrue(trail.replaceObjective(objective))
            assertTrue(simplex.adopt(trail.state, ExecutionControl.Never))
            val current = assertNotNull(simplex.resolveBounds())

            assertEquals(0, simplex.lastTheoryPricingAttempts)
            val certified = certifyLpResult(assertNotNull(trail.state.toWorkingModel()), simplex, current)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(listOf(BigFraction.ONE, BigFraction.ZERO), certified.exactPrimal)
        }
    }

    private fun disturbedSupportModel(): LpModel {
        val b = LpBuilder()
        val x = IntArray(4) { b.addVar(0L, 10L) }
        b.addRow(intArrayOf(x[0], x[1], x[2]), longArrayOf(1L, 1L, 1L), Relation.GE, 1L)
        b.addRow(intArrayOf(x[0], x[2], x[3]), longArrayOf(1L, 1L, 1L), Relation.GE, 1L)
        b.addRow(intArrayOf(x[0], x[3]), longArrayOf(1L, 1L), Relation.GE, 1L)
        return b.build(Sense.MINIMIZE)
    }

    private fun exactCoverModel(): ExactLpModel {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val minusOne = ExactLpNumber.of(-1L)
        val box = ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(10L)))
        return ExactLpModel(
            listOf(
                listOf(ExactLpEntry(0, minusOne)),
                listOf(ExactLpEntry(0, minusOne)),
            ),
            listOf(minusOne),
            listOf(ExactLpColumn(box), ExactLpColumn(box), ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(zero, zero, zero)),
        )
    }

    private fun recordingFactory(
        updates: MutableList<Int>,
        requireFreshSpike: Boolean = false,
    ): (com.eignex.klause.simplex.basis.SparseCscMatrix) -> BasisSolver = { matrix ->
        val delegate = KotlinBasisSolver(matrix)
        object : BasisSolver by delegate {
            private var lastForward: IndexedVector? = null

            override fun ftran(x: IndexedVector, expectedDensity: Double) {
                delegate.ftran(x, expectedDensity)
                lastForward = x
            }

            override fun update(
                pivotRow: Int,
                entering: Int,
                spike: IndexedVector,
                pivotEta: IndexedVector?,
            ): BasisUpdate {
                if (requireFreshSpike) assertTrue(lastForward === spike)
                updates += entering
                return delegate.update(pivotRow, entering, spike, pivotEta)
            }
        }
    }

    private fun assertSourceFeasible(result: FloatLpResult) {
        val x = result.primal
        assertTrue(x.all { it in -1e-7..10.0000001 })
        assertTrue(x[0] + x[1] + x[2] >= 1.0 - 1e-7)
        assertTrue(x[0] + x[2] + x[3] >= 1.0 - 1e-7)
        assertTrue(x[0] + x[3] >= 1.0 - 1e-7)
    }
}
