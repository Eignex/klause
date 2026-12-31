package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DualReducedCostPricingTest {

    @Test
    fun `dense carried pricing updates cached nonbasic columns and keeps uncached columns fresh`() {
        val harness = pricingHarness(
            costs = doubleArrayOf(5.0, 8.0, 11.0, 14.0, 0.0, 0.0),
            duals = doubleArrayOf(1.0, 2.0),
            basicVars = intArrayOf(4, 5),
            columnDots = { y, col ->
                when (col) {
                    0 -> y[0] + y[1]
                    1 -> 2.0 * y[0] + y[1]
                    2 -> y[0] + 3.0 * y[1]
                    3 -> 0.5 * y[0] + 2.0 * y[1]
                    4 -> y[0]
                    else -> y[1]
                }
            },
        )
        harness.pricing.prepare(carry = true)
        assertEquals(2.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(4.0, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(4.0, harness.pricing.price(harness.numerical, 2), 1e-12)

        // Pivot row rho = e_0 with dense entries for all columns; column 0 enters, column 4 (row 0) leaves.
        val row = indexedRow(2, 0 to 1.0)
        harness.setDensePivotRow(doubleArrayOf(2.0, 4.0, 1.0, 0.5, 1.0, 0.0))
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 4.0,
            epoch = 0,
            touched = -1,
            entering = 0,
            leavingRow = 0,
            leaving = 4,
            spikePivot = 2.0,
        )
        harness.applyBasisSwap(leavingRow = 0, leaving = 4, entering = 0)

        assertTrue(harness.pricing.carried)
        // step = d_0 / alpha = 2.0 / 2.0 = 1.0, y' = [2.0, 2.0].
        assertContentEquals(doubleArrayOf(2.0, 2.0), harness.duals)
        val missesBefore = harness.dotCalls
        assertEquals(0.0, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(3.0, harness.pricing.price(harness.numerical, 2), 1e-12)
        assertEquals(-1.0, harness.pricing.price(harness.numerical, 4), 1e-12)
        assertEquals(missesBefore, harness.dotCalls)
        // Uncached column 3 prices fresh against updated duals y' = [2.0, 2.0]: 14 - (0.5*2 + 2*2) = 9.
        assertEquals(9.0, harness.pricing.price(harness.numerical, 3), 1e-12)
        assertEquals(missesBefore + 1, harness.dotCalls)
    }

    @Test
    fun `dense carried pricing with low cache occupancy updates compact cached columns accurately`() {
        val n = 24
        val m = 2
        val costs = DoubleArray(n + m) { col -> if (col < n) (col + 3).toDouble() else 0.0 }
        val harness = pricingHarness(
            costs = costs,
            duals = doubleArrayOf(1.0, 0.5),
            basicVars = intArrayOf(n, n + 1),
            columnDots = { y, col -> if (col < n) y[0] + y[1] else y[col - n] },
        )
        harness.pricing.prepare(carry = true)
        // Cache only 2 of 26 columns (< 25%) to exercise the compact cached-column walk on a dense pivot row.
        assertEquals(1.5, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(2.5, harness.pricing.price(harness.numerical, 1), 1e-12)

        val entries = DoubleArray(n + m) { 1.0 }
        entries[0] = 3.0
        entries[1] = 2.0
        entries[n] = 1.0
        entries[n + 1] = 0.0
        harness.setDensePivotRow(entries)
        val row = indexedRow(m, 0 to 1.0)
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 3.0,
            epoch = 0,
            touched = -1,
            entering = 0,
            leavingRow = 0,
            leaving = n,
            spikePivot = 3.0,
        )
        harness.applyBasisSwap(leavingRow = 0, leaving = n, entering = 0)

        assertTrue(harness.pricing.carried)
        // step = 1.5 / 3.0 = 0.5, y' = [1.5, 0.5].
        assertContentEquals(doubleArrayOf(1.5, 0.5), harness.duals)
        val missesBefore = harness.dotCalls
        assertEquals(1.5, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(-0.5, harness.pricing.price(harness.numerical, n), 1e-12)
        assertEquals(missesBefore, harness.dotCalls)
        // Uncached column 10 prices fresh against y' = [1.5, 0.5]: 13.0 - (1.5 + 0.5) = 11.0.
        assertEquals(11.0, harness.pricing.price(harness.numerical, 10), 1e-12)
        assertEquals(missesBefore + 1, harness.dotCalls)
    }

    @Test
    fun `sparse carried pricing updates touched cached columns in single walk`() {
        assertSparseCarriedPricing(splitWalk = false)
    }

    @Test
    fun `sparse carried pricing updates touched cached columns in split walk`() {
        assertSparseCarriedPricing(splitWalk = true)
    }

    private fun assertSparseCarriedPricing(splitWalk: Boolean) {
        val n = 16
        val m = 2
        val costs = DoubleArray(n + m) { col -> if (col < n) (col + 4).toDouble() else 0.0 }
        val harness = pricingHarness(
            costs = costs,
            duals = doubleArrayOf(1.0, 1.0),
            basicVars = intArrayOf(n, n + 1),
            columnDots = { y, col -> if (col < n) y[0] + y[1] else y[col - n] },
        )
        harness.pricing.prepare(carry = true)
        assertEquals(2.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(3.0, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(4.0, harness.pricing.price(harness.numerical, 2), 1e-12)

        // When splitWalk is true, touch 8 columns (> m + cachedCount = 2 + 2 = 4) so the split walk runs.
        val touchedPairs = mutableListOf(0 to 2.0, 1 to 1.5, n to 1.0)
        if (splitWalk) {
            for (col in 4 until 9) touchedPairs.add(col to 0.5)
        }
        val touched = harness.setSparsePivotRow(epoch = 1, entries = touchedPairs)
        val row = indexedRow(m, 0 to 1.0)
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 2.0,
            epoch = 1,
            touched = touched,
            entering = 0,
            leavingRow = 0,
            leaving = n,
            spikePivot = 2.0,
        )
        harness.applyBasisSwap(leavingRow = 0, leaving = n, entering = 0)

        assertTrue(harness.pricing.carried)
        // step = 2.0 / 2.0 = 1.0, y' = [2.0, 1.0].
        assertContentEquals(doubleArrayOf(2.0, 1.0), harness.duals)
        val missesBefore = harness.dotCalls
        // Column 1 was touched (3.0 - 1.0 * 1.5 = 1.5); column 2 was untouched (stays 4.0).
        assertEquals(1.5, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(4.0, harness.pricing.price(harness.numerical, 2), 1e-12)
        assertEquals(-1.0, harness.pricing.price(harness.numerical, n), 1e-12)
        assertEquals(missesBefore, harness.dotCalls)
    }

    @Test
    fun `dense exact drift fallback updates prices when pivot entry bound exceeds fast budget share`() {
        assertExactDriftFallback(dense = true)
    }

    @Test
    fun `sparse exact drift fallback updates prices when pivot entry bound exceeds fast budget share`() {
        assertExactDriftFallback(dense = false)
    }

    private fun assertExactDriftFallback(dense: Boolean) {
        val harness = pricingHarness(
            costs = doubleArrayOf(5.0, 9.0, 12.0, 0.0, 0.0),
            duals = doubleArrayOf(1.0, 1.0),
            basicVars = intArrayOf(3, 4),
            columnDots = { y, col -> if (col < 3) y[0] + y[1] else y[col - 3] },
        )
        harness.pricing.prepare(carry = true)
        assertEquals(3.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(7.0, harness.pricing.price(harness.numerical, 1), 1e-12)

        val touched = if (dense) {
            harness.setDensePivotRow(doubleArrayOf(1.5, 2.0, 0.0, 1.0, 0.0))
            -1
        } else {
            harness.setSparsePivotRow(epoch = 1, entries = listOf(0 to 1.5, 1 to 2.0, 3 to 1.0))
        }
        val row = indexedRow(2, 0 to 1.0)
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = Double.POSITIVE_INFINITY,
            epoch = if (dense) 0 else 1,
            touched = touched,
            entering = 0,
            leavingRow = 0,
            leaving = 3,
            spikePivot = 1.5,
        )
        harness.applyBasisSwap(leavingRow = 0, leaving = 3, entering = 0)

        assertTrue(harness.pricing.carried)
        // step = 3.0 / 1.5 = 2.0, y' = [3.0, 1.0], d'_1 = 7.0 - 2.0 * 2.0 = 3.0.
        assertContentEquals(doubleArrayOf(3.0, 1.0), harness.duals)
        assertEquals(3.0, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(-2.0, harness.pricing.price(harness.numerical, 3), 1e-12)
    }

    @Test
    fun `dense basic column leakage above drift allowance clears carried state without mutating duals`() {
        assertBasicLeakageClearsState(dense = true)
    }

    @Test
    fun `sparse basic column leakage above drift allowance clears carried state without mutating duals`() {
        assertBasicLeakageClearsState(dense = false)
    }

    private fun assertBasicLeakageClearsState(dense: Boolean) {
        val harness = pricingHarness(
            costs = doubleArrayOf(5.0, 9.0, 0.0, 0.0),
            duals = doubleArrayOf(1.0, 2.0),
            basicVars = intArrayOf(2, 3),
            columnDots = { y, col -> if (col < 2) y[0] + y[1] else y[col - 2] },
        )
        harness.pricing.prepare(carry = true)
        assertEquals(2.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(6.0, harness.pricing.price(harness.numerical, 1), 1e-12)

        // Basic column 3 (non-leaving) carries 1e-3 leakage, well above 10 * 1e-7 = 1e-6.
        val touched = if (dense) {
            harness.setDensePivotRow(doubleArrayOf(1.0, 1.0, 1.0, 1e-3))
            -1
        } else {
            harness.setSparsePivotRow(epoch = 1, entries = listOf(0 to 1.0, 1 to 1.0, 2 to 1.0, 3 to 1e-3))
        }
        val row = indexedRow(2, 0 to 1.0)
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 1.0,
            epoch = if (dense) 0 else 1,
            touched = touched,
            entering = 0,
            leavingRow = 0,
            leaving = 2,
            spikePivot = 1.0,
        )

        assertFalse(harness.pricing.carried)
        assertContentEquals(doubleArrayOf(1.0, 2.0), harness.duals)
    }

    @Test
    fun `column overflow clears carried state without mutating duals or poisoning next epoch`() {
        val harness = pricingHarness(
            costs = doubleArrayOf(2.0, 1e308, 0.0, 0.0),
            duals = doubleArrayOf(0.0, 0.0),
            basicVars = intArrayOf(2, 3),
            columnDots = { y, col -> if (col < 2) y[0] + y[1] else y[col - 2] },
        )
        harness.pricing.prepare(carry = true)
        assertEquals(2.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(1e308, harness.pricing.price(harness.numerical, 1))

        // step = 2.0, change for column 1 is 2.0 * (-5e307) = -1e308, so value - change overflows to +Infinity.
        harness.setDensePivotRow(doubleArrayOf(1.0, -5e307, 1.0, 0.0))
        val row = indexedRow(2, 0 to 1.0)
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 5e307,
            epoch = 0,
            touched = -1,
            entering = 0,
            leavingRow = 0,
            leaving = 2,
            spikePivot = 1.0,
        )

        assertFalse(harness.pricing.carried)
        assertContentEquals(doubleArrayOf(0.0, 0.0), harness.duals)

        // A fresh epoch after clear must recover cleanly and carry subsequent pivots.
        harness.pricing.prepare(carry = true)
        assertEquals(2.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        harness.setDensePivotRow(doubleArrayOf(2.0, 0.0, 1.0, 0.0))
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 2.0,
            epoch = 0,
            touched = -1,
            entering = 0,
            leavingRow = 0,
            leaving = 2,
            spikePivot = 2.0,
        )
        assertTrue(harness.pricing.carried)
        assertContentEquals(doubleArrayOf(1.0, 0.0), harness.duals)
    }

    @Test
    fun `zero step pivot preserves cached nonbasic prices and seats leaving at zero`() {
        val harness = pricingHarness(
            costs = doubleArrayOf(3.0, 10.0, 0.0, 0.0),
            duals = doubleArrayOf(1.0, 2.0),
            basicVars = intArrayOf(2, 3),
            columnDots = { y, col -> if (col < 2) y[0] + y[1] else y[col - 2] },
        )
        harness.pricing.prepare(carry = true)
        assertEquals(0.0, harness.pricing.price(harness.numerical, 0), 1e-12)
        assertEquals(7.0, harness.pricing.price(harness.numerical, 1), 1e-12)

        harness.setDensePivotRow(doubleArrayOf(1.0, 5.0, 1.0, 0.0))
        val row = indexedRow(2, 0 to 1.0)
        harness.pricing.advance(
            row = row,
            rowNorm = 1.0,
            rowEntryBound = 5.0,
            epoch = 0,
            touched = -1,
            entering = 0,
            leavingRow = 0,
            leaving = 2,
            spikePivot = 1.0,
        )
        harness.applyBasisSwap(leavingRow = 0, leaving = 2, entering = 0)

        assertTrue(harness.pricing.carried)
        assertContentEquals(doubleArrayOf(1.0, 2.0), harness.duals)
        val missesBefore = harness.dotCalls
        assertEquals(7.0, harness.pricing.price(harness.numerical, 1), 1e-12)
        assertEquals(0.0, harness.pricing.price(harness.numerical, 2), 1e-12)
        assertEquals(missesBefore, harness.dotCalls)
    }

    @Test
    fun `dense pivot row dual simplex solve reuses carried prices and certifies exact optimum`() {
        // Every row connects all 12 structural variables, forcing dense pivot-row assembly on every pivot.
        val model = LpBuilder().apply {
            val cols = IntArray(12) { idx -> addVar(0L, 10L, cost = if (idx < 6) 1L else 5L) }
            for (r in 0 until 6) {
                val coeffs = LongArray(12) { idx -> if (idx == r) 2L else 1L }
                addRow(cols, coeffs, Relation.GE, 7L)
            }
        }.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solve())
            val certified = certifyLpResult(model, solver, result)

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertTrue(result.pivots >= 2)
            assertTrue(solver.lastMetrics.objectiveTransposeSolves < result.pivots + 1L)
            assertEquals(BigFraction.ofLong(6L), certified.lowerBound)
        }
    }

    private fun indexedRow(size: Int, vararg entries: Pair<Int, Double>): IndexedVector =
        IndexedVector(size).apply {
            for ((index, value) in entries) store(index, value)
        }

    private fun pricingHarness(
        costs: DoubleArray,
        duals: DoubleArray,
        basicVars: IntArray,
        columnDots: (DoubleArray, Int) -> Double,
    ): PricingHarness {
        val m = basicVars.size
        val n = costs.size - m
        val builder = LpBuilder()
        for (j in 0 until n) builder.addRealVar(0.0, 10.0, cost = costs[j])
        for (i in 0 until m) builder.addRealRow(intArrayOf(0), doubleArrayOf(1.0), Relation.LE, 10.0)
        val model = builder.build(Sense.MINIMIZE)
        val numerical = LpScalingView.create(model, LpScalingOptions(enabled = false))
        val basis = SimplexBasisLifecycle(m, costs.size)
        basis.status.fill(VarStatus.AT_LOWER)
        for (i in 0 until m) {
            basis.basicVar[i] = basicVars[i]
            basis.status[basicVars[i]] = VarStatus.BASIC
        }
        val workspace = SimplexWorkspace(m, costs.size)
        val observations = SimplexObservations()
        val perturbation = SimplexCostPerturbation(basis.status, observations, tieSeed = 1L)
        val work = LpWork()
        var dots = 0
        val operations = object : DualBasisOperations {
            override val updateCount: Int = 0
            override fun objectiveDuals(): DoubleArray = duals
            override fun columnProducts(values: DoubleArray): DoubleArray = DoubleArray(costs.size)
            override fun chargeColumn(column: Int) = Unit
            override fun dotColumn(values: DoubleArray, column: Int): Double {
                dots++
                return columnDots(values, column)
            }
            override fun basicValues(out: DoubleArray): DoubleArray = out
            override fun pivotalRow(row: Int): IndexedVector = IndexedVector(m)
            override fun weightFtran(pivotRow: IndexedVector): IndexedVector = IndexedVector(m)
            override fun spike(column: Int): IndexedVector = IndexedVector(m)
            override fun flipDelta(columns: IntArrayList, count: Int): IndexedVector? = null
            override fun refactorAtSafePoint(): SimplexBasisRefactor? = null
            override fun pivotalRowResidualAcceptable(row: Int): Boolean = true
            override fun recoverNumerically(): SimplexBasisRefactor = SimplexBasisRefactor.UNCHANGED
            override fun foldPivot(row: Int, entering: Int, leaving: Int): PivotFold = PivotFold.UPDATED
            override fun columnNnz(column: Int): Int = 1
            override fun sampleBoundSupport(column: Int, leavingRow: Int, enforced: BooleanArray?): TheoryProbe =
                TheoryProbe.ArithmeticDeclined
        }
        val pricing = DualReducedCostPricing(
            basis, workspace, perturbation, operations, observations, work, SIMPLEX_TOLERANCE,
        )
        return PricingHarness(basis, workspace, numerical, duals, pricing) { dots }
    }

    private class PricingHarness(
        val basis: SimplexBasisLifecycle,
        val workspace: SimplexWorkspace,
        val numerical: LpScalingView,
        val duals: DoubleArray,
        val pricing: DualReducedCostPricing,
        private val readDotCalls: () -> Int,
    ) {
        val dotCalls: Int get() = readDotCalls()

        fun setDensePivotRow(entries: DoubleArray) {
            entries.copyInto(workspace.pivotRowEntries)
        }

        fun setSparsePivotRow(epoch: Int, entries: List<Pair<Int, Double>>): Int {
            var touched = 0
            for ((col, value) in entries) {
                workspace.pivotRowEntries[col] = value
                workspace.columnEpochs[col] = epoch
                workspace.touchedColumns[touched++] = col
            }
            return touched
        }

        fun applyBasisSwap(leavingRow: Int, leaving: Int, entering: Int) {
            basis.status[leaving] = VarStatus.AT_LOWER
            basis.basicVar[leavingRow] = entering
            basis.status[entering] = VarStatus.BASIC
        }
    }
}
