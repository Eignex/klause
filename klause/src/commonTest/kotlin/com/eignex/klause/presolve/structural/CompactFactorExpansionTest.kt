package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.PresolveTuning
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class CompactFactorExpansionTest {

    @Test
    fun `conflict table expansion should keep sparse values in tuple order across gaps`() {
        val sparse = RunsDomain(-2L, 90_001L, longArrayOf(-2, -1, 90_000, 90_001))
        val conflict = ConflictTable(intArrayOf(0, 1), longArrayOf(-1, 0, 90_000, 1))
        val problem = intProblem(conflict, sparse, IntDomain(0, 1)).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        CompactFactorExpansion.expandOnMatrix(matrix, 0, conflict, PresolveScan(ExecutionControl.Never))

        val table = assertIs<Table>(assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.single())
        assertContentEquals(longArrayOf(-2, 0, -2, 1, -1, 1, 90_000, 0, 90_001, 0, 90_001, 1), table.tuples)
    }

    @Test
    fun `bin packing expansion should constrain the shared bin after a gap`() {
        val sparse = RunsDomain(1L, 90_001L, longArrayOf(1, 2, 90_000, 90_001))
        val packing = BinPacking(intArrayOf(0, 1), longArrayOf(2, 2), capacity = 3)
        val problem = intProblem(packing, sparse, IntDomain(90_001, 90_002)).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        CompactFactorExpansion.expandOnMatrix(matrix, 0, packing, PresolveScan(ExecutionControl.Never))

        val rows = assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.filterIsInstance<Linear>()
        assertEquals(listOf(90_001L, 90_001L), rows.filter { it.isEquivalent }.map { it.integerConstants?.bound })
    }

    @Test
    fun `conflict table expansion should handle deep fixed prefix without overflowing the stack`() {
        val fixedCount = 50_000
        val arity = fixedCount + 2
        val domains = Array(arity) { if (it < fixedCount) IntDomain(0, 0) else IntDomain(0, 1) }
        val conflict = ConflictTable(IntArray(arity) { it }, LongArray(arity))
        val problem = intProblem(domains, conflict).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        val outcome = CompactFactorExpansion.expandOnMatrix(
            matrix, 0, conflict, PresolveScan(ExecutionControl.Never),
        )

        assertEquals(ExpansionOutcome.EXPANDED, outcome)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        val table = assertIs<Table>(materialized.factors.single())
        assertContentEquals(intArrayOf(fixedCount, fixedCount + 1), table.xs)
        assertContentEquals(longArrayOf(0, 1, 1, 0, 1, 1), table.tuples)
    }

    @Test
    fun `conflict table expansion should skip when emitted cells exceed the table cap`() {
        val tuning = PresolveTuning.DEFAULT.copy(compactExpansionTableCap = 8L)
        val threeBinary = ConflictTable(intArrayOf(0, 1, 2), longArrayOf(0, 0, 0))
        val threeProblem = intProblem(Array(3) { IntDomain(0, 1) }, threeBinary).bake()
        val threeMatrix = assertNotNull(
            PresolveMatrixCodec.loadFinite(threeProblem, foldSingleVar = false, tuning = tuning),
        )

        val outcome = CompactFactorExpansion.expandOnMatrix(
            threeMatrix, 0, threeBinary, PresolveScan(ExecutionControl.Never),
        )

        assertEquals(ExpansionOutcome.SKIPPED, outcome)
    }

    @Test
    fun `conflict table expansion should expand when emitted cells fit the table cap`() {
        val tuning = PresolveTuning.DEFAULT.copy(compactExpansionTableCap = 8L)
        val twoBinary = ConflictTable(intArrayOf(0, 1), longArrayOf(0, 0))
        val twoProblem = intProblem(Array(2) { IntDomain(0, 1) }, twoBinary).bake()
        val twoMatrix = assertNotNull(
            PresolveMatrixCodec.loadFinite(twoProblem, foldSingleVar = false, tuning = tuning),
        )

        val outcome = CompactFactorExpansion.expandOnMatrix(
            twoMatrix, 0, twoBinary, PresolveScan(ExecutionControl.Never),
        )

        assertEquals(ExpansionOutcome.EXPANDED, outcome)
    }
}
