package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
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
    fun `conflict table expansion should budget cells and skip wide binary products`() {
        val fixedCount = 1_008
        val binaryCount = 16
        val arity = fixedCount + binaryCount
        val domains = Array(arity) { if (it < fixedCount) IntDomain(0, 0) else IntDomain(0, 1) }
        val conflict = ConflictTable(IntArray(arity) { it }, LongArray(arity))
        val problem = intProblem(domains, conflict).bake()
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))

        val outcome = CompactFactorExpansion.expandOnMatrix(
            matrix, 0, conflict, PresolveScan(ExecutionControl.Never),
        )

        assertEquals(ExpansionOutcome.SKIPPED, outcome)
        val materialized = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertIs<ConflictTable>(materialized.factors.single())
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
