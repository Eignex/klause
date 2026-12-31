package com.eignex.klause.presolve

import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.presolve.structural.CompactFactorExpansion
import com.eignex.klause.presolve.structural.ExpansionOutcome
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class PresolveTuningTest {
    @Test
    fun `compact factor expansion should honor compact expansion table cap for conflict tables`() {
        val conflict = ConflictTable(intArrayOf(0, 1), longArrayOf(1, 2), longArrayOf(1, 2))
        val problem = intProblem(arrayOf(IntDomain(1, 2), IntDomain(1, 2)), conflict).bake()

        val capped = assertNotNull(
            PresolveMatrixCodec.loadFinite(
                problem,
                tuning = PresolveTuning.DEFAULT.copy(compactExpansionTableCap = 0L),
            ),
        )
        val cappedScan = PresolveScan(ExecutionControl.Never)
        assertEquals(
            ExpansionOutcome.SKIPPED,
            CompactFactorExpansion.expandOnMatrix(capped, 0, conflict, cappedScan),
        )

        val expanded = assertNotNull(PresolveMatrixCodec.loadFinite(problem))
        val expandedScan = PresolveScan(ExecutionControl.Never)
        assertEquals(
            ExpansionOutcome.EXPANDED,
            CompactFactorExpansion.expandOnMatrix(expanded, 0, conflict, expandedScan),
        )
    }
}
