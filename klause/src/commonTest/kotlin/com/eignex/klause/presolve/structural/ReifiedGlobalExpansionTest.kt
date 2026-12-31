package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.factor.table.TupleTable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class ReifiedGlobalExpansionTest {
    @Test
    fun `a false support table should forbid its written rows`() = assertOpposite(negative = false)

    @Test
    fun `a false conflict table should allow only its written rows`() = assertOpposite(negative = true)

    private fun assertOpposite(negative: Boolean) {
        val xs = intArrayOf(0, 1)
        val rows = longArrayOf(0, 0, 1, 0, 0, 1)
        val relation = if (negative) ConflictTable(xs, rows) else Table(xs, rows)
        val factor = Reified(0, relation)
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0, 1) },
            factors = arrayOf(factor),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem.bake(), foldSingleVar = false))
        matrix.pinBool(0, false)

        ReifiedGlobalExpansion.expandOnMatrix(matrix, 0, factor, PresolveScan(ExecutionControl.Never))

        val result = assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.filterIsInstance<TupleTable>()
        val opposite = result.single()
        if (relation is Table) assertIs<ConflictTable>(opposite) else assertIs<Table>(opposite)
        assertContentEquals(rows, opposite.tuples)
    }
}
