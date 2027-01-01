package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.ClauseEliminationResult
import com.eignex.klause.backtrack.ClausePrimalEliminator
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
object PresolveClauseEliminator : ClausePrimalEliminator {
    override fun eliminate(problem: Problem, control: ExecutionControl): ClauseEliminationResult? {
        val matrix = PresolveMatrixCodec.load(
            problem, control = control, foldSingleVar = false, seedUnitClauses = false,
        ) ?: return null
        val cursor = matrix.newCursor()
        for (round in 0 until 2) {
            if (control()) return null
            val res = BoundedVariableElimination.eliminateOnMatrix(matrix, cursor, control = control)
            if (res.infeasible || matrix.infeasible) return ClauseEliminationResult.Infeasible
            if (!res.changed) break
        }
        if (control()) return null
        val rebuild = matrix.composedRebuilds()
        val reduced = PresolveMatrixCodec.materialize(matrix, control) ?: return null
        return ClauseEliminationResult.Reduced(reduced, rebuild::rebuildInto)
    }
}
