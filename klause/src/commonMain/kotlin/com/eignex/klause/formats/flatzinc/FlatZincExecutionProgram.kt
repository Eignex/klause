package com.eignex.klause.formats.flatzinc

import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.minimizeBool
import com.eignex.klause.solver.objective.minimizeInt

/** Build the minimize-oriented objective for a FlatZinc solve directive. */
fun FlatZincProgram.linearObjective(): LinearObjective? {
    val column = objectiveColumn(solve) ?: return null
    val objective = when (column.kind) {
        SolveDirective.ObjKind.Float ->
            LinearObjective(realCoefficients = DoubleArray(problem.numRealVars).also { it[column.varId] = 1.0 })
        SolveDirective.ObjKind.Bool -> problem.minimizeBool(column.varId)
        SolveDirective.ObjKind.Int -> problem.minimizeInt(column.varId)
    }
    return if (solve is SolveDirective.Maximize) objective.negated() else objective
}
