package com.eignex.klause.cli.driver

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.result.LpStats
import com.eignex.util.numbers.BigFraction

// maximize is the original goal direction; the objective already negates for it, so reported values
// are sign-corrected here.
internal fun linearSolvable(
    problem: Problem,
    objective: LinearObjectiveSpec?,
    maximize: Boolean,
    render: (Sample) -> String,
    definedVars: IntArray = IntArray(0),
    boolFolds: List<BoolFoldDefinition> = emptyList(),
    routingLpStats: LpStats = LpStats(),
    routingElapsedMs: Long = 0L,
): Solvable = linearSolvable(
    problem,
    objective?.toLinearObjective(),
    maximize,
    render,
    definedVars,
    boolFolds,
    routingLpStats,
    routingElapsedMs,
)

internal fun linearSolvable(
    problem: Problem,
    objective: LinearObjective?,
    maximize: Boolean,
    render: (Sample) -> String,
    definedVars: IntArray = IntArray(0),
    boolFolds: List<BoolFoldDefinition> = emptyList(),
    routingLpStats: LpStats = LpStats(),
    routingElapsedMs: Long = 0L,
    searchHints: SearchHints? = null,
    preparedRoute: SourceProblemRoute.Finite? = null,
): Solvable {
    // Unit folds preserve literal moves. Wider folds derive from priced inputs;
    // excluding unpriced feasibility structure can stall constraint repair.
    val derivedFolds = if (objective == null) emptyList() else foldsOverObjectiveVars(boolFolds, objective)
    val sweep = DefinitionalSweep.infer(problem, definedVars, derivedFolds)
    if (objective == null) {
        return Solvable(
            problem = problem, optimize = false, maximize = false,
            lsObjective = null, linearObjective = null, objVarId = null,
            definitionalSweep = sweep,
            render = render, objectiveValue = null,
            routingLpStats = routingLpStats,
            routingElapsedMs = routingElapsedMs,
            searchHints = searchHints,
            preparedRoute = preparedRoute,
        )
    }
    // The gradient view reads every fold: evaluating through one never excludes its indicator from search.
    val objSweep = if (boolFolds.isEmpty()) {
        sweep
    } else {
        DefinitionalSweep.infer(problem, definedVars, boolFolds)
    }
    val continuous = objective.continuousObjectiveValue(maximize)
    val exactObjective: ((Sample) -> BigFraction)? = if (continuous == null) {
        { s -> objective.evaluateExact(s).let { if (maximize) it.negated() else it } }
    } else null
    return Solvable(
        problem = problem,
        optimize = true,
        maximize = maximize,
        // Null when no objective term is functionally defined; LS then descends the linear objective.
        lsObjective = functionalObjectiveFor(objective, objSweep),
        linearObjective = objective,
        objVarId = objective.singleIntObjective()?.varId,
        definitionalSweep = sweep,
        render = render,
        objectiveValue = if (continuous == null) {
            { s -> objective.evaluateLong(s).let { if (maximize) -it else it } }
        } else null,
        continuousObjectiveValue = continuous,
        routingLpStats = routingLpStats,
        routingElapsedMs = routingElapsedMs,
        searchHints = searchHints,
        preparedRoute = preparedRoute,
        exactObjectiveValue = exactObjective,
    )
}

// Null when no continuous column carries cost. evaluate reads real values that only a leaf whose
// residual LP resolved them carries; a reported solution is such a leaf.
private fun LinearObjective.continuousObjectiveValue(maximize: Boolean): ((Sample) -> Double)? {
    if (realCoefficients.none { it != 0.0 }) return null
    return { s -> evaluate(s).let { if (maximize) -it else it } }
}

private fun foldsOverObjectiveVars(
    folds: List<BoolFoldDefinition>,
    objective: LinearObjective,
): List<BoolFoldDefinition> {
    if (folds.isEmpty()) return folds
    val bw = objective.boolWeights
    fun isObjectiveVar(v: Int) = v in bw.indices && bw[v] != 0L
    return folds.filter { spec ->
        val literals = spec.lits
        literals.size == 1 || literals.all { isObjectiveVar(Lit.variable(it)) }
    }
}

// The coefficients already encode the maximize sign, so the functional objective minimizes them.
private fun functionalObjectiveFor(objective: LinearObjective, sweep: DefinitionalSweep?): IncrementalObjective? {
    if (sweep == null) return null
    val ic = objective.intCoefficients
    val terms = ic.indices.filter { ic[it] != 0L }.toIntArray()
    val coeffs = LongArray(terms.size) { ic[terms[it]] }
    val bw = objective.boolWeights
    val boolTerms = bw.indices.filter { bw[it] != 0L }.toIntArray()
    val boolCoeffs = LongArray(boolTerms.size) { bw[boolTerms[it]] }
    if (terms.isEmpty() && boolTerms.isEmpty()) return null
    return sweep.functionalObjective(terms, coeffs, objective.constant, minimize = true, boolTerms, boolCoeffs)
}
