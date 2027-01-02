package com.eignex.klause.solver.evidence
import com.eignex.klause.evidence.QuadraticEngineSource
import com.eignex.klause.evidence.sourceCondition
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.QuadraticEngineInvocation
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.plan.PreparedSourcePlan

internal fun PreparedSourcePlan.quadraticEngineInvocation(
    objective: QuadraticObjectiveSpec,
    sense: ObjectiveSense,
    assumptions: Assumptions,
): QuadraticEngineInvocation? {
    if (!assumptions.deductions.isEmpty || assumptions.bools.keys.any { it !in 0 until sourceBoolCount } ||
        assumptions.ints.keys.any { it !in 0 until sourceIntCount }
    ) return null
    val source = when (val original = originalSource) {
        is Problem -> QuadraticEngineSource.ExactIr(original)
        is PolynomialRealProblem -> QuadraticEngineSource.Polynomial(original)
        is NonlinearIntegerProblem -> QuadraticEngineSource.NonlinearInteger(original)
        else -> return null
    }
    val affine = this.objective?.takeIf {
        it.realCoefficientValues.all { coefficient -> coefficient.isFinite() } &&
            sense == if (maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    }?.takeIf { objective == it.toQuadraticObjectiveSpec() }
    return QuadraticEngineInvocation(source, objective, sense, assumptions.sourceCondition(), affine)
}
