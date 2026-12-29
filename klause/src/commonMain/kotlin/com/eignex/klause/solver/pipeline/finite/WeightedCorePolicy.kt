package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import kotlin.math.abs

private const val WEIGHTED_CORE_SCALAR_MAGNITUDE = 9_007_199_254_740_991L

internal fun weightedCoreDefaultScenario(
    scenario: PortfolioScenario,
    problem: Problem,
    objective: LinearObjective?,
    options: ExecutionOptions,
    cancellation: ExecutionControl,
): PortfolioScenario {
    if (cancellation() || objective == null || scenario.cores != 1 || scenario.kind != Kind.COP ||
        scenario.engine != EngineMix.MIXED || scenario.explicitArms || options.explicitArms ||
        scenario.arms != PortfolioScenario.DEFAULT_ARMS || scenario.customArms ||
        scenario.diagnosticWorkLimit != null ||
        scenario.earlyCoreAdmission || scenario.coreRefinement != CoreRefinementMode.AUTO
    ) return scenario
    val reader = options.bound
    if (reader[ExecutionOption.coreEarly] != null || reader[ExecutionOption.coreRefinement] != null) return scenario
    if (problem.numBoolVars !in 1..WEIGHTED_CORE_COLUMNS || problem.factors.size > WEIGHTED_CORE_FACTORS ||
        problem.numIntVars != 0 || problem.numRealVars != 0 ||
        objective.boolWeightValues.size > problem.numBoolVars ||
        objective.intCoefficientValues.isNotEmpty() || objective.realCoefficientValues.isNotEmpty() ||
        objective.constant == Long.MIN_VALUE || abs(objective.constant) > WEIGHTED_CORE_SCALAR_MAGNITUDE
    ) return scenario
    var entriesLeft = WEIGHTED_CORE_ENTRIES
    var hasPseudoBoolean = false
    var allUnconditional = true
    var clausal = problem.factors.isNotEmpty()
    for (factor in problem.factors) {
        if (cancellation.stoppedAfter()) return scenario
        if (factor !is Clause) clausal = false
        val entries = when (factor) {
            is Clause -> factor.literals.size.toLong()
            is Cardinality -> factor.literals.size.toLong()
            is ReifiedCardinality -> {
                allUnconditional = false
                factor.literalCount.toLong() + 1L
            }
            is PseudoBoolean -> {
                if (factor.integerConstants == null) return scenario
                hasPseudoBoolean = true
                factor.literals.size.toLong()
            }
            is ReifiedPseudoBoolean -> {
                if (factor.integerConstants == null) return scenario
                allUnconditional = false
                factor.literals.size.toLong() + 1L
            }
            else -> return scenario
        }
        if (entries > entriesLeft) return scenario
        entriesLeft -= entries
    }
    if (hasPseudoBoolean && allUnconditional &&
        LpConfig(LpEmphasis.DEFAULT).cappedUnder(scenario.lpCeiling).resolved(LpTechnique.BOUNDING)
    ) {
        return scenario
    }
    // Bound the entire objective's absolute coefficient sum, including its constant, so the
    // early exact-integer core trial can compare scalar incumbent costs without rounding loss.
    var remaining = WEIGHTED_CORE_SCALAR_MAGNITUDE - abs(objective.constant)
    var first = 0L
    var varied = false
    for (coefficient in objective.boolWeightValues) {
        if (cancellation.stoppedAfter() || coefficient == Long.MIN_VALUE) return scenario
        val weight = abs(coefficient)
        if (weight > remaining) return scenario
        remaining -= weight
        if (weight == 0L) continue
        if (first == 0L) first = weight else if (weight != first) varied = true
    }
    if (!varied) return scenario
    // Clausal queries can probe on the persistent handle without rebuilding the propagation session.
    val refinement = if (clausal) CoreRefinementMode.AUTO else CoreRefinementMode.REASONS
    return scenario.copy(earlyCoreAdmission = true, coreRefinement = refinement)
}
