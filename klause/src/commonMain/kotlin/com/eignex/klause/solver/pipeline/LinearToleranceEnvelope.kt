package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// The source with every side moved outward by the slack acceptance gives it: a bound by the absolute tolerance, and
// row `i` by the absolute tolerance on its equilibrated scale, `absolute * 2^-p(i)`.
internal fun LinearSourceProblem.absoluteToleranceEnvelope(stop: ExecutionControl): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    require(policy.relative == SemanticRational.ZERO) {
        "linear tolerance envelopes require zero relative feasibility tolerance"
    }
    if (stop()) return null
    if (policy.isExact) return this
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    val scale = toleranceRowScale(stop) ?: return null
    fun shifted(value: SemanticRational?, upper: Boolean, slack: BigFraction): SemanticRational? = value?.let {
        val bound = BigFraction.of(it.numerator, it.denominator) + if (upper) slack else slack.negated()
        SemanticRational.of(bound.num, bound.den)
    }
    val variables = variableValues.map {
        stop.charge(1L)
        if (stop()) return null
        it.copy(lower = shifted(it.lower, false, absolute), upper = shifted(it.upper, true, absolute))
    }
    val rows = rowValues.mapIndexed { index, row ->
        stop.charge(1L + row.termValues.size)
        if (stop()) return null
        val slack = scale.absoluteSlack(absolute, scale.exponent(index))
        LinearSourceRow(row.termValues, shifted(row.lower, false, slack), shifted(row.upper, true, slack),
            row.indicator)
    }
    if (stop()) return null
    // The widened sides already state the accepted set; a second feasibility band would enlarge it again.
    val interpretation = EffectiveSourceSemantics(semantics.declared,
        semantics.effective.copy(feasibilityTolerance = SourceTolerance()), usesFeasibilityEnvelope = true)
    return LinearSourceProblem(variables, rows, objective, interpretation)
}
