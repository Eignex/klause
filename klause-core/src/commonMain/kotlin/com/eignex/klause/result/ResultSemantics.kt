package com.eignex.klause.result

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.requireMatchingSemantics

@InternalKlauseApi
fun SolveResult.withSourceSemantics(semantics: EffectiveSourceSemantics): SolveResult {
    requireMatchingSemantics("result", this.semantics, semantics)
    if (this is SolveResult.Sat) requireMatchingSemantics("result", assignment.semantics, semantics)
    if (this.semantics === semantics) return this
    return when (this) {
        is SolveResult.Sat -> copy(semantics = semantics)
        is SolveResult.Unsat -> copy(semantics = semantics)
        is SolveResult.Unknown -> copy(semantics = semantics)
    }
}

@InternalKlauseApi
fun SampleResult.withSourceSemantics(semantics: EffectiveSourceSemantics): SampleResult {
    requireMatchingSemantics("result", this.semantics, semantics)
    if (this is SampleResult.Found) requireMatchingSemantics("result", sample.semantics, semantics)
    if (this.semantics === semantics) return this
    return when (this) {
        is SampleResult.Found -> copy(semantics = semantics)
        is SampleResult.Infeasible -> copy(semantics = semantics)
        is SampleResult.Unknown -> copy(semantics = semantics)
    }
}

@InternalKlauseApi
fun MinimizeResult.withSourceSemantics(semantics: EffectiveSourceSemantics): MinimizeResult {
    requireMatchingSemantics("result", this.semantics, semantics)
    if (this is MinimizeResult.WithSample) requireMatchingSemantics("result", sample.semantics, semantics)
    if (this.semantics === semantics) return this
    return when (this) {
        is MinimizeResult.Optimal -> copy(semantics = semantics)
        is MinimizeResult.BestFound -> copy(semantics = semantics)
        is MinimizeResult.Unbounded -> copy(semantics = semantics)
        is MinimizeResult.Infeasible -> copy(semantics = semantics)
        is MinimizeResult.Unknown -> copy(semantics = semantics)
    }
}

@InternalKlauseApi
fun MinimizeResult.WithSample.withSourceSemantics(
    semantics: EffectiveSourceSemantics,
): MinimizeResult.WithSample = (this as MinimizeResult).withSourceSemantics(semantics) as MinimizeResult.WithSample

@InternalKlauseApi
fun SatisfyResult.withSourceSemantics(semantics: EffectiveSourceSemantics): SatisfyResult {
    requireMatchingSemantics("result", this.semantics, semantics)
    if (this is SatisfyResult.Sat) requireMatchingSemantics("result", sample.semantics, semantics)
    if (this.semantics === semantics) return this
    return when (this) {
        is SatisfyResult.Sat -> copy(semantics = semantics)
        is SatisfyResult.UnsatUnderAssumptions -> copy(semantics = semantics)
        is SatisfyResult.GloballyUnsat -> copy(semantics = semantics)
        is SatisfyResult.Unknown -> copy(semantics = semantics)
    }
}
