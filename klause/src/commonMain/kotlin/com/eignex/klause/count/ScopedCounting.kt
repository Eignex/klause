package com.eignex.klause.count

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import kotlin.coroutines.cancellation.CancellationException

internal fun BakedProblem.countingScope(
    assumptions: Assumptions,
    cancellation: ExecutionControl = ExecutionControl.Never,
): BakedProblem {
    if (assumptions.isEmpty && assumptions.deductions.isEmpty) return this
    val conditioned = conditionedRoot(assumptions, cancellation)
    // Hashing rebuilds source rows, so Boolean restrictions must survive outside the root cache.
    val deductions = conditioned.rootDeductions as? PropagationResult.Implied ?: return conditioned
    val pins = Array(deductions.boolKeys.size) {
        Clause(intArrayOf(Lit.make(deductions.boolKeys[it], deductions.boolValues[it])))
    }
    return conditioned.withFactors(
        newFactors = conditioned.factors + pins,
        newImpliedFactorMask = conditioned.impliedFactorMask?.let { it + BooleanArray(pins.size) },
    ).bake(cancellation)
}

internal fun BakedProblem.countingScopeOrNull(
    assumptions: Assumptions,
    cancellation: ExecutionControl,
): BakedProblem? {
    if (assumptions.isEmpty && assumptions.deductions.isEmpty) return this
    if (cancellation()) return null
    val scoped = try {
        countingScope(assumptions, cancellation)
    } catch (_: CancellationException) {
        return null
    }
    return if (cancellation()) null else scoped
}

internal fun SamplingConfig.withEffectiveCancellation(other: ExecutionControl): SamplingConfig {
    val combined = when {
        other === ExecutionControl.Never -> cancellation
        cancellation === ExecutionControl.Never -> other
        cancellation.accounting == null && other.accounting != null -> other.includingStop(cancellation)
        else -> cancellation.includingStop(other)
    }
    return if (combined === cancellation) this else copy(cancellation = combined)
}

internal fun BakedProblem.scopedApproximateCount(assumptions: Assumptions, config: ApproxCountConfig): Count {
    val scoped = countingScopeOrNull(assumptions, config.cancellation)
        ?: return undecidedApproxCount.copy(semantics = semantics)
    return if (scoped.rootDeductions is PropagationResult.Unsat) zeroCount.copy(semantics = scoped.semantics)
    else ApproxMC.run(scoped, config)
}

internal fun BakedProblem.scopedExactCount(assumptions: Assumptions, config: ExactCountConfig): Sequence<Count> =
    sequence {
        val scoped = countingScopeOrNull(assumptions, config.cancellation)
        if (scoped == null) {
            yield(
                AnytimeCounter.traverse(this@scopedExactCount, config, CountCheckBudget(0L))
                    .first()
                    .snapshot(this@scopedExactCount),
            )
        } else if (scoped.rootDeductions is PropagationResult.Unsat) {
            yield(zeroCount.copy(semantics = scoped.semantics))
        } else {
            yieldAll(AnytimeCounter.run(scoped, config))
        }
    }

internal fun BakedProblem.scopedCount(assumptions: Assumptions, config: CountConfig): Count {
    val scoped = countingScopeOrNull(assumptions, config.cancellation)
        ?: return AnytimeCounter.traverse(this, config.toExactConfig(), CountCheckBudget(0L))
            .first()
            .snapshot(this)
    if (scoped.rootDeductions is PropagationResult.Unsat) return zeroCount.copy(semantics = scoped.semantics)
    return combineCounts(AnytimeCounter.run(scoped, config.toExactConfig()).last(), config.cancellation) {
        ApproxMC.run(scoped, config.toApproxConfig())
    }
}

internal fun BakedProblem.accurateSamples(assumptions: Assumptions, config: SamplingConfig): Sequence<Sample> =
    sequence {
        val scoped = countingScopeOrNull(assumptions, config.cancellation)
            ?: throw SamplingStoppedException(SamplingStopReason.CountUndecided)
        if (scoped.rootDeductions is PropagationResult.Unsat) return@sequence
        yieldAll(UniGen.samples(scoped, config))
    }

private val zeroCount = Count(0L, 0L, 0L, exact = true, confidence = 1.0)
private val undecidedApproxCount = Count(0L, 0L, Long.MAX_VALUE, exact = false, confidence = 0.0)

internal fun combineCounts(
    proven: Count,
    cancellation: ExecutionControl = ExecutionControl.Never,
    approximate: () -> Count,
): Count {
    if (proven.exact || cancellation()) return proven
    val approx = approximate()
    val provenPolicy = proven.semantics
    val approximatePolicy = approx.semantics
    if (provenPolicy != null && approximatePolicy != null) {
        require(provenPolicy.declared == approximatePolicy.declared &&
            provenPolicy.effective == approximatePolicy.effective
        ) { "count bounds belong to different source interpretations" }
    }
    val semantics = provenPolicy?.takeIf { approximatePolicy != null }
    val lower = maxOf(proven.lower, approx.lower)
    val upper = maxOf(lower, minOf(proven.upper, approx.upper))
    return Count(
        estimate = approx.estimate.coerceIn(lower, upper),
        lower = lower,
        upper = upper,
        exact = approx.exact,
        confidence = approx.confidence,
        semantics = semantics,
    )
}
