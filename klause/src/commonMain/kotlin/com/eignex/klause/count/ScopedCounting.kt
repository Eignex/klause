package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackRelaxationProvider
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.collections.IntArrayList
import kotlin.coroutines.cancellation.CancellationException
import kotlin.random.Random

internal fun BakedProblem.countingScope(
    assumptions: Assumptions,
    cancellation: ExecutionControl = ExecutionControl.Never,
): BakedProblem {
    if (assumptions.isEmpty && assumptions.deductions.isEmpty) return this
    val conditioned = conditionedRoot(assumptions, cancellation)
    // Hashing rebuilds source rows, so Boolean restrictions must survive outside the root cache.
    val deductions = conditioned.rootDeductions as? PropagationResult.Implied ?: return conditioned
    val pins = List(deductions.boolKeys.size) {
        Clause(intArrayOf(Lit.make(deductions.boolKeys[it], deductions.boolValues[it])))
    }
    return conditioned.withAppendedFactors(pins).bake(cancellation)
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

internal class Counting(
    private val problem: BakedProblem,
    private val relaxation: BacktrackRelaxationProvider? = null,
) {
    fun approximate(config: ApproxCountConfig): Count =
        if (problem.sourceLayout == null) ApproxMC.run(problem, config, relaxation)
        else approximate(config, Assumptions.None)

    fun approximate(config: ApproxCountConfig, assumptions: Assumptions): Count {
        problem.sourceLayout?.let { layout ->
            val scope = NumberedBooleanScope(layout, assumptions)
            val projection = scope.projection(config.samplingSet, config.intSamplingSet)
            val mapped = config.copy(samplingSet = projection.columns)
            return compact().approximate(mapped, scope.compact).withFree(projection.free)
        }
        val scoped = problem.countingScopeOrNull(assumptions, config.cancellation)
            ?: return undecidedApproxCount.copy(semantics = problem.semantics)
        return if (scoped.rootDeductions is PropagationResult.Unsat) zeroCount.copy(semantics = scoped.semantics)
        else ApproxMC.run(scoped, config, relaxation)
    }

    fun exact(config: ExactCountConfig): Sequence<Count> =
        if (problem.sourceLayout == null) AnytimeCounter.run(problem, config, relaxation)
        else exact(config, Assumptions.None)

    fun exact(config: ExactCountConfig, assumptions: Assumptions): Sequence<Count> =
        sequence {
            problem.sourceLayout?.let { layout ->
                val scope = NumberedBooleanScope(layout, assumptions)
                val projection = scope.projection(config.samplingSet, config.intSamplingSet)
                val mapped = config.copy(samplingSet = projection.columns)
                yieldAll(compact().exact(mapped, scope.compact).map { it.withFree(projection.free) })
                return@sequence
            }
            val scoped = problem.countingScopeOrNull(assumptions, config.cancellation)
            if (scoped == null) {
                yield(undecided(config))
            } else if (scoped.rootDeductions is PropagationResult.Unsat) {
                yield(zeroCount.copy(semantics = scoped.semantics))
            } else {
                yieldAll(AnytimeCounter.run(scoped, config, relaxation))
            }
        }

    fun count(config: CountConfig, assumptions: Assumptions): Count {
        problem.sourceLayout?.let { layout ->
            val scope = NumberedBooleanScope(layout, assumptions)
            val projection = scope.projection(config.samplingSet, config.intSamplingSet)
            val mapped = config.copy(samplingSet = projection.columns)
            return compact().count(mapped, scope.compact).withFree(projection.free)
        }
        val scoped = problem.countingScopeOrNull(assumptions, config.cancellation)
            ?: return undecided(config.toExactConfig())
        if (scoped.rootDeductions is PropagationResult.Unsat) return zeroCount.copy(semantics = scoped.semantics)
        val proven = AnytimeCounter.run(scoped, config.toExactConfig(), relaxation).last()
        return combineCounts(proven, config.cancellation) {
            ApproxMC.run(scoped, config.toApproxConfig(), relaxation)
        }
    }

    fun accurateSamples(assumptions: Assumptions, config: SamplingConfig): Sequence<Sample> = sequence {
        problem.sourceLayout?.let { layout ->
            val scope = NumberedBooleanScope(layout, assumptions)
            val projection = scope.projection(config.samplingSet, config.intSamplingSet)
            val mapped = config.copy(samplingSet = projection.columns)
            val random = config.seed?.let { Random(it) } ?: Random.Default
            val drawn = compact().accurateSamples(scope.compact, mapped).map { scope.draw(it, random.nextLong()) }
            yieldAll(drawn)
            return@sequence
        }
        val scoped = problem.countingScopeOrNull(assumptions, config.cancellation)
            ?: throw SamplingStoppedException(SamplingStopReason.CountUndecided)
        if (scoped.rootDeductions is PropagationResult.Unsat) return@sequence
        yieldAll(UniGen.samples(scoped, config, relaxation))
    }

    private fun compact(): Counting = Counting(problem.compactRoot, relaxation)

    private fun undecided(config: ExactCountConfig): Count =
        AnytimeCounter.traverse(problem, config, CountCheckBudget(0L), relaxation).first().snapshot(problem)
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

private class Projection(val columns: IntArray, val free: Int)

private fun NumberedBooleanScope.projection(bools: IntArray?, ints: IntArray?): Projection {
    if (bools == null && ints == null) return Projection(IntArray(layout.active) { it }, free)
    val columns = IntArrayList()
    var gaps = 0
    for (id in bools?.distinct().orEmpty()) {
        val column = layout.column(id)
        if (column >= 0) columns.add(column) else if (isFree(id)) gaps++
    }
    return Projection(columns.toIntArray(), gaps)
}

private fun Count.withFree(free: Int): Count {
    if (free == 0 || upper == 0L) return this
    fun scale(value: Long): Long = when {
        value == 0L -> 0L
        free >= Long.SIZE_BITS - 1 || value > (Long.MAX_VALUE ushr free) -> Long.MAX_VALUE
        else -> value shl free
    }
    val scaled = scale(upper)
    return copy(
        estimate = scale(estimate), lower = scale(lower), upper = scaled, exact = exact && scaled < Long.MAX_VALUE,
    )
}
