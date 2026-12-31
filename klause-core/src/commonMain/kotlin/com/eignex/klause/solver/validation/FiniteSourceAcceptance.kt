package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class FiniteSourceAcceptance(
    private val accepts: (Sample) -> Boolean,
    val permitsToleranceOptimum: Boolean,
    // Source objectives can differ from a rounded working auxiliary even when their displays tie.
    val objective: ((Sample) -> BigFraction?)? = null,
    val leafInteriorModel: ((ExecutionControl) -> LeafToleranceModel?)? = null,
    // Stricter unscaled source check (every row within declared absolute tolerance, no scaled-row slack). Used to
    // prefer unscaled-feasible leaf points over scaled-row drift without withdrawing accepted scaled optima when no
    // unscaled binary64 point exists.
    val unscaledAccept: ((Sample) -> Boolean)? = null,
) : (Sample) -> Boolean {
    override fun invoke(sample: Sample): Boolean = accepts(sample)
}

@InternalKlauseApi
class LeafToleranceModel(
    val problem: Problem,
    val objective: LinearObjective?,
    val reconstruct: (Sample) -> Sample,
    val restoreReals: (Sample, DoubleArray, ExecutionControl) -> DoubleArray?,
)

// A minimization over the real coordinates of a fixed discrete point, run in rounds that each end at a point that
// beats the previous one. A slice can retain unfinished work inside a round without renewing its allowance.
@InternalKlauseApi
interface RealCompletionOptimization : AutoCloseable {
    // Work charged so far, across every call.
    val work: Long

    // Runs rounds until the optimization ends, or until `shouldPause` holds or `workLimit` units have been charged by
    // this call. Safe checkpoints within rounds retain the same search and cumulative accounting.
    fun advance(
        cancellation: ExecutionControl,
        workLimit: Long = 0L,
        shouldPause: () -> Boolean = { false },
    ): RealOptimizationStep

    override fun close() = Unit
}

@InternalKlauseApi
sealed interface RealOptimizationStep {
    @InternalKlauseApi
    data object Paused : RealOptimizationStep

    @InternalKlauseApi
    class Completed(val result: RealOptimizationResult) : RealOptimizationStep
}

// What a `RealCompletionOptimization` decides. Points hold every relation exactly.
@InternalKlauseApi
sealed interface RealOptimizationResult {
    @InternalKlauseApi
    class Optimum(val reals: List<BigFraction>, val value: BigFraction) : RealOptimizationResult

    // A point and a direction of the reals along which the point stays feasible and the objective descends.
    @InternalKlauseApi
    class Unbounded(val reals: List<BigFraction>, val direction: List<BigFraction>) : RealOptimizationResult

    @InternalKlauseApi
    data object Refuted : RealOptimizationResult

    // The minimum was not decided: a stop, a declining encoder, or an infimum the model does not attain. `incumbent`
    // is the best point found, when there is one. A complete search that refuted everything below `infimum` states it:
    // the model attains no value at or below it, and attains values arbitrarily close above it.
    @InternalKlauseApi
    class Undecided(
        val incumbent: List<BigFraction>?,
        val infimum: BigFraction? = null,
        val stop: RealOptimizationStop? = null,
    ) : RealOptimizationResult
}

@InternalKlauseApi
enum class RealOptimizationStop { WORK, ALLOCATION, DIMENSION, SCALAR, PIVOTS, TIME, CANCELLED }

// A finite objective's coefficients over `count` real coordinates as exact costs, or null when one is not finite.
@InternalKlauseApi
fun exactRealCosts(coefficients: DoubleArray, count: Int): List<BigFraction>? = List(count) { real ->
    if (real < coefficients.size) BigFraction.ofDouble(coefficients[real]) ?: return null else BigFraction.ZERO
}

@InternalKlauseApi
fun ((Sample) -> Boolean)?.permitsToleranceOptimum(): Boolean =
    this != null && (this as? FiniteSourceAcceptance)?.permitsToleranceOptimum != false

@InternalKlauseApi
fun ((Sample) -> Boolean)?.floatingOptimumAcceptance(): ((Sample) -> Boolean)? {
    val check = this ?: return null
    val permitted = check.permitsToleranceOptimum()
    return { sample -> check(sample) && permitted }
}

@InternalKlauseApi
fun ((Sample) -> Boolean)?.unscaledOptimumAcceptance(): ((Sample) -> Boolean)? =
    (this as? FiniteSourceAcceptance)?.takeIf { it.permitsToleranceOptimum }?.unscaledAccept

@InternalKlauseApi
fun checkPointRestrictions(
    sample: Sample,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    onCheck: () -> Unit = {},
): Verification<Nothing, Nothing>? {
    val refuted = Verification.Rejected("the assumptions refute the assignment")
    val cancelled = Verification.Indeterminate("restriction check cancelled")
    fun int(id: Int) = id in 0 until sample.numIntVars
    for (i in assumptions.boolKeys.indices) {
        if (cancellation()) return cancelled
        onCheck()
        val id = assumptions.boolKeys[i]
        if (id !in 0 until sample.numBoolVars || sample.boolValue(id) != assumptions.boolValues[i]) return refuted
    }
    for (i in assumptions.intKeys.indices) {
        if (cancellation()) return cancelled
        onCheck()
        val id = assumptions.intKeys[i]
        if (!int(id) || sample.intValue(id) != assumptions.intValues[i]) return refuted
    }
    val restrictions = assumptions.deductions
    restrictions.forEachIntMin { id, lower ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) < lower) return refuted
    }
    restrictions.forEachIntMax { id, upper ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) > upper) return refuted
    }
    restrictions.forEachIntHole { id, excluded ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) == excluded) return refuted
    }
    restrictions.forEachIntSet { id, survivors ->
        if (cancellation()) return cancelled
        onCheck()
        if (!int(id) || sample.intValue(id) !in survivors) return refuted
    }
    return null
}
