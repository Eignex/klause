package com.eignex.klause.factor.objective

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.TWO_POW_63
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.nextDown

@InternalKlauseApi
fun objectiveBoundOverlay(
    problem: Problem,
    objective: LinearObjective,
): Pair<Problem, MutableObjectiveBound>? {
    val bound = MutableObjectiveBound(objective.constant)
    val factor = ObjectiveBoundFactor.of(objective, bound) ?: return null
    return problem.withFactors(problem.factors.toList() + factor) to bound
}

// The minimize engine tightens this at each incumbent, so the bound factor turns "beat the incumbent" into
// ordinary repair. Inactive until the first incumbent.
@InternalKlauseApi
class MutableObjectiveBound(private val objectiveConstant: Long = 0L) {
    var active: Boolean = false
        private set

    // Strict upper limit on the integer variable sum `Σ boolWeights·b + Σ intCoeffs·i` (`sum < strictUpper`).
    // Storing the incumbent sum directly avoids underflow when tightening below `Long.MIN_VALUE`.
    var strictUpper: Long = Long.MAX_VALUE
        private set

    // For a sum kept in floating point (`sum ≤ realLimit`).
    var realLimit: Double = Double.POSITIVE_INFINITY
        private set

    // The next feasible integer variable sum must be strictly below `sum`.
    fun tightenBelowSum(sum: Long) {
        strictUpper = if (active) minOf(strictUpper, sum) else sum
        val floatSum = sum.toDouble()
        val limit = minOf(floatSum - REAL_IMPROVEMENT * maxOf(1.0, abs(floatSum)), floatSum.nextDown())
        realLimit = if (active) minOf(realLimit, limit) else limit
        active = true
    }

    // The next feasible floating-point variable sum must beat `sum` by a relative margin scaled by the smaller of
    // the variable sum and the full objective so neither a huge constant nor cancellation inflates the step.
    fun tightenBelowRealSum(sum: Double, objectiveValue: Double = sum + objectiveConstant.toDouble()) {
        if (!sum.isFinite()) return
        val magnitude = if (objectiveValue.isFinite()) minOf(abs(sum), abs(objectiveValue)) else abs(sum)
        val limit = minOf(sum - REAL_IMPROVEMENT * maxOf(1.0, magnitude), sum.nextDown())
        realLimit = if (active) minOf(realLimit, limit) else limit
        active = true
    }

    // The next feasible sum must strictly beat `objectiveValue`; a floating-point sum by a relative margin.
    fun tightenBelow(objectiveValue: Double) {
        if (!objectiveValue.isFinite()) return
        val shifted = objectiveValue - objectiveConstant.toDouble()
        val upper = ceil(shifted)
        val sum = when {
            upper <= Long.MIN_VALUE.toDouble() -> Long.MIN_VALUE
            upper >= TWO_POW_63 -> Long.MAX_VALUE
            else -> upper.toLong()
        }
        strictUpper = if (active) minOf(strictUpper, sum) else sum
        val magnitude = minOf(abs(shifted), abs(objectiveValue))
        val limit = minOf(shifted - REAL_IMPROVEMENT * maxOf(1.0, magnitude), shifted.nextDown())
        realLimit = if (active) minOf(realLimit, limit) else limit
        active = true
    }

    private companion object {
        const val REAL_IMPROVEMENT: Double = 1e-9
    }
}

// LS-only soft constraint `Σ boolWeights·b + Σ intCoeffs·i ≤ bound`, so `cost == 0` means the hard constraints
// hold and the objective beats the incumbent. Its propagator is `NoPropagator`: branch-and-bound already enforces
// the objective in CP.
@InternalKlauseApi
class ObjectiveBoundFactor(
    private val objectiveBoolVars: IntArray,
    val boolWeights: LongArray,
    private val objectiveIntVars: IntArray,
    val intCoeffs: LongArray,
    val bound: MutableObjectiveBound,
    val realVars: IntArray = emptyIntArray(),
    val realCoeffs: DoubleArray = emptyDoubleArray(),
) : KeyedFactor(FactorKind.OBJECTIVE_BOUND) {

    override val variables: VarList =
        MixedVars(spanInts = objectiveIntVars, boolVars = objectiveBoolVars, reals = realVars)

    override fun remap(mapping: VarRemap): Factor = ObjectiveBoundFactor(
        mapping.bools(boolVars),
        boolWeights,
        mapping.ints(intVars),
        intCoeffs,
        bound,
        mapping.reals(realVars),
        realCoeffs,
    )

    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.sortedBoolVars(boolVars)
        sink.sortedIntVars(intVars)
    }

    @InternalKlauseApi
    companion object {
        fun of(objective: LinearObjective, bound: MutableObjectiveBound): ObjectiveBoundFactor? {
            val boolVars = objective.boolWeightValues.indices.filter { objective.boolWeightValues[it] != 0L }
            val intVars = objective.intCoefficientValues.indices.filter { objective.intCoefficientValues[it] != 0L }
            val realVars = objective.realCoefficientValues.indices.filter { objective.realCoefficientValues[it] != 0.0 }
            if (boolVars.isEmpty() && intVars.isEmpty() && realVars.isEmpty()) return null
            return ObjectiveBoundFactor(
                boolVars.toIntArray(),
                LongArray(boolVars.size) { objective.boolWeightValues[boolVars[it]] },
                intVars.toIntArray(),
                LongArray(intVars.size) { objective.intCoefficientValues[intVars[it]] },
                bound,
                realVars.toIntArray(),
                DoubleArray(realVars.size) { objective.realCoefficientValues[realVars[it]] },
            )
        }
    }
}

// The objective counterpart of needsExactSum.
@InternalKlauseApi
fun objectiveSumIsWide(
    boolWeights: LongArray,
    intVars: IntArray,
    intCoeffs: LongArray,
    domains: Array<IntDomain>,
    constant: Long = 0L,
): Boolean {
    var total = abs(constant.toDouble())
    for (w in boolWeights) total += abs(w.toDouble())
    for (i in intVars.indices) {
        val d = domains[intVars[i]]
        total += abs(intCoeffs[i].toDouble()) * maxOf(abs(d.min.toDouble()), abs(d.max.toDouble()))
    }
    return total >= WIDE_SUM_LIMIT
}

private const val WIDE_SUM_LIMIT: Double = (1L shl 61).toDouble()
