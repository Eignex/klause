package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectLinearDirAntecedents
import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.arithmetic.internals.explainLinearBound
import com.eignex.klause.factor.arithmetic.internals.linearSumRange
import com.eignex.klause.factor.arithmetic.internals.propagateLinearInterval
import com.eignex.klause.factor.arithmetic.internals.wideEnforceInterval
import com.eignex.klause.factor.arithmetic.internals.wideSideReason
import com.eignex.klause.factor.arithmetic.internals.wideSumRange
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.toLongExact

internal class LinearIntervalPropagator private constructor(
    val source: ExactLinearInterval?,
    val linearSource: Linear?,
    val vars: IntArray,
    private val coefficientStorage: IntegralConstants,
    val interval: LinearRowSet.Interval<BigInt>,
) : Propagator {
    constructor(source: ExactLinearInterval) : this(
        source = source,
        linearSource = null,
        vars = source.intVars,
        coefficientStorage = source.coefficientStorage,
        interval = source.interval,
    )

    constructor(source: Linear) : this(
        source = null,
        linearSource = source,
        vars = source.vars,
        coefficientStorage = source.constants as IntegralConstants,
        interval = when (val s = source.storage) {
            is LinearStorage.Int64 -> s.toBigInterval()
            is LinearStorage.Wide -> checkNotNull(s.intervalOrNull)
            is LinearStorage.Float64 -> error("real storage has no integer interval propagator")
        },
    )

    private val compact = (coefficientStorage as? IntegerConstants)
        ?.takeIf { it.permitsCompactPropagation(reified = false) }?.coeffs
    private val wide = if (compact == null) Array(vars.size) { coefficientStorage.exactCoeff(it) } else null
    private val lower = if (compact != null) interval.lower?.toLongExact() else null
    private val upper = if (compact != null) interval.upper?.toLongExact() else null

    fun exactCoefficient(index: Int): BigInt = coefficientStorage.exactCoeff(index)

    override val initialIntEventWatches: IntArray = IntArray(vars.size * 2).also { watches ->
        for (index in vars.indices) {
            watches[2 * index] = IntEvent.pack(vars[index], IntEvent.LB_RAISED)
            watches[2 * index + 1] = IntEvent.pack(vars[index], IntEvent.UB_LOWERED)
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean = if (compact != null) {
        propagateLinearInterval(
            state, compact, vars, lower ?: 0L, upper ?: 0L,
            hasLower = lower != null, hasUpper = upper != null, factorId = factorId,
        )
    } else {
        wideEnforceInterval(state, vars, checkNotNull(wide), interval.lower, interval.upper)
    }

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainLinearBound(state, checkNotNull(compact), vars, payload, atTrail, atLevel)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        if (compact != null) {
            val bounds = linearSumRange(state, compact, vars)
            if (upper != null && bounds[0] > upper) {
                return collectLinearDirAntecedents(state, compact, vars, excludeIdx = -1, extraLit = 0, useLo = true)
            }
            if (lower != null && bounds[1] < lower) {
                return collectLinearDirAntecedents(state, compact, vars, excludeIdx = -1, extraLit = 0, useLo = false)
            }
        } else {
            val coefficients = checkNotNull(wide)
            val (lo, hi) = wideSumRange(state, vars, coefficients)
            if (interval.upper?.let { lo > it } == true) {
                return wideSideReason(state, vars, coefficients, true, -1, null)
            }
            if (interval.lower?.let { hi < it } == true) {
                return wideSideReason(state, vars, coefficients, false, -1, null)
            }
        }
        return collectLinearTightenAntecedents(state, vars, excludeIdx = -1, extraLit = 0)
    }
}
