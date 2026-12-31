package com.eignex.klause.factor.bool.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.areStrictlyIncreasing
import com.eignex.klause.factor.coalesceLongTerms
import com.eignex.klause.factor.coalesceWideTerms
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.constsOf
import com.eignex.klause.ir.structural.KeySink
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.toLongExact
import kotlin.concurrent.Volatile

internal class PseudoBooleanTerms(
    val literals: IntArray,
    val constants: IntegralConstants,
    val sourceLiterals: IntArray = literals,
    val sourceConstants: IntegralConstants = constants,
) {
    @Volatile
    private var cachedWeights: LongArray? = null

    val weights: LongArray
        get() = cachedWeights ?: requireNotNull(constants as? IntegerConstants) {
            "pseudo-Boolean coefficients require exact arithmetic"
        }.coeffs.also { cachedWeights = it }

    fun form(row: LinearRow): LinearForm.Conjunction {
        val rows = listOf(row)
        if (sourceLiterals === literals) return LinearForm.Conjunction(rows)
        return LinearForm.Conjunction(rows) {
            listOf(LinearRow.ofBools(sourceLiterals, sourceConstants, row.relation, row.activator))
        }
    }

    fun remap(mapping: VarRemap): PseudoBooleanTerms {
        val mapped = mapping.lits(sourceLiterals)
        if (mapped.areStrictlyIncreasing()) return PseudoBooleanTerms(mapped, sourceConstants)
        return when (sourceConstants) {
            is IntegerConstants -> {
                val sourceWeights = if (sourceLiterals === literals) weights else sourceConstants.coeffs
                coalescePbTerms(mapped, sourceWeights, sourceConstants.bound)
            }

            is WideConstants -> coalescePbTerms(
                mapped, sourceConstants.coefficients.toTypedArray(), sourceConstants.bound,
            )
        }
    }
}

internal fun coalescePbTerms(
    literals: IntArray,
    weights: LongArray,
    bound: Long,
    retainConstants: (LongArray, Long) -> IntegerConstants = { values, rhs -> IntegerConstants(constsOf(values), rhs) },
): PseudoBooleanTerms {
    val terms = coalesceLongTerms(literals, weights)
        ?: return coalescePbTerms(literals, Array(weights.size) { bigIntOf(weights[it]) }, bigIntOf(bound))
    val ownedLiterals = if (terms.vars === literals) literals.copyOf() else terms.vars
    val constants = retainConstants(terms.coeffs, bound)
    if (ownedLiterals.size == literals.size) return PseudoBooleanTerms(ownedLiterals, constants)
    return PseudoBooleanTerms(ownedLiterals, constants, literals.copyOf(), retainConstants(weights, bound))
}

internal fun coalescePbTerms(literals: IntArray, weights: Array<BigInt>, bound: BigInt): PseudoBooleanTerms {
    val terms = coalesceWideTerms(literals, weights)
    val constants = exactPbConstants(terms.coeffs, bound)
    if (terms.vars.size == literals.size) return PseudoBooleanTerms(terms.vars, constants)
    return PseudoBooleanTerms(terms.vars, constants, literals.copyOf(), exactPbConstants(weights.copyOf(), bound))
}

private fun exactPbConstants(weights: Array<BigInt>, bound: BigInt): IntegralConstants =
    if (bound.fitsLong() && weights.all { it.fitsLong() }) {
        IntegerConstants(constsOf(LongArray(weights.size) { weights[it].toLongExact() }), bound.toLongExact())
    } else {
        WideConstants(WideConsts(weights), bound)
    }

internal fun pseudoBooleanKey(sink: KeySink, constants: IntegralConstants, literals: IntArray, op: PbOp) {
    sink.enum(op)
    sink.bool(constants is WideConstants)
    when (constants) {
        is IntegerConstants -> {
            sink.long(constants.bound)
            sink.int(literals.size)
            for (index in literals.indices) {
                sink.int(literals[index])
                sink.long(constants.coeff(index))
            }
        }
        is WideConstants -> {
            sink.constLongs(constants.keyDigits[0])
            sink.int(literals.size)
            for (index in literals.indices) {
                sink.int(literals[index])
                sink.constLongs(constants.keyDigits[index + 1])
            }
        }
    }
}

// Long kernels require representable activities, signed flips and residual magnitudes.
@InternalKlauseApi
fun permitsLongPseudoBoolean(constants: IntegralConstants): Boolean = permitsLongPseudoBoolean(constants) {}

@InternalKlauseApi
inline fun permitsLongPseudoBoolean(constants: IntegralConstants, beforeScan: (Int) -> Unit): Boolean {
    val c = constants as? IntegerConstants ?: return false
    if (c.coefficients is UnitConsts && c.bound in 0L..c.coefficients.size.toLong()) return true
    beforeScan(c.coefficients.size)
    return try {
        var lo = 0L
        var hi = 0L
        for (k in 0 until c.coefficients.size) {
            val weight = c.coeff(k)
            if (weight < 0L) lo = addExact(lo, weight) else hi = addExact(hi, weight)
        }
        if (subExact(hi, lo) < 0L) return false
        subExact(lo, c.bound) != Long.MIN_VALUE && subExact(hi, c.bound) != Long.MIN_VALUE
    } catch (_: CheckedLongOverflowException) {
        false
    }
}
