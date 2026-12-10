package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RealTerms
import com.eignex.klause.factor.coalesceRealTerms
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.materializeKey

internal class RealLinearInterval private constructor(
    private val realTerms: RealTerms,
    val interval: LinearRowSet.Interval<Double>,
) : Factor {
    val realVars: IntArray get() = realTerms.vars
    val realCoefficients: RealConsts get() = realTerms.coeffs
    private val integers = intArrayOf()
    private val integerCoefficients = RealConsts(doubleArrayOf())

    override val variables = MixedVars(reals = realTerms.vars)

    override val linearForm: LinearForm = LinearForm.Conjunction(buildList {
        fun row(op: LinearOp, bound: Double, strict: Boolean): LinearRow = LinearRow.ofColumns(
            integers, realVars, RealConstants(integerCoefficients, realCoefficients, bound, strict), op,
        )
        val lower = interval.lower
        val upper = interval.upper
        if (lower != null && lower == upper && !interval.lowerStrict && !interval.upperStrict) {
            add(row(LinearOp.EQ, lower, strict = false))
        } else {
            lower?.let { add(row(LinearOp.GE, it, interval.lowerStrict)) }
            upper?.let { add(row(LinearOp.LE, it, interval.upperStrict)) }
        }
    })

    override fun remap(mapping: VarRemap): Factor = RealLinearInterval(
        realTerms.remap(mapping.reals(realVars)), interval,
    )

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.REAL_LINEAR_INTERVAL) { sink ->
        sink.bool(interval.lower != null)
        interval.lower?.let { sink.long(it.toRawBits()) }
        sink.bool(interval.lowerStrict)
        sink.bool(interval.upper != null)
        interval.upper?.let { sink.long(it.toRawBits()) }
        sink.bool(interval.upperStrict)
        realTerms.emitKey(sink)
    }

    companion object {
        fun of(
            variables: IntArray,
            coefficients: DoubleArray,
            lower: Double?,
            upper: Double?,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
        ): RealLinearInterval {
            require(lower != null || upper != null) { "a linear interval must have a finite side" }
            require(lower?.isFinite() != false && upper?.isFinite() != false)
            require(coefficients.all { it.isFinite() })
            return RealLinearInterval(
                coalesceRealTerms(variables, coefficients),
                LinearRowSet.Interval(lower, upper, lowerStrict, upperStrict),
            )
        }
    }
}
