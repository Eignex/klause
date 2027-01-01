package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RealTerms
import com.eignex.klause.factor.coalesceWideTerms
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.linear.LinearRowSet
import com.eignex.klause.ir.linear.isRange
import com.eignex.klause.ir.linear.mapBounds
import com.eignex.klause.ir.linear.singleBound
import com.eignex.klause.ir.linear.singleRelation
import com.eignex.util.numbers.BigFraction

internal fun remapLinear(
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    reification: Linear.Reification,
    activatorLit: Int,
    mapping: VarRemap,
): Linear {
    val mappedActivator = if (activatorLit == Lit.NONE) Lit.NONE else {
        require(mapping.bool(Lit.variable(activatorLit)) >= 0) { "removed linear row activator" }
        mapping.lit(activatorLit)
    }
    if (storage !is LinearStorage.Float64 &&
        (boolLits.isNotEmpty() || realVars.isNotEmpty() || storage.isRange || storage.hasDistinctDivisors)
    ) {
        return remapExactStorage(boolLits, vars, realVars, storage, reification, mappedActivator, mapping)
    }
    return when (storage) {
        is LinearStorage.Float64 -> {
            val (boolCoeffs, intCoeffs) = splitRealConsts(storage.discreteCoefficients, boolLits.size)
            val mappedBools = mapping.lits(boolLits)
            val interval = storage.accepted as? LinearRowSet.Interval<Double>
            Linear.fromNormalized(
                buildFloat64Row(
                    RealTerms(boolLits, boolCoeffs).remap(mappedBools),
                    RealTerms(vars, intCoeffs).remap(mapping.ints(vars)),
                    RealTerms(realVars, storage.realCoefficients).remap(mapping.reals(realVars)),
                    if (interval == null) storage.accepted.singleBound else interval.lower, interval?.upper,
                    interval?.lowerStrict == true, interval?.upperStrict == true, excluded = interval == null,
                    reification, mappedActivator,
                ),
            )
        }

        is LinearStorage.Int64 -> Linear.fromNormalized(
            coalescedIntegralRow(
                mapping.ints(vars), storage.coefficients.toLongArray(), storage.accepted.singleRelation,
                storage.accepted.singleBound, reification, mappedActivator, remapping = true,
            ),
        )

        is LinearStorage.Wide -> {
            val wideTerms = coalesceWideTerms(mapping.ints(vars), storage.coefficients.toTypedArray())
            val (cleanVars, cleanCoeffs) = dropZeroWideTerms(wideTerms.vars, wideTerms.coeffs)
            Linear.fromNormalized(
                buildIntegralWideRow(
                    cleanVars, cleanCoeffs, storage.accepted.singleRelation,
                    storage.accepted.singleBound, reification, mappedActivator,
                ),
            )
        }
    }
}

private fun remapExactStorage(
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    reification: Linear.Reification,
    mappedActivator: Int,
    mapping: VarRemap,
): Linear {
    val total = boolLits.size + vars.size + realVars.size
    val mappedRefs = IntArray(total) { Term.remap(columnRef(it, boolLits, vars, realVars), mapping) }
    val coeffs: List<BigFraction>
    val accepted: LinearRowSet<BigFraction>
    when (storage) {
        is LinearStorage.Int64 -> {
            coeffs = List(total) { BigFraction.ofLong(storage.coefficients.at(it)) }
            accepted = storage.accepted.mapBounds { BigFraction.ofLong(it) }
        }
        is LinearStorage.Wide -> {
            coeffs = List(total) { BigFraction.ofInteger(storage.coefficients.at(it)) }
            accepted = storage.accepted.mapBounds { BigFraction.ofInteger(it) }
        }
        is LinearStorage.Float64 -> error("unreachable")
    }
    val interval = accepted as? LinearRowSet.Interval<BigFraction>
    return Linear.fromNormalized(
        buildExactIntervalRow(
            mappedRefs, coeffs, if (interval == null) accepted.singleBound else interval.lower, interval?.upper,
            interval?.lowerStrict == true, interval?.upperStrict == true,
            storage.lowerDivisor to storage.upperDivisor, reification, mappedActivator, excluded = interval == null,
        ),
    )
}
