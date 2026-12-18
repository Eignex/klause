package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.lowering.lowerRealExtremum
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList

internal class NumericalRealView(val problem: Problem, val loweredExtrema: Boolean) {
    fun sourceMapping(source: Problem): SourceMapping? {
        if (!loweredExtrema) return null
        val appended = problem.numIntVars > source.numIntVars
        return SourceMapping(
            source, problem, TransformationGuarantees.IDENTITY.copy(bijection = !appended),
            if (appended) SourceRebuilds(emptyList(), sourceIntVars = source.numIntVars) else SourceRebuilds.NONE,
        )
    }
}

// The finite lane sees the same closed margin rows as acceptance. A selector chooses an attaining
// operand, so the float LP can enforce the extremum as part of search. Solution-set-sensitive queries
// keep their original discrete coordinates: introducing a selector could count a tie more than once.
internal fun Problem.withNumericalRealSemantics(
    control: ExecutionControl,
    lowerExtrema: Boolean,
): NumericalRealView? {
    val margin = semantics.effective.feasibilityTolerance.strictMargin()
    if (margin.isZero || control()) return null
    val rewritten = ArrayList<Factor>(factors.size)
    val implied = impliedFactorMask?.let { IntArrayList() }
    var changed = false
    var loweredExtrema = false
    var numColumns = numIntVars
    ScanMeter(control).use { scan ->
        for (index in factors.indices) {
            if (!scan.visit(1)) return null
            val factor = factors[index]
            val before = rewritten.size
            when {
                factor.statesStrictMargin(margin) -> {
                    val row = factor as Linear
                    if (!scan.visit(row.size.toLong())) return null
                    rewritten += row.marginRow(margin)
                    changed = true
                }

                factor is ArrayMinMax && factor.isReal -> {
                    if (!scan.visit(factor.xs.size.toLong())) return null
                    if (lowerExtrema) {
                        lowerRealExtremum(factor.result, factor.xs, null, factor.max, rewritten) { numColumns++ }
                        loweredExtrema = true
                    } else {
                        rewritten += factor.leafEnforcedCopy()
                    }
                    changed = true
                }

                else -> rewritten += factor
            }
            if (impliedFactorMask?.get(index) == true) {
                for (id in before until rewritten.size) implied?.add(id)
            }
        }
        if (!changed || !scan.check()) return null
        val mask = implied?.let { ids ->
            BooleanArray(rewritten.size).also { flags ->
                ids.forEach { flags[it] = true }
            }
        }
        val relations = rewritten.toTypedArray()
        val model = if (numIntVars == numColumns) {
            withFactors(relations, mask)
        } else {
            val selector = IntDomain(0, 1, settings.storage)
            val lower = LongArray(numColumns)
            val upper = LongArray(numColumns) { 1L }
            val domains = Array(numColumns) { id ->
                if (!scan.visit(1)) return null
                if (id < numIntVars) {
                    lower[id] = intBounds.lower(id)
                    upper[id] = intBounds.upper(id)
                    finiteIntDomain(id)
                } else selector
            }
            val bounds = IntBounds.fromModelBounds(lower, upper, null, null)
            Problem(
                numBoolVars, numColumns, SourceIntDomains(bounds, domains, declaredIntDomains.stableEndpoints),
                relations, mask, hasSymmetryBreaking, numRealVars, realLower, realUpper, settings, semantics,
            )
        }
        return if (scan.check()) NumericalRealView(model, loweredExtrema) else null
    }
}
