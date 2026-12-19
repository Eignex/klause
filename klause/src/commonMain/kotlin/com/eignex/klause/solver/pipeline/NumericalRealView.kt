package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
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
        val appended = problem.numBoolVars > source.numBoolVars
        return SourceMapping(
            source, problem, TransformationGuarantees.IDENTITY.copy(bijection = !appended),
            if (appended) SourceRebuilds(emptyList(), sourceBoolVars = source.numBoolVars) else SourceRebuilds.NONE,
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
    var numBools = numBoolVars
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
                        lowerRealExtremum(factor.result, factor.xs, null, factor.max, rewritten) { numBools++ }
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
        val model = if (numBoolVars == numBools) {
            withFactors(relations, mask)
        } else {
            Problem(
                numBools, numIntVars, declaredIntDomains,
                relations, mask, hasSymmetryBreaking, numRealVars, realLower, realUpper, settings, semantics,
            )
        }
        return if (scan.check()) NumericalRealView(model, loweredExtrema) else null
    }
}
