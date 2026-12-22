package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lowering.lowerRealExtremum
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

internal class NumericalRealView(val problem: Problem, val loweredChoices: Boolean) {
    fun sourceMapping(source: Problem): SourceMapping? {
        if (!loweredChoices) return null
        val appended = problem.numBoolVars > source.numBoolVars
        return SourceMapping(
            source, problem, TransformationGuarantees.IDENTITY.copy(bijection = !appended),
            SourceRebuilds(
                emptyList(),
                sourceBoolVars = source.numBoolVars.takeIf { appended },
                sourceIntVars = source.numIntVars.takeIf { it != problem.numIntVars },
            ),
        )
    }
}

// The finite lane sees the same closed margin rows as acceptance. Private selectors let the float
// LP enforce a chosen operand or product member. Ties and overlapping tolerance bands can admit
// several selectors for one source assignment, so enumeration keeps its original coordinates.
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
internal fun Problem.withNumericalRealSemantics(
    control: ExecutionControl,
    lowerChoices: Boolean,
): NumericalRealView? {
    val margin = semantics.effective.feasibilityTolerance.strictMargin()
    if (margin.isZero || control()) return null
    val rewritten = ArrayList<Factor>(factors.size)
    val implied = impliedFactorMask?.let { IntArrayList() }
    var changed = false
    var loweredChoices = false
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
                    if (lowerChoices) {
                        val constant = factor.realConstant?.let { checkNotNull(BigFraction.ofDouble(it)) }
                        lowerRealExtremum(factor.result, factor.xs, constant, factor.max, rewritten) { numBools++ }
                        loweredChoices = true
                    } else {
                        rewritten += factor.leafEnforcedCopy()
                    }
                    changed = true
                }

                lowerChoices && factor is Product && factor.finiteChoices?.hasGuards == false &&
                    factor.finiteChoices.size > 1 -> {
                    val choices = factor.finiteChoices
                    if (!scan.visit(choices.size.toLong())) return null
                    val guards = IntArray(choices.size) { Lit.make(numBools + it, true) }
                    val guarded = Product.real(
                        factor.a, factor.b, factor.result, choices.operand,
                        DoubleArray(choices.size) { choices.valueAt(it) }, guards,
                    )
                    if (guarded.hasCompleteLpCompletion()) {
                        rewritten += guarded
                        rewritten += Cardinality(guards, 1, 1)
                        numBools += guards.size
                        loweredChoices = true
                        changed = true
                    } else {
                        rewritten += factor
                    }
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
        return if (scan.check()) NumericalRealView(model, loweredChoices) else null
    }
}
