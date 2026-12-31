package com.eignex.klause.solver.source

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ProductChoices
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.complemented
import com.eignex.klause.lowering.lowerRealExtremum
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.validation.strictRowMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter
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
    sourceForRowScale: Problem = this,
): NumericalRealView? {
    val margin = semantics.effective.feasibilityTolerance.strictMargin()
    if (margin.isZero || control()) return null
    val tolerance = semantics.effective.feasibilityTolerance
    val strictScale by lazy(LazyThreadSafetyMode.NONE) { sourceForRowScale.toleranceRowScale(control) }
    val elementByReal = if (lowerChoices) {
        HashMap<Int, Element>().also { map ->
            for (factor in factors) {
                if (factor is Element && factor.isReal && !factor.arrIsVars) map[factor.result] = factor
            }
        }
    } else {
        emptyMap()
    }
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
                    val scale = strictScale ?: return null
                    if (!scan.visit(row.size.toLong())) return null
                    rewritten += row.marginRow(strictRowMargin(margin, scale, index))
                    changed = true
                }

                factor is Linear && factor.isSingleComparison && factor.realConstants != null &&
                    factor.realVars.isNotEmpty() &&
                    ((factor.isImplied && factor.strict) ||
                        (factor.isEquivalent && (factor.op == LinearOp.LE || factor.op == LinearOp.GE))) -> {
                    val scale = strictScale ?: return null
                    if (!scan.visit(factor.size.toLong())) return null
                    val rowMargin = strictRowMargin(margin, scale, index)
                    if (factor.isImplied) {
                        rewritten += factor.marginRow(rowMargin)
                    } else {
                        val posLit = Lit.make(factor.activatorBoolVar, true)
                        val negLit = Lit.make(factor.activatorBoolVar, false)
                        val compOp = factor.op.complemented()
                        rewritten += if (factor.strict) {
                            factor.marginRow(rowMargin, factor.op, Linear.Reification.IMPLIED, posLit)
                        } else {
                            factor.impliedNonStrictCopy(factor.op, posLit)
                        }
                        rewritten += if (!factor.strict) {
                            factor.marginRow(rowMargin, compOp, Linear.Reification.IMPLIED, negLit)
                        } else {
                            factor.impliedNonStrictCopy(compOp, negLit)
                        }
                    }
                    changed = true
                }

                lowerChoices && factor is Linear && factor.isSingleComparison && factor.realConstants != null &&
                    factor.realVars.isNotEmpty() &&
                    (factor.op == LinearOp.NE || (factor.isEquivalent && factor.op == LinearOp.EQ)) -> {
                    val scale = strictScale ?: return null
                    if (!scan.visit(factor.size.toLong())) return null
                    val rowMargin = strictRowMargin(margin, scale, index)
                    lowerRealDisequalityMargin(factor, rowMargin, rewritten) { numBools++ }
                    loweredChoices = true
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

                lowerChoices && factor is Product &&
                    factor.finiteChoices?.let { !it.hasGuards && it.size > 1 } == true -> {
                    val choices = checkNotNull(factor.finiteChoices)
                    if (!scan.visit(choices.size.toLong())) return null
                    val element = elementByReal[choices.operand]
                    val guardFactors = ArrayList<Factor>()
                    val indexGuards = if (element != null && tolerance != null && !tolerance.isExact) {
                        buildElementProductGuards(
                            element, choices, tolerance, scan, guardFactors,
                        ) { numBools++ }
                    } else null
                    if (indexGuards != null) {
                        val guarded = Product.real(
                            factor.a, factor.b, factor.result, choices.operand,
                            DoubleArray(choices.size) { choices.valueAt(it) }, indexGuards, factor.quotientTolerance,
                        )
                        rewritten += guardFactors
                        rewritten += guarded
                        loweredChoices = true
                        changed = true
                    } else {
                        val guards = IntArray(choices.size) { Lit.make(numBools + it, true) }
                        val guarded = Product.real(
                            factor.a, factor.b, factor.result, choices.operand,
                            DoubleArray(choices.size) { choices.valueAt(it) }, guards, factor.quotientTolerance,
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
        val model = copy(numBoolVars = numBools, factors = relations, impliedFactorMask = mask)
        return if (scan.check()) NumericalRealView(model, loweredChoices) else null
    }
}

private fun lowerRealDisequalityMargin(
    factor: Linear,
    rowMargin: BigFraction,
    emitted: MutableList<Factor>,
    allocBool: () -> Int,
) {
    when {
        factor.isUnconditional -> {
            val sel = Lit.make(allocBool(), true)
            emitted += factor.marginRow(rowMargin, LinearOp.LE, Linear.Reification.IMPLIED, sel)
            emitted += factor.marginRow(rowMargin, LinearOp.GE, Linear.Reification.IMPLIED, Lit.negate(sel))
        }
        factor.isImplied -> {
            val left = Lit.make(allocBool(), true)
            val right = Lit.make(allocBool(), true)
            emitted += Clause(intArrayOf(Lit.negate(factor.activatorLit), left, right))
            emitted += factor.marginRow(rowMargin, LinearOp.LE, Linear.Reification.IMPLIED, left)
            emitted += factor.marginRow(rowMargin, LinearOp.GE, Linear.Reification.IMPLIED, right)
        }
        else -> {
            val eqLit = Lit.make(factor.activatorBoolVar, factor.op == LinearOp.EQ)
            val left = Lit.make(allocBool(), true)
            val right = Lit.make(allocBool(), true)
            emitted += factor.impliedNonStrictCopy(LinearOp.EQ, eqLit)
            emitted += Clause(intArrayOf(eqLit, left, right))
            emitted += factor.marginRow(rowMargin, LinearOp.LE, Linear.Reification.IMPLIED, left)
            emitted += factor.marginRow(rowMargin, LinearOp.GE, Linear.Reification.IMPLIED, right)
        }
    }
}

private fun canonicalProductValue(value: Double): Double = if (value == 0.0) 0.0 else value

private fun separatedProductMembers(members: Set<Double>, tolerance: SourceTolerance): Boolean {
    if (members.size <= 1) return true
    val absolute = tolerance.absolute.fraction()
    val relative = tolerance.relative.fraction()
    if (relative >= BigFraction.ONE) return false
    val relativeRadius = relative * (BigFraction.ONE - relative).reciprocal()
    fun radius(value: BigFraction): BigFraction {
        val magnitude = value.abs()
        val relativeSlack = relativeRadius * magnitude
        return if (absolute > relativeSlack) absolute else relativeSlack
    }
    return members.sorted().map { BigFraction.ofDouble(it) ?: return false }.zipWithNext().all { (left, right) ->
        right - left > radius(left) + radius(right)
    }
}

@Suppress("LongParameterList", "ReturnCount")
private fun buildElementProductGuards(
    element: Element,
    choices: ProductChoices,
    tolerance: SourceTolerance,
    scan: ScanMeter,
    emitted: MutableList<Factor>,
    allocBool: () -> Int,
): IntArray? {
    val table = element.realConstants
    if (!scan.visit(table.size.toLong())) return null
    val positions = HashMap<Double, IntArrayList>()
    for (i in table.indices) {
        if (!scan.visit(1)) return null
        positions.getOrPut(canonicalProductValue(table[i])) { IntArrayList(2) }.add(i)
    }
    val memberSet = HashSet<Double>(choices.size)
    for (i in 0 until choices.size) memberSet.add(canonicalProductValue(choices.valueAt(i)))
    if (positions.keys != memberSet || !separatedProductMembers(positions.keys, tolerance)) return null
    val guardsByValue = HashMap<Double, Int>(positions.size)
    for ((value, matches) in positions) {
        if (!scan.visit(matches.size.toLong())) return null
        val alternatives = IntArray(matches.size) { k ->
            val b = allocBool()
            val lit = Lit.make(b, true)
            emitted += Linear.reified(
                lit, longArrayOf(1L), intArrayOf(element.idx), LinearOp.EQ,
                matches[k].toLong() + element.indexOffset.toLong(),
            )
            lit
        }
        val guard = if (alternatives.size == 1) {
            alternatives[0]
        } else {
            val out = Lit.make(allocBool(), true)
            for (alt in alternatives) emitted += Clause(intArrayOf(Lit.negate(alt), out))
            emitted += Clause(
                IntArray(alternatives.size + 1) { if (it == 0) Lit.negate(out) else alternatives[it - 1] },
            )
            out
        }
        guardsByValue[value] = guard
    }
    return IntArray(choices.size) { guardsByValue.getValue(canonicalProductValue(choices.valueAt(it))) }
}
