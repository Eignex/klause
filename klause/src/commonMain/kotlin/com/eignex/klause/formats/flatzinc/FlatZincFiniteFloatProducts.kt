package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.ContinuousProduct
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lowering.FloatCoordinate
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.reifyRealLinear
import com.eignex.klause.lowering.trueLit
import com.eignex.klause.lowering.tseitinOr
import com.eignex.util.numbers.BigFraction

internal fun FlatZincCompiler.emitFiniteFloatDomains() {
    for ((variable, values) in finiteFloatChoices) {
        factors.add(RealFiniteDomain(variable, values))
    }
}

internal fun FlatZincCompiler.recordFiniteFloatChoices(domain: FiniteFloatDomain) {
    if (domain.elementIndex != null) finiteFloatElements[domain.variable.varId] = domain
    val values = domain.values.distinct().toDoubleArray()
    val existing = finiteFloatChoices[domain.variable.varId]
    finiteFloatChoices[domain.variable.varId] = existing?.filter { candidate -> values.any { it == candidate } }
        ?.toDoubleArray() ?: values
}

internal fun FlatZincCompiler.emitFiniteFloatProduct(a: FloatRef, b: FloatRef, result: FloatRef) {
    fun coordinate(ref: FloatRef): FloatCoordinate = when (ref) {
        is FloatRef.Var -> ref.bk
        is FloatRef.Const -> resolveFloatElement(FznExpr.FloatLit(ref.value),
            "__finite_product_${floatVars.size}")
    }
    val first = FloatRef.Var(coordinate(a))
    val second = FloatRef.Var(coordinate(b))
    val output = coordinate(result).varId
    val aValues = finiteChoices(first)
    val bValues = finiteChoices(second)
    val selectA = aValues != null && (bValues == null || aValues.size <= bValues.size)
    val values = if (selectA) aValues else bValues
    if (values == null) {
        factors.add(ContinuousProduct(first.bk.varId, second.bk.varId, output))
        return
    }
    val selected = if (selectA) first else second
    val tolerance = sourceSemantics.effective.feasibilityTolerance
    val guards = tolerance?.takeUnless { it.isExact }?.let { productChoiceGuards(selected.bk, values, it) }
    factors.add(ContinuousProduct(first.bk.varId, second.bk.varId, output, selected.bk.varId, values, guards))
}

private fun FlatZincCompiler.productChoiceGuards(
    operand: FloatCoordinate, members: DoubleArray, tolerance: SourceTolerance,
): IntArray? {
    if (operand.lo == operand.hi) return intArrayOf(trueLit())
    val element = finiteFloatElements[operand.varId] ?: return null
    val positions = element.values.indices.groupBy { canonicalProductValue(element.values[it]) }
    if (positions.keys != members.map(::canonicalProductValue).toSet() ||
        !separatedProductMembers(positions.keys, tolerance)
    ) return null
    val guards = run {
        val index = requireNotNull(element.elementIndex)
        if (index is FznExpr.IntLit) {
            val position = index.value - 1L
            val truth = trueLit()
            return@run positions.mapValues { (_, matches) ->
                if (matches.any { it.toLong() == position }) truth else Lit.negate(truth)
            }
        }
        val column = resolveIntVar(index)
        // A guard follows the original index, so it introduces no additional assignment per source leaf.
        positions.mapValues { (_, matches) ->
            val alternatives = matches.map { reifyLinear(longArrayOf(1), intArrayOf(column), LinearOp.EQ, it + 1L) }
            alternatives.singleOrNull() ?: tseitinOr(alternatives)
        }
    }
    return IntArray(members.size) { guards.getValue(canonicalProductValue(members[it])) }
}

private fun separatedProductMembers(members: Set<Double>, tolerance: SourceTolerance): Boolean {
    if (members.size <= 1) return true
    val absolute = BigFraction.of(tolerance.absolute.numerator, tolerance.absolute.denominator)
    val relative = BigFraction.of(tolerance.relative.numerator, tolerance.relative.denominator)
    if (relative >= BigFraction.ONE) return false
    val relativeRadius = relative * (BigFraction.ONE - relative).reciprocal()
    // A selected constant c permits |x-c| <= max(absTol, relTol*max(|x|, |c|)).
    // Bounding |x| by |c| + |x-c| gives a conservative interval shared by the element and product checks.
    fun radius(value: BigFraction): BigFraction {
        val magnitude = if (value.signum() < 0) value.negated() else value
        val relativeSlack = relativeRadius * magnitude
        return if (absolute > relativeSlack) absolute else relativeSlack
    }
    return members.sorted().map { requireNotNull(BigFraction.ofDouble(it)) }.zipWithNext().all { (left, right) ->
        right - left > radius(left) + radius(right)
    }
}

private fun canonicalProductValue(value: Double): Double = if (value == 0.0) 0.0 else value

internal fun FlatZincCompiler.exactFloatValueLiteral(variable: Int, value: Double): Int {
    val canonical = if (value == 0.0) 0.0 else value
    return floatValueLiterals.getOrPut(variable to canonical) {
        if (variable in affineFloatImages) {
            val literal = Lit.make(newBool(), true)
            postExactFloatLinear(
                doubleArrayOf(1.0),
                intArrayOf(variable),
                LinearOp.EQ,
                canonical,
                reifier = literal,
            )
            return@getOrPut literal
        }
        val integer = integerFloatSources[variable]
        if (integer != null && canonical >= -9007199254740992.0 && canonical <= 9007199254740992.0 &&
            canonical.toLong().toDouble() == canonical
        ) {
            reifyLinear(longArrayOf(1L), intArrayOf(integer), LinearOp.EQ, canonical.toLong())
        } else {
            reifyRealLinear(doubleArrayOf(1.0), intArrayOf(variable), LinearOp.EQ, canonical)
        }
    }
}

private fun FlatZincCompiler.finiteChoices(ref: FloatRef): DoubleArray? {
    val variable = (ref as? FloatRef.Var)?.bk ?: return null
    return if (variable.lo == variable.hi) doubleArrayOf(variable.lo) else finiteFloatChoices[variable.varId]
}
