package com.eignex.klause.arithmetic.difference

import com.eignex.klause.ir.LinearOp
import com.eignex.util.numbers.BigFraction

internal class RealDifferenceEdge(
    source: Int,
    target: Int,
    val bound: BigFraction,
    strict: Boolean = false,
    guard: Int = ALWAYS,
    domainBound: Boolean = false,
) : DifferenceConstraint(source, target, strict, guard, domainBound) {
    internal companion object {
        const val ALWAYS: Int = DifferenceEdge.ALWAYS
    }
}

internal class RealDifferenceDisequality(
    val source: Int,
    val target: Int,
    val bound: BigFraction,
    val guard: Int = RealDifferenceEdge.ALWAYS,
)

@Suppress("ReturnCount", "LongParameterList")
internal fun appendRealDifferenceEdges(
    vars: IntArray,
    coeff: (Int) -> BigFraction,
    op: LinearOp,
    bound: BigFraction,
    strict: Boolean,
    zero: Int,
    guard: Int,
    out: MutableList<RealDifferenceEdge>,
    disequalities: MutableList<RealDifferenceDisequality>? = null,
): Boolean {
    if (strict && (op == LinearOp.EQ || op == LinearOp.NE)) return false
    var varA = -1
    var coeffA = BigFraction.ZERO
    var varB = -1
    var coeffB = BigFraction.ZERO
    for (k in vars.indices) {
        val c = coeff(k)
        if (c.isZero) continue
        val v = vars[k]
        when {
            varA == -1 || varA == v -> {
                varA = v
                coeffA += c
            }

            varB == -1 || varB == v -> {
                varB = v
                coeffB += c
            }

            else -> return false
        }
    }
    if (coeffA.isZero) {
        varA = varB
        coeffA = coeffB
        varB = -1
        coeffB = BigFraction.ZERO
    }
    if (coeffB.isZero) varB = -1
    if (varA == -1) return false
    val hi: Int
    val lo: Int
    val scale: BigFraction
    if (varB == -1) {
        if (coeffA.signum() > 0) {
            hi = varA
            lo = zero
            scale = coeffA
        } else {
            hi = zero
            lo = varA
            scale = coeffA.negated()
        }
    } else {
        if (!(coeffA + coeffB).isZero) return false
        if (coeffA.signum() > 0) {
            hi = varA
            lo = varB
            scale = coeffA
        } else {
            hi = varB
            lo = varA
            scale = coeffB
        }
    }
    val scaledBound = if (scale == BigFraction.ONE) bound else bound * scale.reciprocal()
    return emitRealDifferenceRelation(lo, hi, scaledBound, op, strict, guard, out, disequalities)
}

@Suppress("LongParameterList")
private fun emitRealDifferenceRelation(
    lo: Int,
    hi: Int,
    scaledBound: BigFraction,
    op: LinearOp,
    strict: Boolean,
    guard: Int,
    out: MutableList<RealDifferenceEdge>,
    disequalities: MutableList<RealDifferenceDisequality>?,
): Boolean = when (op) {
    LinearOp.LE -> {
        out.add(RealDifferenceEdge(lo, hi, scaledBound, strict, guard))
        true
    }

    LinearOp.GE -> {
        out.add(RealDifferenceEdge(hi, lo, scaledBound.negated(), strict, guard))
        true
    }

    LinearOp.EQ -> {
        out.add(RealDifferenceEdge(lo, hi, scaledBound, strict = false, guard = guard))
        out.add(RealDifferenceEdge(hi, lo, scaledBound.negated(), strict = false, guard = guard))
        true
    }

    LinearOp.NE -> {
        if (disequalities == null) {
            false
        } else {
            disequalities.add(RealDifferenceDisequality(lo, hi, scaledBound, guard))
            true
        }
    }
}

@Suppress("LongParameterList")
internal fun appendNegatedRealDifferenceEdges(
    vars: IntArray,
    coeff: (Int) -> BigFraction,
    op: LinearOp,
    bound: BigFraction,
    strict: Boolean,
    zero: Int,
    guard: Int,
    out: MutableList<RealDifferenceEdge>,
    disequalities: MutableList<RealDifferenceDisequality>? = null,
): Boolean = when (op) {
    LinearOp.LE -> appendRealDifferenceEdges(
        vars, coeff, LinearOp.GE, bound, !strict, zero, guard, out, disequalities,
    )

    LinearOp.GE -> appendRealDifferenceEdges(
        vars, coeff, LinearOp.LE, bound, !strict, zero, guard, out, disequalities,
    )

    LinearOp.EQ -> appendRealDifferenceEdges(
        vars, coeff, LinearOp.NE, bound, false, zero, guard, out, disequalities,
    )

    LinearOp.NE -> appendRealDifferenceEdges(
        vars, coeff, LinearOp.EQ, bound, false, zero, guard, out, disequalities,
    )
}
