package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

// A `Long` overflow promotes the fold to Wide; narrow folds avoid big-integer allocation.
@InternalKlauseApi
sealed interface IntComb {
    val coeffs: Map<Int, *>

    @InternalKlauseApi
    class Narrow(override val coeffs: Map<Int, Long>, val constant: Long) : IntComb {
        fun asSimpleVar(): Int? =
            if (constant == 0L && coeffs.size == 1 && coeffs.values.first() == 1L) coeffs.keys.first() else null
    }

    @InternalKlauseApi
    data class Wide(override val coeffs: Map<Int, BigInt>, val constant: BigInt) : IntComb {
        fun scaled(k: BigInt): Wide = Wide(coeffs.mapValues { it.value * k }, constant * k)
    }

    fun toWide(): Wide = when (this) {
        is Narrow -> Wide(coeffs.mapValues { bigIntOf(it.value) }, bigIntOf(constant))
        is Wide -> this
    }

    fun withoutZeroTerms(): IntComb = when (this) {
        is Narrow -> Narrow(coeffs.filterValues { it != 0L }, constant)
        is Wide -> Wide(coeffs.filterValues { it != BIG_ZERO }, constant)
    }

    fun isConstant(): Boolean = when (this) {
        is Narrow -> coeffs.values.all { it == 0L }
        is Wide -> coeffs.values.all { it == BIG_ZERO }
    }
}

@InternalKlauseApi
fun intVariableTerm(variable: Int): IntComb = IntComb.Narrow(mapOf(variable to 1L), 0L)

private inline fun tryNarrow(fold: () -> Unit) {
    try {
        fold()
    } catch (_: ArithmeticException) {
        // Retry with arbitrary precision.
    }
}

// One mutable accumulator keeps work linear in operand count.
@InternalKlauseApi
fun sumIntCombs(combs: List<IntComb>, negateTail: Boolean = false): IntComb {
    if (combs.all { it is IntComb.Narrow }) {
        tryNarrow {
            val m = HashMap<Int, Long>()
            var constant = 0L
            for (idx in combs.indices) {
                val lin = combs[idx] as IntComb.Narrow
                val s = if (negateTail && idx > 0) -1L else 1L
                for ((v, c) in lin.coeffs) m[v] = addExact(m[v] ?: 0L, mulExact(s, c))
                constant = addExact(constant, mulExact(s, lin.constant))
            }
            return IntComb.Narrow(m, constant)
        }
    }
    val m = HashMap<Int, BigInt>()
    var constant = BIG_ZERO
    for (idx in combs.indices) {
        val w = combs[idx].toWide()
        val neg = negateTail && idx > 0
        for ((v, c) in w.coeffs) m[v] = (m[v] ?: BIG_ZERO) + (if (neg) -c else c)
        constant += if (neg) -w.constant else w.constant
    }
    return IntComb.Wide(m, constant)
}

@InternalKlauseApi
fun scaleIntComb(a: IntComb, k: Long): IntComb {
    if (a is IntComb.Narrow) {
        tryNarrow {
            return IntComb.Narrow(a.coeffs.mapValues { mulExact(it.value, k) }, mulExact(a.constant, k))
        }
    }
    return a.toWide().scaled(bigIntOf(k))
}

@InternalKlauseApi
sealed class LinRelation(val vars: IntArray, val op: LinearOp) {
    @InternalKlauseApi
    class LongRel(vars: IntArray, op: LinearOp, val coeffs: LongArray, val bound: Long) : LinRelation(vars, op) {
        inline fun <T> withUnitCoefficient(emit: (Int, LinearOp, Long) -> T): T? = when {
            vars.size != 1 -> null
            coeffs[0] == 1L -> emit(vars[0], op, bound)
            coeffs[0] == -1L && bound != Long.MIN_VALUE -> emit(vars[0], op.mirrored(), -bound)
            else -> null
        }
    }

    @InternalKlauseApi
    class WideRel(vars: IntArray, op: LinearOp, val coeffs: Array<BigInt>, val bound: BigInt) : LinRelation(vars, op)

    fun constantOutcome(): Boolean? {
        if (vars.isNotEmpty()) return null
        return when (this) {
            is LongRel -> constRelationHolds(op, bound)
            is WideRel -> constRelationHolds(op, bound)
        }
    }

    fun factor(): Linear = when (this) {
        is LongRel -> Linear(coeffs, vars, op, bound)
        is WideRel -> Linear(vars, coeffs, op, bound)
    }
}

// Fold strictness into the bound. A wide fold whose values all fit Long returns a LongRel.
@InternalKlauseApi
fun intRelation(a: IntComb, b: IntComb, op: LinearOp, delta: Long = 0L): LinRelation {
    if (a is IntComb.Narrow && b is IntComb.Narrow) {
        tryNarrow {
            val combined = HashMap(a.coeffs)
            for ((v, c) in b.coeffs) combined[v] = subExact(combined[v] ?: 0L, c)
            combined.entries.removeAll { it.value == 0L }
            val bound = addExact(subExact(b.constant, a.constant), delta)
            val vars = combined.keys.toIntArray()
            return LinRelation.LongRel(vars, op, LongArray(vars.size) { combined.getValue(vars[it]) }, bound)
        }
    }
    val aw = a.toWide()
    val bw = b.toWide()
    val combined = HashMap(aw.coeffs)
    for ((v, c) in bw.coeffs) combined[v] = (combined[v] ?: BIG_ZERO) - c
    combined.entries.removeAll { it.value == BIG_ZERO }
    val bound = bw.constant - aw.constant + bigIntOf(delta)
    val vars = combined.keys.toIntArray()
    val coeffs = Array(vars.size) { combined.getValue(vars[it]) }
    if (bound.fitsLong() && coeffs.all { it.fitsLong() }) {
        val narrow = LongArray(vars.size) { coeffs[it].toLongExact() }
        return LinRelation.LongRel(vars, op, narrow, bound.toLongExact())
    }
    return LinRelation.WideRel(vars, op, coeffs, bound)
}

@InternalKlauseApi
fun constProduct(consts: List<IntComb>): IntComb {
    if (consts.all { it is IntComb.Narrow }) {
        tryNarrow {
            var p = 1L
            for (c in consts) p = mulExact(p, (c as IntComb.Narrow).constant)
            return IntComb.Narrow(emptyMap(), p)
        }
    }
    var p = BIG_ONE
    for (c in consts) p *= c.toWide().constant
    return if (p.fitsLong()) {
        IntComb.Narrow(emptyMap(), p.toLongExact())
    } else {
        IntComb.Wide(emptyMap(), p)
    }
}

@InternalKlauseApi
fun scaleByConst(term: IntComb, k: IntComb): IntComb = when (k) {
    is IntComb.Narrow -> scaleIntComb(term, k.constant)
    is IntComb.Wide -> term.toWide().scaled(k.constant)
}
