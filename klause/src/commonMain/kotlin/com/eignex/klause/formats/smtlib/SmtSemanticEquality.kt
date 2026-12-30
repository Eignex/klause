package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.ArithmeticInterrupted
import com.eignex.klause.arithmetic.ArithmeticResourceLimit
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.klause.util.IdentityPair
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.coroutines.cancellation.CancellationException

internal fun smtExactArithmetic(cancellation: ExecutionControl): ExactRealArithmetic =
    ExactRealArithmetic(TranscendentalArithmetic(cancellation = cancellation),
        AlgebraicArithmetic(PolynomialArithmetic(cancellation = cancellation)))

internal fun smtValuesEqual(values: SmtModelValues, left: SmtValue, right: SmtValue): Boolean? =
    smtEqualityAttempt { SmtValueComparison(values).equal(left, right) }

// A key that two values of one sort share exactly when they are equal, or null when only a comparison can tell.
internal fun SmtModelValues.equalityKey(value: SmtValue): Any? = when (value) {
    is SmtValue.Boolean, is SmtValue.BitVector, is SmtValue.Uninterpreted -> value
    is SmtValue.Integer -> BigFraction.ofInteger(parseBigInt(value.value))
    is SmtValue.Real -> exactReal(value)?.rational
    is SmtValue.Application -> if (value.arguments.isEmpty()) value else applicationEqualityKey(value)
    is SmtValue.Array, is SmtValue.Function -> null
}

private val KEY_IN_PROGRESS = Any()

private fun SmtModelValues.applicationEqualityKey(root: SmtValue.Application): Any? {
    val keys = HashMap<IdentityKey, Any>()
    val stack = ArrayList<SmtValue.Application>()
    val indices = ArrayList<Int>()
    stack.add(root)
    indices.add(0)
    keys[IdentityKey(root)] = KEY_IN_PROGRESS
    while (stack.isNotEmpty()) {
        checkpoint()
        val top = stack.lastIndex
        val node = stack[top]
        val idx = indices[top]
        if (idx < node.arguments.size) {
            indices[top] = idx + 1
            val child = node.arguments[idx]
            val childKey = IdentityKey(child)
            val existing = keys[childKey]
            if (existing === KEY_IN_PROGRESS) return null
            if (existing != null) continue
            if (child is SmtValue.Application && child.arguments.isNotEmpty()) {
                keys[childKey] = KEY_IN_PROGRESS
                stack.add(child)
                indices.add(0)
            } else {
                keys[childKey] = equalityKey(child) ?: return null
            }
        } else {
            stack.removeAt(top)
            indices.removeAt(top)
            val argKeys = ArrayList<Any>(node.arguments.size)
            var hash = node.constructor.hashCode()
            for (arg in node.arguments) {
                val key = keys.getValue(IdentityKey(arg))
                argKeys.add(key)
                hash = 31 * hash + key.hashCode()
            }
            hash = 31 * hash + node.arguments.size
            keys[IdentityKey(node)] = CertifiedApplicationKey(node.constructor, argKeys, hash)
        }
    }
    return keys.getValue(IdentityKey(root))
}

private class CertifiedApplicationKey(
    private val constructor: String,
    private val arguments: List<Any>,
    private val cachedHash: Int,
) {
    override fun hashCode(): Int = cachedHash

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is CertifiedApplicationKey) return false
        if (cachedHash != other.cachedHash || constructor != other.constructor ||
            arguments.size != other.arguments.size) return false
        val left = ArrayDeque<Any>()
        val right = ArrayDeque<Any>()
        var seen: HashSet<IdentityPair>? = null
        for (i in arguments.lastIndex downTo 0) {
            left.addLast(arguments[i])
            right.addLast(other.arguments[i])
        }
        while (left.isNotEmpty()) {
            val a = left.removeLast()
            val b = right.removeLast()
            if (a === b) continue
            if (a is CertifiedApplicationKey && b is CertifiedApplicationKey) {
                if (a.cachedHash != b.cachedHash || a.constructor != b.constructor ||
                    a.arguments.size != b.arguments.size) return false
                val pairs = seen ?: HashSet<IdentityPair>().also { seen = it }
                if (!pairs.add(IdentityPair(a, b))) continue
                for (i in a.arguments.lastIndex downTo 0) {
                    left.addLast(a.arguments[i])
                    right.addLast(b.arguments[i])
                }
            } else if (a != b) {
                return false
            }
        }
        return true
    }
}

private class SmtValueComparison(private val values: SmtModelValues) {
    private val arithmetic by lazy { smtExactArithmetic(values.cancellation) }

    fun equal(left: SmtValue, right: SmtValue): Boolean? {
        val work = ArrayDeque<Pair<SmtValue, SmtValue>>()
        var seen: HashSet<IdentityPair>? = null
        work.addLast(left to right)
        var unavailable = false
        while (work.isNotEmpty()) {
            values.checkpoint()
            val (a, b) = work.removeLast()
            if (a === b) continue
            if (a is SmtValue.Application && b is SmtValue.Application) {
                val pairs = seen ?: HashSet<IdentityPair>().also { seen = it }
                if (!pairs.add(IdentityPair(a, b))) continue
                if (a.constructor != b.constructor || a.arguments.size != b.arguments.size) return false
                for (index in a.arguments.indices) work.addLast(a.arguments[index] to b.arguments[index])
                continue
            }
            if (seen != null && !seen.add(IdentityPair(a, b))) continue
            val same: Boolean? = when {
                a is SmtValue.Boolean && b is SmtValue.Boolean -> a.value == b.value
                a is SmtValue.Integer && b is SmtValue.Integer -> parseBigInt(a.value) == parseBigInt(b.value)
                a is SmtValue.BitVector && b is SmtValue.BitVector -> a.bits == b.bits
                a is SmtValue.Uninterpreted && b is SmtValue.Uninterpreted ->
                    a.sort == b.sort && a.identity == b.identity
                numeric(a) && numeric(b) -> {
                    val first = real(a)
                    val second = real(b)
                    if (first == null || second == null) null else arithmetic.compare(first, second)?.let { it == 0 }
                }
                else -> a.semanticEquals(b, values) ?: b.semanticEquals(a, values)
            }
            if (same == false) return false
            if (same == null) unavailable = true
        }
        return if (unavailable) null else true
    }

    private fun numeric(value: SmtValue): Boolean = value is SmtValue.Integer || value is SmtValue.Real

    private fun real(value: SmtValue): ExactRealValue? = when (value) {
        is SmtValue.Integer -> arithmetic.rational(BigFraction.ofInteger(parseBigInt(value.value)))
        is SmtValue.Real -> values.exactReal(value)
        else -> null
    }
}

internal fun smtRationalValue(term: String, cancellation: ExecutionControl): ExactRealValue? = smtEqualityAttempt {
    val arithmetic = smtExactArithmetic(cancellation)
    fun checkpoint(units: Long = 1) {
        cancellation.charge(units)
        if (cancellation()) throw CancellationException("SMT semantic comparison interrupted")
    }
    checkpoint(term.length.toLong())
    val roots = SExprReader(term).readAll()
    if (roots.size != 1) return@smtEqualityAttempt null
    val number = smtRationalTerm(roots.single(), arithmetic.transcendental, ::checkpoint) { text ->
        val pieces = text.split('/')
        if (pieces.size == 2 && pieces.all { isDigits(it.removePrefix("-")) }) {
            val denominator = parseBigInt(pieces[1])
            if (denominator == BIG_ZERO) null else BigFraction.of(parseBigInt(pieces[0]), denominator)
        } else {
            val magnitude = smtDecimalValue(text.removePrefix("-"), arithmetic.transcendental, ::checkpoint)
            checkpoint(text.length.toLong())
            if (text.startsWith('-')) magnitude?.negated() else magnitude
        }
    }
    number?.let(arithmetic::rational)
}

// Folds negations and binary quotients of the numbers [atom] reads, on an explicit stack.
internal inline fun smtRationalTerm(
    root: SExpr,
    arithmetic: TranscendentalArithmetic,
    checkpoint: (Long) -> Unit,
    atom: (String) -> BigFraction?,
): BigFraction? {
    val work = ArrayDeque<Pair<SExpr, Boolean>>()
    val values = ArrayDeque<BigFraction>()
    work.addLast(root to false)
    while (work.isNotEmpty()) {
        checkpoint(1)
        val (node, combine) = work.removeLast()
        when (node) {
            is SExpr.Atom -> values.addLast(atom(node.text) ?: return null)
            is SExpr.SList -> {
                val head = node.headText
                if (node.items.size != (if (head == "-") 2 else 3) || (head != "-" && head != "/")) return null
                if (!combine) {
                    work.addLast(node to true)
                    for (index in node.items.lastIndex downTo 1) work.addLast(node.items[index] to false)
                    continue
                }
                val last = values.removeLast()
                values.addLast(when {
                    head == "-" -> last.negated()
                    last.isZero -> return null
                    else -> arithmetic.divide(values.removeLast(), last)
                })
            }
        }
    }
    return values.single()
}

// An unsigned numeral or decimal, or null for any other text.
internal fun smtDecimalValue(
    text: String,
    arithmetic: TranscendentalArithmetic,
    checkpoint: (Long) -> Unit,
): BigFraction? {
    val parts = text.split('.')
    if (parts.size > 2 || !parts.all(::isDigits)) return null
    var denominator = BigFraction.ONE
    if (parts.size == 2) repeat(parts[1].length) {
        checkpoint(1)
        denominator = arithmetic.multiply(denominator, BigFraction.ofLong(10))
    }
    return BigFraction.of(parseBigInt(parts.joinToString("")), denominator.num)
}

private fun isDigits(text: String): Boolean = text.isNotEmpty() && text.all { it in '0'..'9' }

internal inline fun <T> smtEqualityAttempt(action: () -> T?): T? = try {
    action()
} catch (_: ArithmeticResourceLimit) {
    null
} catch (_: ArithmeticInterrupted) {
    throw CancellationException("SMT semantic comparison interrupted")
} catch (_: RealCertificationUnavailable) {
    null
} catch (_: UnsupportedSmtException) {
    null
}
