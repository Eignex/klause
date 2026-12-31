package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.IdentityKey
import com.eignex.klause.util.treeHash
import com.eignex.klause.util.work.ArithmeticInterrupted
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.graph.foldTree
import com.eignex.util.graph.graphsEqual
import com.eignex.util.graph.postOrder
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

private fun SmtModelValues.applicationEqualityKey(root: SmtValue.Application): Any? =
    HashMap<IdentityKey, Any>().postOrder<_, SmtValue, _>(
        root, ::IdentityKey, { checkpoint() }, { it.arguments() },
    ) { node, keys ->
        if (node is SmtValue.Application && keys.isNotEmpty()) {
            CertifiedApplicationKey(node.constructor, keys)
        } else {
            equalityKey(node) ?: return null
        }
    }

private class CertifiedApplicationKey(private val constructor: String, private val arguments: List<Any>) {
    private val hash = treeHash(constructor.hashCode(), arguments)

    override fun hashCode(): Int = hash

    override fun equals(other: Any?): Boolean = other is CertifiedApplicationKey &&
        graphsEqual<Any>(this, other, { (it as? CertifiedApplicationKey)?.arguments.orEmpty() }) { a, b ->
            if (a is CertifiedApplicationKey && b is CertifiedApplicationKey) {
                a.hash == b.hash && a.constructor == b.constructor
            } else {
                a == b
            }
        }
}

private class SmtValueComparison(private val values: SmtModelValues) {
    private val arithmetic by lazy { smtExactArithmetic(values.cancellation) }

    fun equal(left: SmtValue, right: SmtValue): Boolean? {
        var unavailable = false
        values.checkpoint()
        // The graph walk pops the last child first and skips identical pairs. Charge every edge at expansion.
        val equal = graphsEqual(left, right, { it.arguments().asReversed() }) { a, b ->
            val same: Boolean? = when {
                a is SmtValue.Application && b is SmtValue.Application -> {
                    val matches = a.constructor == b.constructor && a.arguments.size == b.arguments.size
                    if (matches && a.arguments.isNotEmpty()) values.checkpoint(a.arguments.size.toLong())
                    matches
                }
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
            if (same == null) unavailable = true
            same != false
        }
        return if (equal && unavailable) null else equal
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
        if (cancellation.stoppedAfter(units)) throw CancellationException("SMT semantic comparison interrupted")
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
    return foldTree<SExpr, BigFraction>(root, { checkpoint(1) }, { node ->
        when (node) {
            is SExpr.Atom -> emptyList()
            is SExpr.SList -> {
                val arity = when (node.headText) {
                    "-" -> 1
                    "/" -> 2
                    else -> return null
                }
                if (node.items.size != arity + 1) return null
                node.items.drop(1)
            }
        }
    }) { node, values ->
        when {
            node is SExpr.Atom -> atom(node.text) ?: return null
            values.size == 1 -> values.single().negated()
            values.last().isZero -> return null
            else -> arithmetic.divide(values.first(), values.last())
        }
    }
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
