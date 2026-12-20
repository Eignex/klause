package com.eignex.klause.bench.profile

import com.eignex.util.numbers.BigFraction
import java.io.File
import java.math.BigInteger
import java.util.concurrent.ConcurrentLinkedQueue

// Signed widths are exact for the asymmetric minimum of each two's-complement type.
private fun BigInteger.width(): Int = when (bitLength()) {
    in 0..31 -> 0
    in 32..63 -> 1
    in 64..127 -> 2
    in 128..255 -> 3
    in 256..511 -> 4
    else -> 5
}

private fun BigFraction.width() = maxOf(num.width(), den.width())

private enum class Op {
    PLUS, MINUS, TIMES, COMPARE, RECIPROCAL, NEGATED, CEILING, DOUBLE,
    ADD, SUBTRACT, MULTIPLY, DIVIDE, REMAINDER, GCD, SHIFT_LEFT, SHIFT_RIGHT, INTEGER_COMPARE,
}

private class Counts {
    val rows = LongArray(Op.entries.size * 3 * 6 * 6 * 6)
    var peak = -1

    fun record(op: Op, group: Int, input: Int, output: Int, high: Int) {
        rows[(((op.ordinal * 3 + group) * 6 + input) * 6 + output) * 6 + high]++
    }
}

// These calls replace only the matching virtual invocations in the diagnostic JVM.
internal object ArithmeticWidths {
    private val threads = ConcurrentLinkedQueue<Counts>()
    private val current = ThreadLocal.withInitial { Counts().also { threads.add(it) } }

    private inline fun <T> fraction(
        op: Op, a: BigFraction, b: BigFraction?, resultWidth: (T) -> Int, operation: () -> T,
    ): T {
        val c = current.get()
        val previous = c.peak
        val input = maxOf(a.width(), b?.width() ?: 0)
        val shape = when {
            b == null -> 0
            a.den == BigInteger.ONE && b.den == BigInteger.ONE -> 0
            a.den == b.den -> 1
            else -> 2
        }
        c.peak = input
        try {
            val result = operation()
            val output = resultWidth(result)
            c.record(op, shape, input, output, maxOf(output, c.peak))
            return result
        } finally {
            c.peak = if (previous < 0) -1 else maxOf(previous, c.peak)
        }
    }

    private fun integer(op: Op, a: BigInteger, b: BigInteger?, result: BigInteger): BigInteger {
        val c = current.get()
        val input = maxOf(a.width(), b?.width() ?: 0)
        val output = result.width()
        val high = maxOf(input, output)
        c.record(op, if (c.peak < 0) 0 else 1, input, output, high)
        if (c.peak >= 0) c.peak = maxOf(c.peak, high)
        return result
    }

    @JvmStatic fun plus(a: BigFraction, b: BigFraction) = fraction(Op.PLUS, a, b, { it.width() }) { a + b }
    @JvmStatic fun minus(a: BigFraction, b: BigFraction) = fraction(Op.MINUS, a, b, { it.width() }) { a - b }
    @JvmStatic fun times(a: BigFraction, b: BigFraction) = fraction(Op.TIMES, a, b, { it.width() }) { a * b }
    @JvmStatic fun compareTo(a: BigFraction, b: BigFraction) = fraction(Op.COMPARE, a, b, { 0 }) { a.compareTo(b) }
    @JvmStatic fun reciprocal(a: BigFraction) = fraction(Op.RECIPROCAL, a, null, { it.width() }) { a.reciprocal() }
    @JvmStatic fun negated(a: BigFraction) = fraction(Op.NEGATED, a, null, { it.width() }) { a.negated() }
    @JvmStatic fun ceilInteger(a: BigFraction) = fraction(Op.CEILING, a, null, { it.width() }) { a.ceilInteger() }
    @JvmStatic fun toDouble(a: BigFraction) = fraction(Op.DOUBLE, a, null, { 0 }) { a.toDouble() }

    @JvmStatic fun add(a: BigInteger, b: BigInteger) = integer(Op.ADD, a, b, a.add(b))
    @JvmStatic fun subtract(a: BigInteger, b: BigInteger) = integer(Op.SUBTRACT, a, b, a.subtract(b))
    @JvmStatic fun multiply(a: BigInteger, b: BigInteger) = integer(Op.MULTIPLY, a, b, a.multiply(b))
    @JvmStatic fun divide(a: BigInteger, b: BigInteger) = integer(Op.DIVIDE, a, b, a.divide(b))
    @JvmStatic fun remainder(a: BigInteger, b: BigInteger) = integer(Op.REMAINDER, a, b, a.remainder(b))
    @JvmStatic fun gcd(a: BigInteger, b: BigInteger) = integer(Op.GCD, a, b, a.gcd(b))
    @JvmStatic fun shiftLeft(a: BigInteger, n: Int) = integer(Op.SHIFT_LEFT, a, null, a.shiftLeft(n))
    @JvmStatic fun shiftRight(a: BigInteger, n: Int) = integer(Op.SHIFT_RIGHT, a, null, a.shiftRight(n))
    @JvmStatic fun compareTo(a: BigInteger, b: BigInteger): Int {
        integer(Op.INTEGER_COMPARE, a, b, BigInteger.ZERO)
        return a.compareTo(b)
    }

    private fun write(file: File) {
        val total = Counts()
        for (c in threads) for (i in c.rows.indices) total.rows[i] += c.rows[i]
        val widths = listOf("32", "64", "128", "256", "512", "wide")
        file.printWriter().use { out ->
            out.println("operation,group,input,result,peak,count")
            for ((i, count) in total.rows.withIndex()) {
                if (count == 0L) continue
                val op = Op.entries[i / 648]
                val group = i / 216 % 3
                val label = when {
                    op >= Op.ADD -> if (group == 0) "outside" else "nested"
                    op >= Op.RECIPROCAL -> "unary"
                    else -> listOf("integers", "equal", "different")[group]
                }
                out.println(listOf(op, label, widths[i / 36 % 6], widths[i / 6 % 6], widths[i % 6], count).joinToString(","))
            }
        }
    }

    @JvmStatic
    fun main(args: Array<String>) {
        val entry = Class.forName("com.eignex.klause.cli.MainKt").getMethod("runCli", Array<String>::class.java)
        val code = try {
            entry.invoke(null, args.drop(1).toTypedArray()) as Int
        } finally {
            write(File(args.first()))
        }
        check(code == 0) { "CLI exit $code" }
    }
}
