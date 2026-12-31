package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

// Consumers can read the displayed coordinates as binary64 values or as exact decimal text.
@InternalKlauseApi
fun RealToleranceScope.acceptsPublished(
    source: Problem,
    sample: Sample,
    policy: SourceTolerance,
    control: ExecutionControl,
): Boolean {
    fun accepts(reals: List<BigFraction>): Boolean {
        val point = sample.copy(reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
        return verify(source, point, policy, control, integerRows = false) is Verification.Accepted
    }
    val binary = List(sample.numRealVars) { id ->
        if (control.stoppedAfter()) return false
        BigFraction.ofDouble(sample.approximateRealValue(id)) ?: return false
    }
    if (!accepts(binary)) return false
    val decimals = List(sample.numRealVars) {
        if (control.stoppedAfter()) return false
        decimalValue(sample.approximateRealValue(it))
    }
    return accepts(decimals)
}

@InternalKlauseApi
fun adjacentPublishedReals(
    original: DoubleArray,
    control: ExecutionControl,
    accepts: (DoubleArray) -> Boolean,
): DoubleArray? {
    val pending = prepareAdjacentPublishedReals(original, control, accepts)
    while (true) pending.next()?.let { return it.values }
}

@InternalKlauseApi
class AdjacentPublishedPoint(val values: DoubleArray?)

@InternalKlauseApi
fun prepareAdjacentPublishedReals(
    original: DoubleArray,
    control: ExecutionControl,
    accepts: (DoubleArray) -> Boolean,
): Iterator<AdjacentPublishedPoint?> = sequence {
    if (control()) {
        yield(AdjacentPublishedPoint(null))
        return@sequence
    }
    val values = original.copyOf()
    var accepted = false
    suspend fun SequenceScope<AdjacentPublishedPoint?>.checked(): Boolean {
        if (control.stoppedAfter()) return true
        accepted = accepts(values)
        if (accepted || control()) return true
        yield(null)
        return false
    }
    var finished = false
    for (direction in 1..2) {
        for (id in values.indices) values[id] = adjacent(original[id], direction)
        if (checked()) {
            finished = true
            break
        }
    }
    if (!finished) {
        original.copyInto(values)
        // Isolated changes get a turn before combinations in coordinate order.
        isolated@ for (id in values.indices) {
            for (direction in 1..2) {
                values[id] = adjacent(original[id], direction)
                if (checked()) {
                    finished = true
                    break@isolated
                }
            }
            values[id] = original[id]
        }
    }
    val choices = IntArray(values.size)
    while (!finished && !control()) {
        var id = 0
        while (id < choices.size && choices[id] == 2) {
            choices[id] = 0
            values[id] = original[id]
            id++
        }
        if (id == choices.size) break
        choices[id]++
        values[id] = adjacent(original[id], choices[id])
        finished = checked()
    }
    yield(AdjacentPublishedPoint(values.takeIf { accepted }))
}.iterator()

private fun adjacent(value: Double, direction: Int): Double = if (direction == 1) value.nextUp() else value.nextDown()

// Double.toString emits at most seventeen significant digits and a bounded decimal exponent.
@InternalKlauseApi
fun decimalValue(value: Double): BigFraction {
    val parts = value.toString().lowercase().split('e')
    val mantissa = parts[0]
    val point = mantissa.indexOf('.')
    val scale = (parts.getOrNull(1)?.toInt() ?: 0) - if (point < 0) 0 else mantissa.length - point - 1
    val numerator = parseBigInt(mantissa.replace(".", ""))
    val power = parseBigInt("1" + "0".repeat(abs(scale)))
    return if (scale < 0) BigFraction.of(numerator, power)
    else BigFraction.ofInteger(numerator) * BigFraction.ofInteger(power)
}
