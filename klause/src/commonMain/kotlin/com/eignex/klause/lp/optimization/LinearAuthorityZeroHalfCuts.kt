package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import kotlin.math.sqrt

internal class LinearAuthorityZeroHalfCuts(
    private val point: Map<SourceCoordinate, Double>,
    private val cancellation: ExecutionControl,
    private val limits: LinearAuthorityAggregateLimits,
    private val observe: (String, Long) -> Unit,
) {
    private class Input(
        val owner: Int?, val source: SourceInequality, val premise: SourceDerivation,
        val scale: BigFraction, val rhs: BigFraction, val rounded: Boolean,
        val columns: IntArray, val slack: Double,
    )

    private class ParityRow(val columns: IntArray, val inputs: IntArray, val oddRhs: Boolean)

    private val meter = AggregateMeter(limits, cancellation, observe)

    fun discover(query: LinearAuthorityQuery, premiseCount: Int, maximum: Int): List<LinearAuthorityCut> {
        if (maximum == 0) return emptyList()
        val cuts = ArrayList<LinearAuthorityCut>()
        try {
            meter.reserve(1L, 192L)
            val inputs = scan(query, premiseCount)
            meter.reserve(inputs.size.toLong(), 64L + inputs.size * 16L)
            inputs.sortWith { left, right ->
                meter.reserve(1L)
                val order = left.slack.compareTo(right.slack)
                if (order == 0) left.columns.size.compareTo(right.columns.size) else order
            }
            val pivots = MutableIntObjectMap<ParityRow>(initialCapacity = 1)
            for ((id, input) in inputs.withIndex()) {
                meter.reserve(1L, 80L)
                var row = ParityRow(input.columns, intArrayOf(id), odd(input.rhs))
                while (row.columns.isNotEmpty()) {
                    meter.reserve(1L)
                    val pivot = row.columns[0]
                    val earlier = pivots[pivot]
                    if (earlier == null) {
                        meter.reserve(1L, 64L)
                        pivots.put(pivot, row)
                        break
                    }
                    meter.reserve(1L, 48L)
                    // Parity provenance gives each original side a weight of zero or one before half scaling.
                    row = ParityRow(xor(row.columns, earlier.columns), xor(row.inputs, earlier.inputs),
                        row.oddRhs xor earlier.oddRhs)
                    observe("ZeroHalfEliminations", 1L)
                }
                if (row.columns.isNotEmpty() || !row.oddRhs || row.inputs.size < 3) continue
                val cut = reconstruct(inputs, row.inputs) ?: continue
                meter.reserve(1L, 16L)
                cuts += cut
                observe("ZeroHalfCandidates", 1L)
                if (cuts.size >= maximum) stopAggregate("RetentionLimit")
            }
            observe("ZeroHalfSearchComplete", 1L)
        } catch (stop: AggregateStop) {
            observe("ZeroHalf${stop.reason}", 1L)
        }
        return cuts
    }

    private fun scan(query: LinearAuthorityQuery, premiseCount: Int): MutableList<Input> {
        val inputs = ArrayList<Input>()
        val scanLimits = limits.copy(work = limits.work / 2, allocation = limits.allocation / 2)
        val scanMeter = AggregateMeter(scanLimits, ExecutionControl { cancellation() }) { name, count ->
            if (name == "AggregateWork") meter.reserve(count)
            if (name == "AggregateAllocation") meter.reserve(0L, count)
        }
        try {
            for ((index, cited) in query.cited.withIndex()) {
                scanMeter.reserve(1L)
                val owner = if (index < premiseCount) index else null
                if (index in query.inactive || (owner == null && cited.second !is SourceDerivation.Assumption)) {
                    continue
                }
                val row = try {
                    input(owner, cited.first, cited.second, scanMeter)
                } catch (stop: AggregateStop) {
                    if (stop.reason != "ScalarLimit") throw stop
                    observe("ZeroHalfInputScalarLimit", 1L)
                    null
                } ?: continue
                scanMeter.reserve(1L, 128L)
                inputs += row
                observe(if (row.source.supportSize == 1) "ZeroHalfTightBounds" else "ZeroHalfTightRows", 1L)
            }
            observe("ZeroHalfScanComplete", 1L)
        } catch (stop: AggregateStop) {
            if (stop.reason == "Stopped") throw stop
            observe("ZeroHalfScan${stop.reason}", 1L)
        }
        return inputs
    }

    private fun input(
        owner: Int?, source: SourceInequality, premise: SourceDerivation, meter: AggregateMeter,
    ): Input? {
        if (source.supportSize == 0 || !fitsScalar(source.rhs)) return null
        val scale = if (source.supportSize == 1) {
            val id = checkNotNull(source.singleCoordinate())
            if (id.kind != SourceCoordinate.Kind.Integer) return null
            val coefficient = checkNotNull(source.coefficient(id))
            if (!fitsScalar(coefficient)) return null
            meter.arithmetic(BigFraction.ONE, coefficient)
            val magnitude = if (coefficient > BigFraction.ZERO) coefficient else coefficient.negated()
            meter.number(magnitude.reciprocal())
        } else BigFraction.ONE
        val scaledRhs = if (scale == BigFraction.ONE) source.rhs else {
            meter.arithmetic(source.rhs, scale)
            val value = source.rhs * scale
            if (!fitsScalar(value)) return null
            value
        }
        val rounded = source.strict || scaledRhs.den != BIG_ONE
        val rhs = if (rounded) roundedRhs(scaledRhs, source.strict, meter) else scaledRhs
        val rounding = if (rounded) meter.add(scaledRhs, rhs.negated()).toDouble() else 0.0
        var slack = rhs.toDouble()
        meter.reserve(1L, 32L + source.supportSize * 8L)
        val columns = IntArray(source.supportSize)
        var size = 0
        val integral = source.forEachCoefficient { coordinate, value ->
            meter.reserve(4L, 32L)
            if (coordinate.kind != SourceCoordinate.Kind.Integer || !fitsScalar(value)) return@forEachCoefficient false
            val coefficient = if (scale == BigFraction.ONE) value else meter.multiply(scale, value)
            if (coefficient.den != BIG_ONE) return@forEachCoefficient false
            val x = point[coordinate] ?: return@forEachCoefficient false
            slack -= coefficient.toDouble() * x
            if (odd(coefficient)) columns[size++] = coordinate.id
            true
        }
        // A half cut can gain at most one half unit over the integral row sum.
        if (!integral || !slack.isFinite() || slack + rounding < -POINT_TOLERANCE || slack >= 1.0) return null
        meter.reserve(sortWork(size))
        columns.sort(0, size)
        return Input(owner, source, premise, scale, rhs, rounded, columns.copyOf(size), maxOf(0.0, slack))
    }

    private fun reconstruct(inputs: List<Input>, included: IntArray): LinearAuthorityCut? {
        meter.reserve(included.size.toLong())
        if (included.count { inputs[it].source.supportSize > 1 } < 3) return null
        observe("ZeroHalfReconstructions", 1L)
        var proofBytes = 256L
        for (id in included) {
            val premise = inputs[id].premise
            proofBytes += 256L + (limits.scalarBits + 7L) / 4L +
                if (premise is SourceDerivation.Premise) premise.id.length * 2L else 32L
        }
        if (proofBytes > limits.proofBytes) {
            observe("ZeroHalfProofLimit", 1L)
            return null
        }
        return try {
            reconstructExact(inputs, included, proofBytes)
        } catch (stop: AggregateStop) {
            if (stop.reason != "ScalarLimit") throw stop
            observe("ZeroHalfScalarLimit", 1L)
            null
        }
    }

    private fun reconstructExact(inputs: List<Input>, included: IntArray, proofBytes: Long): LinearAuthorityCut? {
        meter.reserve(included.size.toLong(), proofBytes)
        val coefficients = LinkedHashMap<SourceCoordinate, BigFraction>()
        val owners = linkedSetOf<Int>()
        val terms = ArrayList<SourceDerivation.Combination.Term>()
        var rhs = BigFraction.ZERO
        for (id in included) {
            val input = inputs[id]
            rhs = meter.add(rhs, input.rhs)
            input.owner?.let(owners::add)
            input.source.forEachCoefficient { coordinate, value ->
                meter.reserve(1L, 64L)
                val scaled = if (input.scale == BigFraction.ONE) value else meter.multiply(value, input.scale)
                coefficients[coordinate] = meter.add(coefficients[coordinate] ?: BigFraction.ZERO, scaled)
                true
            }
            terms += input.halfTerm(meter)
        }
        if (rhs.den != BIG_ONE || !odd(rhs)) return null
        var activity = 0.0
        var normSquared = 0.0
        for (entry in coefficients.entries) {
            meter.reserve(4L)
            if (entry.value.den != BIG_ONE || odd(entry.value)) return null
            val half = meter.multiply(entry.value, HALF)
            entry.setValue(half)
            val value = half.toDouble()
            activity += value * point.getValue(entry.key)
            normSquared += value * value
        }
        val bound = roundedRhs(meter.multiply(rhs, HALF), false, meter)
        val efficacy = (activity - bound.toDouble()) / sqrt(normSquared)
        if (normSquared == 0.0 || !efficacy.isFinite() || efficacy < CutPool.MIN_EFFICACY) return null
        val proof = SourceDerivation.IntegerRounding(SourceDerivation.Combination(terms))
        meter.reserve(coefficients.size.toLong(), 128L + coefficients.size * 128L)
        return LinearAuthorityCut(owners.first(), SourceInequality(coefficients, bound), proof,
            owners = owners, family = CutFamily.SOURCE_ZERO_HALF)
    }

    private fun Input.halfTerm(meter: AggregateMeter): SourceDerivation.Combination.Term {
        if (!rounded) return SourceDerivation.Combination.Term(meter.multiply(scale, HALF), premise)
        val scaled = if (scale == BigFraction.ONE) premise
        else SourceDerivation.Combination(listOf(SourceDerivation.Combination.Term(scale, premise)))
        return SourceDerivation.Combination.Term(HALF, SourceDerivation.IntegerRounding(scaled))
    }

    private fun fitsScalar(value: BigFraction): Boolean =
        maxOf(value.num.magnitudeBitLength(), value.den.magnitudeBitLength()) <= limits.scalarBits

    private fun xor(left: IntArray, right: IntArray): IntArray {
        val size = left.size + right.size
        meter.reserve(1L + size, 32L + size * 8L)
        val result = IntArray(size)
        var a = 0
        var b = 0
        var used = 0
        while (a < left.size && b < right.size) {
            when {
                left[a] < right[b] -> result[used++] = left[a++]
                left[a] > right[b] -> result[used++] = right[b++]
                else -> {
                    a++
                    b++
                }
            }
        }
        while (a < left.size) result[used++] = left[a++]
        while (b < right.size) result[used++] = right[b++]
        return result.copyOf(used)
    }

    private companion object {
        val TWO = BigFraction.ofLong(2).num
        val HALF = BigFraction.ofLong(2).reciprocal()
        const val POINT_TOLERANCE = 1e-7

        fun odd(value: BigFraction): Boolean = !value.num.rem(TWO).isZero()

        fun sortWork(size: Int): Long = size.toLong() * (Int.SIZE_BITS - size.countLeadingZeroBits())

        fun roundedRhs(value: BigFraction, strict: Boolean, meter: AggregateMeter): BigFraction {
            meter.arithmetic(value, BigFraction.ONE)
            return meter.number(if (strict) BigFraction.of(value.ceilInteger(), BIG_ONE) - BigFraction.ONE
            else BigFraction.of(value.negated().ceilInteger(), BIG_ONE).negated())
        }
    }
}
