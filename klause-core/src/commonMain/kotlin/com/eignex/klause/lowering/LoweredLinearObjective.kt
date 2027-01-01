package com.eignex.klause.lowering

import com.eignex.klause.factor.FactorComponents
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.EXPONENT_BIAS
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.SIGNIFICAND_BITS
import com.eignex.klause.util.SIGNIFICAND_MASK
import com.eignex.klause.util.powerOfTwo
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.shl
import kotlin.math.abs

internal class LoweredLinearObjective(
    val spec: LinearObjectiveSpec,
    val scale: BigFraction,
    val nextReals: Int,
    val fixedConstantAuxIndex: Int = -1,
    val fixedConstantAuxValue: Double = 0.0,
)

internal fun lowerLinearObjective(
    original: LinearSourceObjective,
    columns: IntArray,
    booleans: Int,
    integers: Int,
    reals: Int,
    floating: Boolean,
    numerical: Boolean,
    directRealBounds: Boolean,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    projected: (BigFraction) -> Double,
    stop: ExecutionControl,
): LoweredLinearObjective? = if (floating) {
    lowerFloatingObjective(original, columns, reals, projected, stop)
} else {
    lowerExactOrMixedObjective(
        original, columns, booleans, integers, reals, numerical || directRealBounds,
        factors, constraintFactorCount, stop,
    )
}

// Pure continuous numerical LP/MPS: keep separable costs directly on real columns rather than adding an objective
// equality row that would couple independent constraint blocks. A non-integer constant uses a fixed auxiliary column
// with zero constraint rows.
private fun lowerFloatingObjective(
    original: LinearSourceObjective,
    columns: IntArray,
    reals: Int,
    projected: (BigFraction) -> Double,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    val realCoeffs = DoubleArray(reals)
    val objCols = original.doubleColumns
    val objCoeffs = original.doubleCoeffs
    if (objCols != null && objCoeffs != null) {
        if (stop.stoppedAfter(objCols.size.toLong())) return null
        val seen = BooleanArray(reals)
        var duplicates: MutableIntObjectMap<BigFraction>? = null
        for (i in objCols.indices) {
            val c = objCoeffs[i]
            if (c == 0.0) continue
            val r = Term.realVar(columns[objCols[i]])
            if (!seen[r]) {
                seen[r] = true
                realCoeffs[r] = c
            } else {
                val map = duplicates ?: MutableIntObjectMap<BigFraction>().also { duplicates = it }
                val prev = map[r] ?: checkNotNull(BigFraction.ofDouble(realCoeffs[r]))
                map.put(r, prev + checkNotNull(BigFraction.ofDouble(c)))
            }
        }
        duplicates?.forEach { r, sum -> realCoeffs[r] = projected(sum) }
    } else {
        val sums = arrayOfNulls<BigFraction>(reals)
        for (term in original.termValues) {
            if (stop.stoppedAfter()) return null
            val r = Term.realVar(columns[term.column])
            val c = term.coefficient.fraction()
            sums[r] = sums[r]?.let { it + c } ?: c
        }
        for (r in sums.indices) {
            val sum = sums[r] ?: continue
            if (!sum.isZero) realCoeffs[r] = projected(sum)
        }
    }
    val anyReal = realCoeffs.any { it != 0.0 }
    val constFrac = original.constant.fraction()
    val constLong = constFrac.toObjectiveLongOrNull()
    if (constLong != null) {
        val spec = LinearObjectiveSpec(
            realCoefficients = if (anyReal) realCoeffs else emptyDoubleArray(),
            constant = constLong,
        )
        return LoweredLinearObjective(spec, BigFraction.ONE, reals)
    }
    val constDouble = if (original.constant.isExactDouble) {
        original.constant.exactDoubleOrNaN
    } else {
        projected(constFrac)
    }
    val expanded = realCoeffs.copyOf(reals + 1)
    expanded[reals] = 1.0
    return LoweredLinearObjective(
        LinearObjectiveSpec(realCoefficients = expanded),
        BigFraction.ONE,
        nextReals = reals + 1,
        fixedConstantAuxIndex = reals,
        fixedConstantAuxValue = constDouble,
    )
}

private fun lowerExactOrMixedObjective(
    original: LinearSourceObjective,
    columns: IntArray,
    booleans: Int,
    integers: Int,
    initialReals: Int,
    allowDirectRealBounds: Boolean,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    val boolRat = MutableList(booleans) { BigFraction.ZERO }
    val intRat = MutableList(integers) { BigFraction.ZERO }
    val realRat = MutableList(initialReals) { BigFraction.ZERO }
    for (term in original.termValues) {
        if (stop.stoppedAfter()) return null
        val reference = columns[term.column]
        val coeff = term.coefficient.fraction()
        if (coeff.isZero) continue
        when {
            Term.isBool(reference) -> boolRat[Lit.variable(Term.lit(reference))] += coeff
            Term.isInt(reference) -> intRat[Term.intVar(reference)] += coeff
            else -> realRat[Term.realVar(reference)] += coeff
        }
    }
    val constRat = original.constant.fraction()
    tryDirectScaledObjective(boolRat, intRat, realRat, constRat, stop)?.let { return it }
    if (stop()) return null
    return emitComponentAuxiliaryObjective(
        boolRat, intRat, realRat, constRat, allowDirectRealBounds, factors, constraintFactorCount, stop,
    )
}

private fun tryDirectScaledObjective(
    boolRat: List<BigFraction>,
    intRat: List<BigFraction>,
    realRat: List<BigFraction>,
    constRat: BigFraction,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    val maxScale = bigIntOf(MAX_DIRECT_OBJECTIVE_SCALE)
    var multiplier = BIG_ONE
    fun absorbDen(value: BigFraction) {
        if (!value.isZero && multiplier <= maxScale) multiplier = multiplier.lcm(value.den)
    }
    for (value in boolRat) {
        if (stop.stoppedAfter()) return null
        absorbDen(value)
    }
    for (value in intRat) {
        if (stop.stoppedAfter()) return null
        absorbDen(value)
    }
    absorbDen(constRat)
    for (value in realRat) {
        if (stop.stoppedAfter()) return null
        if (!value.isZero && !value.projectsExactlyToDouble()) absorbDen(value)
    }
    if (multiplier > maxScale) return null
    val scale = BigFraction.ofInteger(multiplier)
    val scaledDiscrete = multiplier != BIG_ONE
    fun BigFraction.toDirectLongOrNull(): Long? {
        val value = toObjectiveLongOrNull() ?: return null
        return if (scaledDiscrete && value !in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) null else value
    }
    val constLong = (constRat * scale).toDirectLongOrNull() ?: return null
    val boolWeights = LongArray(boolRat.size)
    var anyBool = false
    for (b in boolRat.indices) {
        if (stop.stoppedAfter()) return null
        if (boolRat[b].isZero) continue
        val l = (boolRat[b] * scale).toDirectLongOrNull() ?: return null
        boolWeights[b] = l
        if (l != 0L) anyBool = true
    }
    val intCoeffs = LongArray(intRat.size)
    for (i in intRat.indices) {
        if (stop.stoppedAfter()) return null
        if (intRat[i].isZero) continue
        intCoeffs[i] = (intRat[i] * scale).toDirectLongOrNull() ?: return null
    }
    val realCoeffs = DoubleArray(realRat.size)
    var anyReal = false
    for (r in realRat.indices) {
        if (stop.stoppedAfter()) return null
        if (realRat[r].isZero) continue
        val scaled = realRat[r] * scale
        val d = scaled.toDouble()
        if (!d.isFinite() || BigFraction.ofDouble(d) != scaled) return null
        realCoeffs[r] = d
        if (d != 0.0) anyReal = true
    }
    val spec = LinearObjectiveSpec(
        boolWeights = if (anyBool) boolWeights else emptyLongArray(),
        intCoefficients = intCoeffs,
        constant = constLong,
        realCoefficients = if (anyReal) realCoeffs else emptyDoubleArray(),
    )
    return LoweredLinearObjective(spec, scale, realRat.size)
}

// Keep independent constraint blocks decoupled without emitting one auxiliary column/row per variable:
// direct terms stay on `LinearObjectiveSpec` at scale 1, and unrepresentable terms sharing a constraint
// component share a single power-of-two scaled auxiliary real column and defining equality row.
private fun emitComponentAuxiliaryObjective(
    boolRat: List<BigFraction>,
    intRat: List<BigFraction>,
    realRat: List<BigFraction>,
    constRat: BigFraction,
    allowDirectRealBounds: Boolean,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    var nextReals = realRat.size
    val boolWeights = LongArray(boolRat.size)
    var anyBool = false
    val intCoeffs = LongArray(intRat.size)
    val realCoeffs = ArrayList<Double>(realRat.size)
    repeat(realRat.size) { realCoeffs.add(0.0) }
    val auxRefs = IntArrayList()
    val auxCoeffs = ArrayList<BigFraction>()
    for (b in boolRat.indices) {
        if (stop.stoppedAfter()) return null
        val c = boolRat[b]
        if (c.isZero) continue
        val l = c.toObjectiveLongOrNull()
        if (l != null) {
            boolWeights[b] = l
            anyBool = true
        } else {
            auxRefs.add(Term.ofLit(Lit.make(b, true)))
            auxCoeffs.add(c)
        }
    }
    for (i in intRat.indices) {
        if (stop.stoppedAfter()) return null
        val c = intRat[i]
        if (c.isZero) continue
        val l = c.toObjectiveLongOrNull()
        if (l != null) {
            intCoeffs[i] = l
        } else {
            auxRefs.add(Term.ofIntVar(i))
            auxCoeffs.add(c)
        }
    }
    for (r in realRat.indices) {
        if (stop.stoppedAfter()) return null
        val c = realRat[r]
        if (c.isZero) continue
        if (c.projectsExactlyToDouble()) {
            realCoeffs[r] = c.toDouble()
        } else {
            auxRefs.add(Term.ofRealVar(r))
            auxCoeffs.add(c)
        }
    }
    if (auxRefs.size > 0) {
        nextReals = emitGroupedAuxiliaryTerms(
            auxRefs, auxCoeffs, nextReals, realCoeffs, factors, constraintFactorCount,
            boolRat.size, intRat.size, realRat.size, stop,
        ) ?: return null
    }
    var fixedAuxIndex = -1
    var fixedAuxValue = 0.0
    val constLong = constRat.toObjectiveLongOrNull()
    val constant = if (constLong != null) {
        constLong
    } else {
        val aux = nextReals++
        realCoeffs.add(1.0)
        if (allowDirectRealBounds && constRat.projectsExactlyToDouble()) {
            fixedAuxIndex = aux
            fixedAuxValue = constRat.toDouble()
        } else {
            factors += Linear.exact(
                intArrayOf(Term.ofRealVar(aux)),
                listOf(BigFraction.ONE),
                LinearOp.EQ,
                constRat,
            )
        }
        0L
    }
    val finalReals = DoubleArray(realCoeffs.size) { realCoeffs[it] }
    val spec = LinearObjectiveSpec(
        boolWeights = if (anyBool) boolWeights else emptyLongArray(),
        intCoefficients = intCoeffs,
        constant = constant,
        realCoefficients = if (finalReals.any { it != 0.0 }) finalReals else emptyDoubleArray(),
    )
    return LoweredLinearObjective(spec, BigFraction.ONE, nextReals, fixedAuxIndex, fixedAuxValue)
}

private fun emitGroupedAuxiliaryTerms(
    auxRefs: IntArrayList,
    auxCoeffs: List<BigFraction>,
    initialReals: Int,
    realCoeffs: MutableList<Double>,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    booleans: Int,
    integers: Int,
    reals: Int,
    stop: ExecutionControl,
): Int? {
    var nextReals = initialReals
    if (auxRefs.size == 1) {
        val aux = nextReals++
        realCoeffs.add(emitAuxObjectiveRow(aux, auxRefs, auxCoeffs, factors))
        return nextReals
    }
    val components = FactorComponents(constraintFactorCount, booleans, integers, reals)
    for (index in 0 until constraintFactorCount) {
        if (stop.stoppedAfter()) return null
        components.link(factors[index], index)
    }
    val grouped = LinkedHashMap<Int, Pair<IntArrayList, ArrayList<BigFraction>>>()
    for (idx in 0 until auxRefs.size) {
        if (stop.stoppedAfter()) return null
        val ref = auxRefs[idx]
        val reader = components.readerOf(ref)
        val bucket = grouped.getOrPut(if (reader >= 0) reader else -(idx + 1)) { IntArrayList() to ArrayList() }
        bucket.first.add(ref)
        bucket.second.add(auxCoeffs[idx])
    }
    for ((bucketRefs, bucketCoeffs) in grouped.values) {
        if (stop.stoppedAfter()) return null
        val aux = nextReals++
        realCoeffs.add(emitAuxObjectiveRow(aux, bucketRefs, bucketCoeffs, factors))
    }
    return nextReals
}

// Power-of-two scaling (`2^k >= max |c_i|`) keeps the defining row normalized by `2^k * denom` so `aux`
// enters the LP with exact coefficient `-1.0` and every binary64 `c_i` projects without rounding error.
private fun emitAuxObjectiveRow(
    aux: Int,
    refs: IntArrayList,
    coeffs: List<BigFraction>,
    factors: MutableList<Factor>,
): Double {
    var maxMag = 0.0
    var allFinite = true
    for (c in coeffs) {
        val mag = abs(c.toDouble())
        if (!mag.isFinite()) {
            allFinite = false
            break
        }
        if (mag > maxMag) maxMag = mag
    }
    val exp = if (allFinite && maxMag > 1.0) ceilBinaryLog(maxMag).coerceAtMost(AUX_OBJECTIVE_MAX_SCALE_EXP) else 0
    val auxScale = if (exp == 0) BigFraction.ONE else BigFraction.ofInteger(BIG_ONE shl exp)
    val auxCost = if (exp == 0) 1.0 else powerOfTwo(exp)
    val rowRefs = IntArray(refs.size + 1) { if (it < refs.size) refs[it] else Term.ofRealVar(aux) }
    val rowCoeffs = ArrayList<BigFraction>(coeffs.size + 1).apply {
        addAll(coeffs)
        add(auxScale.negated())
    }
    factors += Linear.exact(rowRefs, rowCoeffs, LinearOp.EQ, BigFraction.ZERO)
    return auxCost
}

private fun ceilBinaryLog(magnitude: Double): Int {
    val bits = magnitude.toRawBits()
    val exp = ((bits ushr SIGNIFICAND_BITS).toInt() and 0x7ff) - EXPONENT_BIAS
    return if ((bits and SIGNIFICAND_MASK) != 0L) exp + 1 else exp
}

private fun BigFraction.toObjectiveLongOrNull(): Long? {
    val value = toLongExactOrNull() ?: return null
    return value.takeIf { it != Long.MIN_VALUE }
}
