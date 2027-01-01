package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RealTerms
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.digitCodes
import com.eignex.klause.ir.intDigitCodes
import com.eignex.klause.ir.linear.LinearRowSet
import com.eignex.klause.ir.linear.isRange
import com.eignex.klause.ir.linear.singleBound
import com.eignex.klause.ir.linear.singleRelation
import com.eignex.klause.ir.linear.singleStrict
import com.eignex.klause.ir.structural.KeySink
import com.eignex.klause.ir.structural.coalesceMappedLongPairs
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.plus

// Emits structural key words for unified Linear. Preserves fast zero-allocation hashing for plain Int64 rows.
internal fun emitLinearKey(
    sink: KeySink,
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    reification: Linear.Reification,
    activatorLit: Int,
    mapping: VarRemap? = null,
) {
    sink.enum(reification)
    if (reification != Linear.Reification.NONE) sink.boolLit(activatorLit)
    when (storage) {
        is LinearStorage.Int64 -> {
            sink.int(0)
            emitBoundsKey(sink, storage, storage.accepted, { sink.long(it) }, { sink.long(it) })
            if (boolLits.isEmpty() && realVars.isEmpty()) {
                sink.pairsByVarKeyCoalescing(vars) { storage.coefficients.at(it) }
            } else {
                emitMultiNamespaceLongTerms(sink, boolLits, vars, realVars, storage.coefficients, mapping)
            }
        }

        is LinearStorage.Wide -> {
            sink.int(1)
            emitBoundsKey(
                sink, storage, storage.accepted,
                emitSingle = { sink.constLongs(storage.primaryConstants.keyDigits[0]) },
                emitEnd = { sink.constInts(intDigitCodes(it)) },
            )
            emitMultiNamespaceWideTerms(sink, boolLits, vars, realVars, storage, mapping)
        }

        is LinearStorage.Float64 -> {
            sink.int(2)
            emitBoundsKey(
                sink, storage, storage.accepted,
                emitSingle = { sink.long(normalizeZeroDouble(it).toRawBits()) },
                emitEnd = { sink.long(normalizeZeroDouble(it).toRawBits()) },
            )
            val (boolCoeffs, intCoeffs) = splitRealConsts(storage.discreteCoefficients, boolLits.size)
            RealTerms(boolLits, boolCoeffs).emitKey(sink)
            RealTerms(vars, intCoeffs).emitKey(sink)
            RealTerms(realVars, storage.realCoefficients).emitKey(sink)
        }
    }
}

// [emitSingle] writes the bound of a single comparison and [emitEnd] each end of an interval. A binary64 row states no
// source divisors.
private inline fun <T : Any> emitBoundsKey(
    sink: KeySink,
    storage: LinearStorage,
    accepted: LinearRowSet<T>,
    emitSingle: (T) -> Unit,
    emitEnd: (T) -> Unit,
) {
    if (!storage.isRange && !storage.hasDistinctDivisors) {
        sink.int(0)
        sink.enum(accepted.singleRelation)
        sink.bool(accepted.singleStrict)
        emitSingle(accepted.singleBound)
        return
    }
    sink.int(1)
    val interval = accepted as LinearRowSet.Interval<T>
    sink.bool(interval.lower != null)
    interval.lower?.let { emitEnd(it) }
    sink.bool(interval.lowerStrict)
    sink.bool(interval.upper != null)
    interval.upper?.let { emitEnd(it) }
    sink.bool(interval.upperStrict)
    if (storage is LinearStorage.Float64) return
    sink.constInts(intDigitCodes(storage.lowerDivisor))
    sink.constInts(intDigitCodes(storage.upperDivisor))
}

private fun emitMultiNamespaceLongTerms(
    sink: KeySink,
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    coefficients: LongConstList,
    mapping: VarRemap?,
) {
    val intBase = boolLits.size
    val realBase = intBase + vars.size
    if (mapping == null) {
        sink.columnPairs(boolLits, { sink.boolLit(it) }) { sink.long(coefficients.at(it)) }
        sink.pairsByVarKeyCoalescing(vars) { coefficients.at(intBase + it) }
        sink.columnPairs(realVars, { sink.realVar(it) }) { sink.long(coefficients.at(realBase + it)) }
        return
    }
    val mappedBools = coalesceMappedLongPairs(boolLits, mapping::lit) { coefficients.at(it) }
    val mappedReals = coalesceMappedLongPairs(realVars, mapping::real) { coefficients.at(realBase + it) }
    if (mappedBools.count == 0 && mappedReals.count == 0) {
        sink.pairsByVarKeyCoalescing(vars) { coefficients.at(intBase + it) }
        return
    }
    mappedBools.emitTo(sink)
    sink.pairsByVarKeyCoalescing(vars) { coefficients.at(intBase + it) }
    mappedReals.emitTo(sink)
}

private fun emitMultiNamespaceWideTerms(
    sink: KeySink,
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage.Wide,
    mapping: VarRemap?,
) {
    val digits = storage.primaryConstants.keyDigits
    val intBase = boolLits.size
    val realBase = intBase + vars.size
    if (mapping == null) {
        sink.columnPairs(boolLits, { sink.boolLit(it) }) { sink.constLongs(digits[it + 1]) }
        sink.columnPairs(vars, { sink.intVar(it) }) { sink.constLongs(digits[intBase + it + 1]) }
        sink.columnPairs(realVars, { sink.realVar(it) }) { sink.constLongs(digits[realBase + it + 1]) }
    } else {
        emitMappedWidePairs(sink, boolLits, mapping::lit, digits, 0) { storage.exactCoeff(it) }
        emitMappedWidePairs(sink, vars, mapping::int, digits, intBase) { storage.exactCoeff(intBase + it) }
        emitMappedWidePairs(sink, realVars, mapping::real, digits, realBase) { storage.exactCoeff(realBase + it) }
    }
}

private inline fun KeySink.columnPairs(columns: IntArray, emitColumn: (Int) -> Unit, emitWeight: (Int) -> Unit) {
    int(columns.size)
    for (i in columns.indices) {
        emitColumn(columns[i])
        emitWeight(i)
    }
}

private fun emitMappedWidePairs(
    sink: KeySink,
    vars: IntArray,
    mapVar: (Int) -> Int,
    digits: Array<LongArray>,
    baseOffset: Int,
    coeffOf: (Int) -> BigInt,
) {
    val n = vars.size
    val packed = LongArray(n) { (mapVar(vars[it]).toLong() shl Int.SIZE_BITS) or (it.toLong() and 0xFFFF_FFFFL) }
    packed.sort()
    val keptImg = IntArray(n)
    val keptDigits = arrayOfNulls<LongArray>(n)
    var distinct = 0
    var i = 0
    while (i < n) {
        val img = (packed[i] shr Int.SIZE_BITS).toInt()
        var j = i + 1
        while (j < n && (packed[j] shr Int.SIZE_BITS).toInt() == img) j++
        val first = (packed[i] and 0xFFFF_FFFFL).toInt()
        if (j == i + 1) {
            keptImg[distinct] = img
            keptDigits[distinct++] = digits[baseOffset + first + 1]
        } else {
            var sum = coeffOf(first)
            for (k in i + 1 until j) sum += coeffOf((packed[k] and 0xFFFF_FFFFL).toInt())
            if (sum != BIG_ZERO) {
                keptImg[distinct] = img
                keptDigits[distinct++] = digitCodes(sum)
            }
        }
        i = j
    }
    sink.int(distinct)
    for (k in 0 until distinct) {
        sink.int(keptImg[k])
        sink.constLongs(checkNotNull(keptDigits[k]))
    }
}
