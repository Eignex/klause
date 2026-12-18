package com.eignex.klause.presolve

import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Outcome of folding a 0- or 1-variable unconditional MatrixRow into column bounds.
internal sealed interface RowFoldResult {
    class Tombstone(
        val changedBool: Int = -1,
        val changedInt: Int = -1,
        val changedReal: Int = -1,
    ) : RowFoldResult

    class Retain(
        val row: MatrixRow,
        val changedBool: Int = -1,
        val changedInt: Int = -1,
        val changedReal: Int = -1,
    ) : RowFoldResult
}

// Canonical linear relation over sorted tagged Term references: Boolean literals canonicalized
// to positive polarity, followed by integer columns, followed by real columns. Duplicate terms
// are coalesced and zero coefficients are dropped.
internal sealed class MatrixRow(
    val refs: IntArray,
    val lowerStrict: Boolean,
    val upperStrict: Boolean,
    val excluded: Boolean,
    val activator: Int,
) {
    val size: Int get() = refs.size

    val boolCount: Int
    val intCount: Int
    val realCount: Int

    init {
        var b = 0
        var i = 0
        var r = 0
        for (ref in refs) {
            when {
                Term.isBool(ref) -> b++
                Term.isInt(ref) -> i++
                else -> r++
            }
        }
        boolCount = b
        intCount = i
        realCount = r
    }

    val isUnconditional: Boolean get() = activator == LinearRow.ALWAYS
    val hasBools: Boolean get() = boolCount > 0
    val hasInts: Boolean get() = intCount > 0
    val hasReals: Boolean get() = realCount > 0
    val isBoolOnly: Boolean get() = boolCount == size
    val isIntOnly: Boolean get() = intCount == size
    val isRealOnly: Boolean get() = realCount == size

    open val lowerDivisor: BigInt get() = BIG_ONE
    open val upperDivisor: BigInt get() = BIG_ONE

    fun ref(k: Int): Int = refs[k]

    fun indexOfRef(canonicalRef: Int): Int {
        val targetKey = canonicalOrderKey(canonicalRef)
        var lo = 0
        var hi = refs.size - 1
        while (lo <= hi) {
            val mid = (lo + hi) ushr 1
            val key = canonicalOrderKey(refs[mid])
            when {
                key < targetKey -> lo = mid + 1
                key > targetKey -> hi = mid - 1
                else -> return mid
            }
        }
        return -1
    }

    fun containsBoolTerm(v: Int): Boolean = indexOfRef(Term.ofLit(Lit.make(v, true))) >= 0

    fun containsBool(v: Int): Boolean = activator == v || containsBoolTerm(v)

    fun containsInt(v: Int): Boolean = indexOfRef(Term.ofIntVar(v)) >= 0

    fun containsReal(r: Int): Boolean = indexOfRef(Term.ofRealVar(r)) >= 0

    // Remaps Boolean term variables and activator according to boolMap, coalescing colliding terms.
    fun remapBools(boolMap: IntArray): MatrixRow {
        val nextAct = if (activator == LinearRow.ALWAYS) LinearRow.ALWAYS else boolMap[activator]
        var changed = nextAct != activator
        if (!changed && hasBools) {
            for (k in refs.indices) {
                val r = refs[k]
                if (Term.isBool(r)) {
                    val v = Lit.variable(Term.lit(r))
                    if (boolMap[v] != v) {
                        changed = true
                        break
                    }
                }
            }
        }
        if (!changed) return this
        val mappedRefs = IntArray(refs.size) { k ->
            val r = refs[k]
            if (Term.isBool(r)) {
                val lit = Term.lit(r)
                Term.ofLit(Lit.make(boolMap[Lit.variable(lit)], Lit.isPositive(lit)))
            } else {
                r
            }
        }
        return when (this) {
            is LongRow -> ofLong(
                refs = mappedRefs,
                coeffs = coeffs,
                hasLower = hasLower,
                lower = lower,
                hasUpper = hasUpper,
                upper = upper,
                lowerStrict = lowerStrict,
                upperStrict = upperStrict,
                excluded = excluded,
                activator = nextAct,
                lowerDivisor = lowerDivisor,
                upperDivisor = upperDivisor,
            )
            is WideRow -> ofWide(
                refs = mappedRefs,
                coeffs = coeffs,
                lower = lower,
                upper = upper,
                lowerStrict = lowerStrict,
                upperStrict = upperStrict,
                excluded = excluded,
                activator = nextAct,
                lowerDivisor = lowerDivisor,
                upperDivisor = upperDivisor,
            )
            is DoubleRow -> ofDouble(
                refs = mappedRefs,
                coeffs = coeffs,
                lower = lower,
                upper = upper,
                lowerStrict = lowerStrict,
                upperStrict = upperStrict,
                excluded = excluded,
                activator = nextAct,
            )
        }
    }

    // Compact 64-bit integral storage (fast path, zero BigInt allocations on common rows).
    class LongRow internal constructor(
        refs: IntArray,
        val coeffs: LongArray,
        val hasLower: Boolean,
        val lower: Long,
        val hasUpper: Boolean,
        val upper: Long,
        lowerStrict: Boolean,
        upperStrict: Boolean,
        excluded: Boolean,
        activator: Int,
        override val lowerDivisor: BigInt = BIG_ONE,
        override val upperDivisor: BigInt = BIG_ONE,
    ) : MatrixRow(refs, lowerStrict, upperStrict, excluded, activator) {
        fun coeff(k: Int): Long = coeffs[k]

        fun toWide(): WideRow = WideRow(
            refs = refs,
            coeffs = Array(coeffs.size) { bigIntOf(coeffs[it]) },
            lower = if (hasLower || excluded) bigIntOf(lower) else null,
            upper = if (hasUpper) bigIntOf(upper) else null,
            lowerStrict = lowerStrict,
            upperStrict = upperStrict,
            excluded = excluded,
            activator = activator,
            lowerDivisor = lowerDivisor,
            upperDivisor = upperDivisor,
        )
    }

    // Arbitrary-width integral storage, preserving optional denominator-cleared side divisors.
    class WideRow internal constructor(
        refs: IntArray,
        val coeffs: Array<BigInt>,
        val lower: BigInt?,
        val upper: BigInt?,
        lowerStrict: Boolean,
        upperStrict: Boolean,
        excluded: Boolean,
        activator: Int,
        override val lowerDivisor: BigInt = BIG_ONE,
        override val upperDivisor: BigInt = BIG_ONE,
    ) : MatrixRow(refs, lowerStrict, upperStrict, excluded, activator) {
        val hasLower: Boolean get() = !excluded && lower != null
        val hasUpper: Boolean get() = !excluded && upper != null

        fun coeff(k: Int): BigInt = coeffs[k]
    }

    // Floating binary64 storage for RealConstants and RealLinearInterval rows.
    class DoubleRow internal constructor(
        refs: IntArray,
        val coeffs: DoubleArray,
        val lower: Double,
        val upper: Double,
        lowerStrict: Boolean,
        upperStrict: Boolean,
        excluded: Boolean,
        activator: Int,
    ) : MatrixRow(refs, lowerStrict, upperStrict, excluded, activator) {
        val hasLower: Boolean get() = !excluded && lower.isFinite()
        val hasUpper: Boolean get() = !excluded && upper.isFinite()

        fun coeff(k: Int): Double = coeffs[k]
    }

    // Substitutes pinned activator and fixed columns; returns this when unchanged.
    fun substituteFixed(columns: MatrixColumns): MatrixRow {
        var nextActivator = activator
        var complemented = false
        if (nextActivator != LinearRow.ALWAYS) {
            val actVal = columns.boolValueOrNull(nextActivator)
            if (actVal != null) {
                if (actVal) {
                    nextActivator = LinearRow.ALWAYS
                } else if (canComplementSingleRelation()) {
                    nextActivator = LinearRow.ALWAYS
                    complemented = true
                }
            }
        }
        val base = if (complemented) complementRow(this) else this
        var anyFixed = nextActivator != activator
        if (!anyFixed) {
            for (k in 0 until base.size) {
                if (isTermSubstitutable(base, k, columns)) {
                    anyFixed = true
                    break
                }
            }
        }
        if (!anyFixed) return this
        return when (base) {
            is LongRow -> substituteLongRow(base, nextActivator, columns)
            is WideRow -> substituteWideRow(base, nextActivator, columns)
            is DoubleRow -> substituteDoubleRow(base, nextActivator, columns)
        }
    }

    private fun canComplementSingleRelation(): Boolean = when (this) {
        is LongRow -> excluded || !hasLower || !hasUpper || lower == upper
        is WideRow -> excluded || lower == null || upper == null || lower == upper
        is DoubleRow -> excluded || !lower.isFinite() || !upper.isFinite() ||
            (lower == upper && !lowerStrict && !upperStrict)
    }

    // Folds a 0-variable row (unconditional or reified) or a 1-variable unconditional row into column bounds.
    fun foldUnconditional(columns: MatrixColumns, journal: MatrixUndoJournal? = null): RowFoldResult {
        if (size == 0) {
            return if (activator == LinearRow.ALWAYS) {
                foldZeroVar(this, columns, journal)
            } else {
                foldZeroVarActivated(this, activator, columns, journal)
            }
        }
        if (activator != LinearRow.ALWAYS || size > 1) return RowFoldResult.Retain(this)
        val ref = refs[0]
        return when {
            Term.isBool(ref) -> foldSingleBool(this, Lit.variable(Term.lit(ref)), columns, journal)
            Term.isInt(ref) -> foldSingleInt(this, Term.intVar(ref), columns, journal)
            else -> foldSingleReal(this, Term.realVar(ref), columns, journal)
        }
    }

    companion object {
        fun canonicalRef(ref: Int): Int =
            if (Term.isBool(ref)) Term.ofLit(Lit.make(Lit.variable(Term.lit(ref)), true)) else ref

        internal fun canonicalOrderKey(ref: Int): Long = when {
            Term.isBool(ref) -> Lit.variable(Term.lit(ref)).toLong()
            Term.isInt(ref) -> (1L shl 32) or Term.intVar(ref).toLong()
            else -> (2L shl 32) or Term.realVar(ref).toLong()
        }

        private fun orderRankInt(ref: Int): Int = when {
            Term.isBool(ref) -> Lit.variable(Term.lit(ref))
            Term.isInt(ref) -> (1 shl 29) or Term.intVar(ref)
            else -> (2 shl 29) or Term.realVar(ref)
        }

        fun ofLong(
            refs: IntArray,
            coeffs: LongArray,
            hasLower: Boolean,
            lower: Long,
            hasUpper: Boolean,
            upper: Long,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            excluded: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
            lowerDivisor: BigInt = BIG_ONE,
            upperDivisor: BigInt = BIG_ONE,
        ): MatrixRow {
            require(refs.size == coeffs.size) { "row refs and coeffs size mismatch" }
            val n = refs.size
            var shift = 0L
            var overflow = false
            val rawCanonical = IntArray(n)
            val rawCoeffs = LongArray(n)
            for (k in 0 until n) {
                val r = refs[k]
                val c = coeffs[k]
                if (Term.isBool(r) && !Lit.isPositive(Term.lit(r))) {
                    rawCanonical[k] = Term.ofLit(Lit.make(Lit.variable(Term.lit(r)), true))
                    if (c == Long.MIN_VALUE) {
                        overflow = true
                        break
                    }
                    rawCoeffs[k] = -c
                    val nextShift = addExactOrNull(shift, c)
                    if (nextShift == null) {
                        overflow = true
                        break
                    }
                    shift = nextShift
                } else {
                    rawCanonical[k] = r
                    rawCoeffs[k] = c
                }
            }
            if (overflow) {
                return ofWide(
                    refs = refs,
                    coeffs = Array(n) { bigIntOf(coeffs[it]) },
                    lower = if (hasLower || excluded) bigIntOf(lower) else null,
                    upper = if (hasUpper) bigIntOf(upper) else null,
                    lowerStrict = lowerStrict,
                    upperStrict = upperStrict,
                    excluded = excluded,
                    activator = activator,
                    lowerDivisor = lowerDivisor,
                    upperDivisor = upperDivisor,
                )
            }
            val shiftedLower = if (hasLower || excluded) {
                subExactOrNull(lower, shift) ?: return promoteLongToWide(
                    refs, coeffs, hasLower, lower, hasUpper, upper,
                    lowerStrict, upperStrict, excluded, activator, lowerDivisor, upperDivisor,
                )
            } else {
                0L
            }
            val shiftedUpper = if (hasUpper) {
                subExactOrNull(upper, shift) ?: return promoteLongToWide(
                    refs, coeffs, hasLower, lower, hasUpper, upper,
                    lowerStrict, upperStrict, excluded, activator, lowerDivisor, upperDivisor,
                )
            } else {
                0L
            }

            val order = sortedOrderOrNull(rawCanonical)
            val outRefs = IntArray(n)
            val outCoeffs = LongArray(n)
            var outSize = 0
            var hasReal = false
            var i = 0
            while (i < n) {
                val idx = order?.get(i) ?: i
                val ref = rawCanonical[idx]
                var sum = rawCoeffs[idx]
                var j = i + 1
                while (j < n) {
                    val nextIdx = order?.get(j) ?: j
                    if (rawCanonical[nextIdx] != ref) break
                    sum = addExactOrNull(sum, rawCoeffs[nextIdx]) ?: return promoteLongToWide(
                        refs, coeffs, hasLower, lower, hasUpper, upper,
                        lowerStrict, upperStrict, excluded, activator, lowerDivisor, upperDivisor,
                    )
                    j++
                }
                if (sum != 0L) {
                    outRefs[outSize] = ref
                    outCoeffs[outSize] = sum
                    outSize++
                    if (Term.isReal(ref)) hasReal = true
                }
                i = j
            }

            var finalLower = shiftedLower
            var finalUpper = shiftedUpper
            var finalLoStrict = lowerStrict
            var finalHiStrict = upperStrict
            if (!excluded && !hasReal) {
                if (hasLower && finalLoStrict) {
                    finalLower = addExactOrNull(finalLower, 1L) ?: return promoteLongToWide(
                        refs, coeffs, hasLower, lower, hasUpper, upper,
                        lowerStrict, upperStrict, excluded, activator, lowerDivisor, upperDivisor,
                    )
                    finalLoStrict = false
                }
                if (hasUpper && finalHiStrict) {
                    finalUpper = subExactOrNull(finalUpper, 1L) ?: return promoteLongToWide(
                        refs, coeffs, hasLower, lower, hasUpper, upper,
                        lowerStrict, upperStrict, excluded, activator, lowerDivisor, upperDivisor,
                    )
                    finalHiStrict = false
                }
            }

            val finalRefs = if (outSize == n) outRefs else outRefs.copyOf(outSize)
            val finalCoeffs = if (outSize == n) outCoeffs else outCoeffs.copyOf(outSize)
            return LongRow(
                refs = finalRefs,
                coeffs = finalCoeffs,
                hasLower = if (excluded) false else hasLower,
                lower = finalLower,
                hasUpper = if (excluded) false else hasUpper,
                upper = finalUpper,
                lowerStrict = finalLoStrict,
                upperStrict = finalHiStrict,
                excluded = excluded,
                activator = activator,
                lowerDivisor = lowerDivisor,
                upperDivisor = upperDivisor,
            )
        }

        private fun promoteLongToWide(
            refs: IntArray,
            coeffs: LongArray,
            hasLower: Boolean,
            lower: Long,
            hasUpper: Boolean,
            upper: Long,
            lowerStrict: Boolean,
            upperStrict: Boolean,
            excluded: Boolean,
            activator: Int,
            lowerDivisor: BigInt,
            upperDivisor: BigInt,
        ): MatrixRow = ofWide(
            refs = refs,
            coeffs = Array(coeffs.size) { bigIntOf(coeffs[it]) },
            lower = if (hasLower || excluded) bigIntOf(lower) else null,
            upper = if (hasUpper) bigIntOf(upper) else null,
            lowerStrict = lowerStrict,
            upperStrict = upperStrict,
            excluded = excluded,
            activator = activator,
            lowerDivisor = lowerDivisor,
            upperDivisor = upperDivisor,
        )

        fun ofWide(
            refs: IntArray,
            coeffs: Array<BigInt>,
            lower: BigInt?,
            upper: BigInt?,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            excluded: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
            lowerDivisor: BigInt = BIG_ONE,
            upperDivisor: BigInt = BIG_ONE,
        ): MatrixRow {
            require(refs.size == coeffs.size) { "row refs and coeffs size mismatch" }
            val n = refs.size
            var shift = BIG_ZERO
            val rawCanonical = IntArray(n)
            val rawCoeffs = Array(n) { BIG_ZERO }
            for (k in 0 until n) {
                val r = refs[k]
                val c = coeffs[k]
                if (Term.isBool(r) && !Lit.isPositive(Term.lit(r))) {
                    rawCanonical[k] = Term.ofLit(Lit.make(Lit.variable(Term.lit(r)), true))
                    rawCoeffs[k] = -c
                    shift += c
                } else {
                    rawCanonical[k] = r
                    rawCoeffs[k] = c
                }
            }
            val order = sortedOrderOrNull(rawCanonical)
            val outRefs = IntArray(n)
            val outCoeffs = ArrayList<BigInt>(n)
            var hasReal = false
            var i = 0
            while (i < n) {
                val idx = order?.get(i) ?: i
                val ref = rawCanonical[idx]
                var sum = rawCoeffs[idx]
                var j = i + 1
                while (j < n) {
                    val nextIdx = order?.get(j) ?: j
                    if (rawCanonical[nextIdx] != ref) break
                    sum += rawCoeffs[nextIdx]
                    j++
                }
                if (!sum.isZero()) {
                    outRefs[outCoeffs.size] = ref
                    outCoeffs.add(sum)
                    if (Term.isReal(ref)) hasReal = true
                }
                i = j
            }
            var finalLower = lower?.let { it - shift }
            var finalUpper = if (excluded) null else upper?.let { it - shift }
            var finalLoStrict = lowerStrict
            var finalHiStrict = upperStrict
            if (!excluded && !hasReal) {
                if (finalLower != null && finalLoStrict) {
                    finalLower += BIG_ONE
                    finalLoStrict = false
                }
                if (finalUpper != null && finalHiStrict) {
                    finalUpper -= BIG_ONE
                    finalHiStrict = false
                }
            }
            val finalRefs = if (outCoeffs.size == n) outRefs else outRefs.copyOf(outCoeffs.size)
            val fitsAllLong = (finalLower == null || finalLower.fitsLong()) &&
                (finalUpper == null || finalUpper.fitsLong()) &&
                outCoeffs.all { it.fitsLong() }
            if (fitsAllLong) {
                return LongRow(
                    refs = finalRefs,
                    coeffs = LongArray(outCoeffs.size) { outCoeffs[it].toLongExact() },
                    hasLower = !excluded && finalLower != null,
                    lower = finalLower?.toLongExact() ?: 0L,
                    hasUpper = !excluded && finalUpper != null,
                    upper = finalUpper?.toLongExact() ?: 0L,
                    lowerStrict = finalLoStrict,
                    upperStrict = finalHiStrict,
                    excluded = excluded,
                    activator = activator,
                    lowerDivisor = lowerDivisor,
                    upperDivisor = upperDivisor,
                )
            }
            return WideRow(
                refs = finalRefs,
                coeffs = outCoeffs.toTypedArray(),
                lower = finalLower,
                upper = finalUpper,
                lowerStrict = finalLoStrict,
                upperStrict = finalHiStrict,
                excluded = excluded,
                activator = activator,
                lowerDivisor = lowerDivisor,
                upperDivisor = upperDivisor,
            )
        }

        fun ofDouble(
            refs: IntArray,
            coeffs: DoubleArray,
            lower: Double,
            upper: Double,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            excluded: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): DoubleRow {
            require(refs.size == coeffs.size) { "row refs and coeffs size mismatch" }
            val n = refs.size
            var shift = 0.0
            val rawCanonical = IntArray(n)
            val rawCoeffs = DoubleArray(n)
            for (k in 0 until n) {
                val r = refs[k]
                val c = coeffs[k]
                if (Term.isBool(r) && !Lit.isPositive(Term.lit(r))) {
                    rawCanonical[k] = Term.ofLit(Lit.make(Lit.variable(Term.lit(r)), true))
                    rawCoeffs[k] = MatrixColumns.normalizeZero(-c)
                    shift += c
                } else {
                    rawCanonical[k] = r
                    rawCoeffs[k] = MatrixColumns.normalizeZero(c)
                }
            }
            val order = sortedOrderOrNull(rawCanonical)
            val outRefs = IntArray(n)
            val outCoeffs = DoubleArray(n)
            var outSize = 0
            var i = 0
            while (i < n) {
                val idx = order?.get(i) ?: i
                val ref = rawCanonical[idx]
                var sum = rawCoeffs[idx]
                var j = i + 1
                while (j < n) {
                    val nextIdx = order?.get(j) ?: j
                    if (rawCanonical[nextIdx] != ref) break
                    sum += rawCoeffs[nextIdx]
                    j++
                }
                if (sum != 0.0) {
                    outRefs[outSize] = ref
                    outCoeffs[outSize] = MatrixColumns.normalizeZero(sum)
                    outSize++
                }
                i = j
            }
            val finalLower = if (excluded || lower.isFinite()) {
                MatrixColumns.normalizeZero(lower - shift)
            } else {
                Double.NEGATIVE_INFINITY
            }
            val finalUpper = if (!excluded && upper.isFinite()) {
                MatrixColumns.normalizeZero(upper - shift)
            } else {
                Double.POSITIVE_INFINITY
            }
            return DoubleRow(
                refs = if (outSize == n) outRefs else outRefs.copyOf(outSize),
                coeffs = if (outSize == n) outCoeffs else outCoeffs.copyOf(outSize),
                lower = finalLower,
                upper = finalUpper,
                lowerStrict = if (excluded) false else lowerStrict,
                upperStrict = if (excluded) false else upperStrict,
                excluded = excluded,
                activator = activator,
            )
        }

        private fun sortedOrderOrNull(refs: IntArray): IntArray? {
            var sorted = true
            for (k in 1 until refs.size) {
                if (canonicalOrderKey(refs[k - 1]) > canonicalOrderKey(refs[k])) {
                    sorted = false
                    break
                }
            }
            return if (sorted) null else argsortByIntKey(refs.size) { orderRankInt(refs[it]) }
        }
    }
}

private const val DEKKER_SPLIT = 134217729.0 // 2^27 + 1
private const val SAFE_INT_DOUBLE_LIMIT = 4.5e15 // Well within 2^53 where binary64 resolves every integer exactly.

private fun isPowerOfTwo(value: Double): Boolean =
    value.isFinite() && value != 0.0 && (value.toRawBits() and 0x000F_FFFF_FFFF_FFFFL) == 0L

// Pure binary64 exactness check for q = b / a without touching exact rational arithmetic.
private fun isExactDoubleDivision(b: Double, a: Double, q: Double): Boolean {
    if (b == 0.0) return q == 0.0
    if (!q.isFinite() || !a.isFinite() || !b.isFinite()) return false
    if (isPowerOfTwo(a)) return q * a == b
    val absQ = abs(q)
    val absA = abs(a)
    if (absQ < 1e-140 || absQ > 1e140 || absA < 1e-140 || absA > 1e140) return false
    val p = q * a
    if (p != b) return false
    val cq = DEKKER_SPLIT * q
    val qHi = cq - (cq - q)
    val qLo = q - qHi
    val ca = DEKKER_SPLIT * a
    val aHi = ca - (ca - a)
    val aLo = a - aHi
    val err = ((qHi * aHi - p) + qHi * aLo + qLo * aHi) + qLo * aLo
    return err == 0.0
}

private fun exactBinary64Quotient(num: BigInt, den: BigInt): Double? {
    if (num.isZero()) return 0.0
    val frac = BigFraction.of(num, den)
    val d = frac.toDouble()
    if (!d.isFinite()) return null
    val roundTrip = BigFraction.ofDouble(d) ?: return null
    return if (roundTrip == frac) MatrixColumns.normalizeZero(d) else null
}

private fun exactBinary64Quotient(num: Double, den: Double): Double? {
    if (num == 0.0) return 0.0
    val q = num / den
    if (isExactDoubleDivision(num, den, q)) return MatrixColumns.normalizeZero(q)
    val exactNum = BigFraction.ofDouble(num) ?: return null
    val exactDen = BigFraction.ofDouble(den) ?: return null
    val frac = exactNum * exactDen.reciprocal()
    val d = frac.toDouble()
    if (!d.isFinite()) return null
    val roundTrip = BigFraction.ofDouble(d) ?: return null
    return if (roundTrip == frac) MatrixColumns.normalizeZero(d) else null
}

private fun floorDivLong(a: Long, b: Long): Long? =
    if (a == Long.MIN_VALUE && b == -1L) null else a.floorDiv(b)

private fun ceilDivLong(a: Long, b: Long): Long? {
    if (a == Long.MIN_VALUE && b == -1L) return null
    val q = a.floorDiv(b)
    return if (a % b != 0L) (if (q == Long.MAX_VALUE) null else q + 1L) else q
}

private fun complementRow(row: MatrixRow): MatrixRow = when (row) {
    is MatrixRow.LongRow -> when {
        row.excluded -> MatrixRow.ofLong(
            row.refs, row.coeffs, hasLower = true, lower = row.lower, hasUpper = true, upper = row.lower,
            activator = LinearRow.ALWAYS, lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        row.hasLower && row.hasUpper -> MatrixRow.ofLong(
            row.refs, row.coeffs, hasLower = false, lower = row.lower, hasUpper = false, upper = 0L,
            excluded = true, activator = LinearRow.ALWAYS,
            lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        row.hasUpper -> MatrixRow.ofLong(
            row.refs, row.coeffs, hasLower = true, lower = row.upper, hasUpper = false, upper = 0L,
            lowerStrict = !row.upperStrict, activator = LinearRow.ALWAYS,
            lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        else -> MatrixRow.ofLong(
            row.refs, row.coeffs, hasLower = false, lower = 0L, hasUpper = true, upper = row.lower,
            upperStrict = !row.lowerStrict, activator = LinearRow.ALWAYS,
            lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
    }

    is MatrixRow.WideRow -> when {
        row.excluded -> MatrixRow.ofWide(
            row.refs, row.coeffs, lower = row.lower, upper = row.lower,
            activator = LinearRow.ALWAYS, lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        row.hasLower && row.hasUpper -> MatrixRow.ofWide(
            row.refs, row.coeffs, lower = row.lower, upper = null, excluded = true,
            activator = LinearRow.ALWAYS, lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        row.hasUpper -> MatrixRow.ofWide(
            row.refs, row.coeffs, lower = row.upper, upper = null, lowerStrict = !row.upperStrict,
            activator = LinearRow.ALWAYS, lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        else -> MatrixRow.ofWide(
            row.refs, row.coeffs, lower = null, upper = row.lower, upperStrict = !row.lowerStrict,
            activator = LinearRow.ALWAYS, lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
    }

    is MatrixRow.DoubleRow -> when {
        row.excluded -> MatrixRow.ofDouble(
            row.refs, row.coeffs, lower = row.lower, upper = row.lower, activator = LinearRow.ALWAYS,
        )
        row.hasLower && row.hasUpper -> MatrixRow.ofDouble(
            row.refs, row.coeffs, lower = row.lower, upper = Double.POSITIVE_INFINITY,
            excluded = true, activator = LinearRow.ALWAYS,
        )
        row.hasUpper -> MatrixRow.ofDouble(
            row.refs, row.coeffs, lower = row.upper, upper = Double.POSITIVE_INFINITY,
            lowerStrict = !row.upperStrict, activator = LinearRow.ALWAYS,
        )
        else -> MatrixRow.ofDouble(
            row.refs, row.coeffs, lower = Double.NEGATIVE_INFINITY, upper = row.lower,
            upperStrict = !row.lowerStrict, activator = LinearRow.ALWAYS,
        )
    }
}

private fun isTermSubstitutable(row: MatrixRow, k: Int, columns: MatrixColumns): Boolean {
    val ref = row.refs[k]
    return when {
        Term.isBool(ref) -> columns.isBoolPinned(Lit.variable(Term.lit(ref)))
        Term.isInt(ref) -> columns.isIntFixed(Term.intVar(ref))
        else -> {
            val r = Term.realVar(ref)
            if (!columns.isRealFixed(r)) return false
            val v = columns.realLower(r)
            when (row) {
                is MatrixRow.DoubleRow -> true
                is MatrixRow.LongRow, is MatrixRow.WideRow ->
                    v == floor(v) && abs(v) <= SAFE_INT_DOUBLE_LIMIT
            }
        }
    }
}

private fun substituteLongRow(
    row: MatrixRow.LongRow,
    nextActivator: Int,
    columns: MatrixColumns,
): MatrixRow {
    var shift = 0L
    val keepRefs = IntArray(row.size)
    val keepCoeffs = LongArray(row.size)
    var kept = 0
    for (k in 0 until row.size) {
        val ref = row.refs[k]
        val c = row.coeffs[k]
        val fixedVal: Long? = when {
            Term.isBool(ref) -> columns.boolValueOrNull(Lit.variable(Term.lit(ref)))?.let { if (it) 1L else 0L }
            Term.isInt(ref) -> {
                val v = Term.intVar(ref)
                if (columns.isIntFixed(v)) columns.intFixedValue(v) else null
            }
            else -> {
                val r = Term.realVar(ref)
                if (columns.isRealFixed(r)) {
                    val d = columns.realLower(r)
                    if (d == floor(d) && abs(d) <= SAFE_INT_DOUBLE_LIMIT) d.toLong() else null
                } else {
                    null
                }
            }
        }
        if (fixedVal == null) {
            keepRefs[kept] = ref
            keepCoeffs[kept] = c
            kept++
        } else if (fixedVal != 0L) {
            val prod = mulExactOrNull(c, fixedVal) ?: return substituteWideRow(row.toWide(), nextActivator, columns)
            shift = addExactOrNull(shift, prod) ?: return substituteWideRow(row.toWide(), nextActivator, columns)
        }
    }
    val nextLower = if (row.hasLower || row.excluded) {
        subExactOrNull(row.lower, shift) ?: return substituteWideRow(row.toWide(), nextActivator, columns)
    } else {
        0L
    }
    val nextUpper = if (row.hasUpper) {
        subExactOrNull(row.upper, shift) ?: return substituteWideRow(row.toWide(), nextActivator, columns)
    } else {
        0L
    }
    return MatrixRow.ofLong(
        refs = keepRefs.copyOf(kept),
        coeffs = keepCoeffs.copyOf(kept),
        hasLower = row.hasLower,
        lower = nextLower,
        hasUpper = row.hasUpper,
        upper = nextUpper,
        lowerStrict = row.lowerStrict,
        upperStrict = row.upperStrict,
        excluded = row.excluded,
        activator = nextActivator,
        lowerDivisor = row.lowerDivisor,
        upperDivisor = row.upperDivisor,
    )
}

private fun substituteWideRow(
    row: MatrixRow.WideRow,
    nextActivator: Int,
    columns: MatrixColumns,
): MatrixRow {
    var shift = BIG_ZERO
    val keepRefs = IntArray(row.size)
    val keepCoeffs = ArrayList<BigInt>(row.size)
    for (k in 0 until row.size) {
        val ref = row.refs[k]
        val c = row.coeffs[k]
        val fixedVal: BigInt? = when {
            Term.isBool(ref) -> columns.boolValueOrNull(Lit.variable(Term.lit(ref)))?.let {
                if (it) BIG_ONE else BIG_ZERO
            }
            Term.isInt(ref) -> if (columns.isIntFixed(Term.intVar(ref))) {
                bigIntOf(columns.intFixedValue(Term.intVar(ref)))
            } else {
                null
            }
            else -> {
                val r = Term.realVar(ref)
                if (columns.isRealFixed(r)) {
                    val d = columns.realLower(r)
                    if (d == floor(d) && abs(d) <= SAFE_INT_DOUBLE_LIMIT) bigIntOf(d.toLong()) else null
                } else {
                    null
                }
            }
        }
        if (fixedVal == null) {
            keepRefs[keepCoeffs.size] = ref
            keepCoeffs.add(c)
        } else if (!fixedVal.isZero()) {
            shift += c * fixedVal
        }
    }
    return MatrixRow.ofWide(
        refs = keepRefs.copyOf(keepCoeffs.size),
        coeffs = keepCoeffs.toTypedArray(),
        lower = row.lower?.let { it - shift },
        upper = row.upper?.let { it - shift },
        lowerStrict = row.lowerStrict,
        upperStrict = row.upperStrict,
        excluded = row.excluded,
        activator = nextActivator,
        lowerDivisor = row.lowerDivisor,
        upperDivisor = row.upperDivisor,
    )
}

private fun substituteDoubleRow(
    row: MatrixRow.DoubleRow,
    nextActivator: Int,
    columns: MatrixColumns,
): MatrixRow {
    var lower = row.lower
    var upper = row.upper
    val keepRefs = IntArray(row.size)
    val keepCoeffs = DoubleArray(row.size)
    var kept = 0
    for (k in 0 until row.size) {
        val ref = row.refs[k]
        val c = row.coeffs[k]
        val fixedVal: Double? = when {
            Term.isBool(ref) -> columns.boolValueOrNull(Lit.variable(Term.lit(ref)))?.let { if (it) 1.0 else 0.0 }
            Term.isInt(ref) -> if (columns.isIntFixed(Term.intVar(ref))) {
                columns.intFixedValue(Term.intVar(ref)).toDouble()
            } else {
                null
            }
            else -> {
                val r = Term.realVar(ref)
                if (columns.isRealFixed(r)) columns.realLower(r) else null
            }
        }
        if (fixedVal == null) {
            keepRefs[kept] = ref
            keepCoeffs[kept] = c
            kept++
            continue
        }
        if (fixedVal == 0.0) continue
        if (!columns.relaxesRows) {
            // In exact mode only substitute when both product and shifted bounds remain exact in binary64.
            val exactShift = exactDoubleTermShift(ref, c, columns)
            val newLo = if (row.hasLower || row.excluded) exactSubDouble(lower, exactShift) else lower
            val newHi = if (row.hasUpper) exactSubDouble(upper, exactShift) else upper
            if (exactShift == null || newLo == null || newHi == null) {
                keepRefs[kept] = ref
                keepCoeffs[kept] = c
                kept++
                continue
            }
            lower = newLo
            upper = newHi
        } else {
            val prod = c * fixedVal
            if (!prod.isFinite()) {
                keepRefs[kept] = ref
                keepCoeffs[kept] = c
                kept++
                continue
            }
            if (row.hasLower || row.excluded) lower = MatrixColumns.normalizeZero(lower - prod)
            if (row.hasUpper) upper = MatrixColumns.normalizeZero(upper - prod)
        }
    }
    return MatrixRow.ofDouble(
        refs = keepRefs.copyOf(kept),
        coeffs = keepCoeffs.copyOf(kept),
        lower = lower,
        upper = upper,
        lowerStrict = row.lowerStrict,
        upperStrict = row.upperStrict,
        excluded = row.excluded,
        activator = nextActivator,
    )
}

private fun exactDoubleTermShift(ref: Int, coeff: Double, columns: MatrixColumns): BigFraction? {
    val c = BigFraction.ofDouble(coeff) ?: return null
    val v = when {
        Term.isBool(ref) -> if (columns.boolValueOrNull(Lit.variable(Term.lit(ref))) == true) {
            BigFraction.ONE
        } else {
            BigFraction.ZERO
        }
        Term.isInt(ref) -> BigFraction.ofLong(columns.intFixedValue(Term.intVar(ref)))
        else -> BigFraction.ofDouble(columns.realLower(Term.realVar(ref))) ?: return null
    }
    return c * v
}

private fun exactSubDouble(bound: Double, shift: BigFraction?): Double? {
    if (shift == null) return null
    val b = BigFraction.ofDouble(bound) ?: return null
    val diff = b - shift
    val d = diff.toDouble()
    if (!d.isFinite()) return null
    return if (BigFraction.ofDouble(d) == diff) MatrixColumns.normalizeZero(d) else null
}

private fun foldZeroVar(
    row: MatrixRow,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val ok = satisfiesZero(row, columns)
    if (!ok) {
        journal?.recordMatrixInfeasible()
        columns.markInfeasible()
    }
    return RowFoldResult.Tombstone()
}

private fun foldZeroVarActivated(
    row: MatrixRow,
    activator: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val holdsExact = satisfiesZeroExact(row)
    if (!columns.relaxesRows) {
        val changed = columns.pinBool(activator, holdsExact, journal)
        columns.markInitialBoolPinConsumed(activator, journal)
        return RowFoldResult.Tombstone(changedBool = if (changed) activator else -1)
    }
    // Reified rows with false activator hold their exact complement; true activator holds within source slack.
    if (holdsExact) {
        val changed = columns.pinBool(activator, true, journal)
        columns.markInitialBoolPinConsumed(activator, journal)
        return RowFoldResult.Tombstone(changedBool = if (changed) activator else -1)
    }
    if (!satisfiesZero(row, columns)) {
        val changed = columns.pinBool(activator, false, journal)
        columns.markInitialBoolPinConsumed(activator, journal)
        return RowFoldResult.Tombstone(changedBool = if (changed) activator else -1)
    }
    return RowFoldResult.Retain(row)
}

private fun satisfiesZeroExact(row: MatrixRow): Boolean = when (row) {
    is MatrixRow.LongRow -> when {
        row.excluded -> row.lower != 0L
        row.hasLower && (0L < row.lower || (row.lowerStrict && row.lower == 0L)) -> false
        row.hasUpper && (0L > row.upper || (row.upperStrict && row.upper == 0L)) -> false
        else -> true
    }

    is MatrixRow.WideRow -> when {
        row.excluded -> row.lower == null || !row.lower.isZero()
        row.lower != null && (BIG_ZERO < row.lower || (row.lowerStrict && row.lower.isZero())) -> false
        row.upper != null && (BIG_ZERO > row.upper || (row.upperStrict && row.upper.isZero())) -> false
        else -> true
    }

    is MatrixRow.DoubleRow -> when {
        row.excluded -> row.lower != 0.0
        row.hasLower && (0.0 < row.lower || (row.lowerStrict && row.lower == 0.0)) -> false
        row.hasUpper && (0.0 > row.upper || (row.upperStrict && row.upper == 0.0)) -> false
        else -> true
    }
}

private fun satisfiesZero(row: MatrixRow, columns: MatrixColumns): Boolean = when (row) {
    is MatrixRow.LongRow -> satisfiesIntegral(
        value = 0L,
        hasLower = row.hasLower,
        lower = row.lower,
        hasUpper = row.hasUpper,
        upper = row.upper,
        lowerStrict = row.lowerStrict,
        upperStrict = row.upperStrict,
        excluded = row.excluded,
        lowerDivisor = row.lowerDivisor,
        upperDivisor = row.upperDivisor,
        columns = columns,
    )

    is MatrixRow.WideRow -> satisfiesWide(
        value = BIG_ZERO,
        lower = row.lower,
        upper = row.upper,
        lowerStrict = row.lowerStrict,
        upperStrict = row.upperStrict,
        excluded = row.excluded,
        lowerDivisor = row.lowerDivisor,
        upperDivisor = row.upperDivisor,
        columns = columns,
    )

    is MatrixRow.DoubleRow -> satisfiesDouble(
        value = 0.0,
        activityMag = 0.0,
        row = row,
        columns = columns,
    )
}

private fun satisfiesIntegral(
    value: Long,
    hasLower: Boolean,
    lower: Long,
    hasUpper: Boolean,
    upper: Long,
    lowerStrict: Boolean,
    upperStrict: Boolean,
    excluded: Boolean,
    lowerDivisor: BigInt,
    upperDivisor: BigInt,
    columns: MatrixColumns,
): Boolean {
    if (excluded) return value != lower
    if (!columns.relaxesRows) {
        if (hasLower && (value < lower || (lowerStrict && value == lower))) return false
        if (hasUpper && (value > upper || (upperStrict && value == upper))) return false
        return true
    }
    val vD = value.toDouble()
    if (hasLower) {
        val dL = lowerDivisor.toDouble()
        val lScaled = lower.toDouble() / dL
        val vScaled = vD / dL
        val slack = if (lowerStrict) 0.0 else columns.rowSlack(lScaled, abs(vScaled))
        if (vScaled < lScaled - slack || (lowerStrict && vScaled <= lScaled)) return false
    }
    if (hasUpper) {
        val dU = upperDivisor.toDouble()
        val uScaled = upper.toDouble() / dU
        val vScaled = vD / dU
        val slack = if (upperStrict) 0.0 else columns.rowSlack(uScaled, abs(vScaled))
        if (vScaled > uScaled + slack || (upperStrict && vScaled >= uScaled)) return false
    }
    return true
}

private fun satisfiesWide(
    value: BigInt,
    lower: BigInt?,
    upper: BigInt?,
    lowerStrict: Boolean,
    upperStrict: Boolean,
    excluded: Boolean,
    lowerDivisor: BigInt,
    upperDivisor: BigInt,
    columns: MatrixColumns,
): Boolean {
    if (excluded) return lower == null || value != lower
    if (!columns.relaxesRows) {
        if (lower != null && (value < lower || (lowerStrict && value == lower))) return false
        if (upper != null && (value > upper || (upperStrict && value == upper))) return false
        return true
    }
    val vD = value.toDouble()
    if (lower != null) {
        val dL = lowerDivisor.toDouble()
        val lScaled = lower.toDouble() / dL
        val vScaled = vD / dL
        val slack = if (lowerStrict) 0.0 else columns.rowSlack(lScaled, abs(vScaled))
        if (vScaled < lScaled - slack || (lowerStrict && vScaled <= lScaled)) return false
    }
    if (upper != null) {
        val dU = upperDivisor.toDouble()
        val uScaled = upper.toDouble() / dU
        val vScaled = vD / dU
        val slack = if (upperStrict) 0.0 else columns.rowSlack(uScaled, abs(vScaled))
        if (vScaled > uScaled + slack || (upperStrict && vScaled >= uScaled)) return false
    }
    return true
}

private fun satisfiesDouble(
    value: Double,
    activityMag: Double,
    row: MatrixRow.DoubleRow,
    columns: MatrixColumns,
): Boolean {
    if (row.excluded) return value != row.lower
    if (row.hasLower) {
        val slack = if (row.lowerStrict) 0.0 else columns.rowSlack(row.lower, activityMag)
        if (value < row.lower - slack || (row.lowerStrict && value <= row.lower)) return false
    }
    if (row.hasUpper) {
        val slack = if (row.upperStrict) 0.0 else columns.rowSlack(row.upper, activityMag)
        if (value > row.upper + slack || (row.upperStrict && value >= row.upper)) return false
    }
    return true
}

private fun foldSingleBool(
    row: MatrixRow,
    boolVar: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val holds0 = satisfiesZero(row, columns)
    val holds1 = when (row) {
        is MatrixRow.LongRow -> satisfiesIntegral(
            value = row.coeffs[0],
            hasLower = row.hasLower,
            lower = row.lower,
            hasUpper = row.hasUpper,
            upper = row.upper,
            lowerStrict = row.lowerStrict,
            upperStrict = row.upperStrict,
            excluded = row.excluded,
            lowerDivisor = row.lowerDivisor,
            upperDivisor = row.upperDivisor,
            columns = columns,
        )
        is MatrixRow.WideRow -> satisfiesWide(
            value = row.coeffs[0],
            lower = row.lower,
            upper = row.upper,
            lowerStrict = row.lowerStrict,
            upperStrict = row.upperStrict,
            excluded = row.excluded,
            lowerDivisor = row.lowerDivisor,
            upperDivisor = row.upperDivisor,
            columns = columns,
        )
        is MatrixRow.DoubleRow -> satisfiesDouble(
            value = row.coeffs[0],
            activityMag = abs(row.coeffs[0]),
            row = row,
            columns = columns,
        )
    }
    return when {
        !holds0 && !holds1 -> {
            journal?.recordMatrixInfeasible()
            columns.markInfeasible()
            RowFoldResult.Tombstone()
        }
        holds0 && holds1 -> RowFoldResult.Tombstone()
        else -> {
            val changed = columns.pinBool(boolVar, holds1, journal)
            columns.markInitialBoolPinConsumed(boolVar, journal)
            RowFoldResult.Tombstone(changedBool = if (changed) boolVar else -1)
        }
    }
}

private fun foldSingleInt(
    row: MatrixRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult = when (row) {
    is MatrixRow.LongRow -> foldSingleIntLong(row, v, columns, journal)
    is MatrixRow.WideRow -> foldSingleIntWide(row, v, columns, journal)
    is MatrixRow.DoubleRow -> foldSingleIntDouble(row, v, columns, journal)
}

private fun foldSingleIntLong(
    row: MatrixRow.LongRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val a = row.coeffs[0]
    if (row.excluded) {
        if (row.lower == Long.MIN_VALUE && a == -1L) {
            return if (columns.hasIntUpper(v)) RowFoldResult.Tombstone() else RowFoldResult.Retain(row)
        }
        if (row.lower % a != 0L) return RowFoldResult.Tombstone()
        val q = row.lower / a
        return when (columns.excludeIntValue(v, q, journal)) {
            IntExcludeResult.ALREADY_EXCLUDED -> RowFoldResult.Tombstone()
            IntExcludeResult.EXCLUDED, IntExcludeResult.INFEASIBLE -> RowFoldResult.Tombstone(changedInt = v)
            IntExcludeResult.RETAIN_OPEN_INTERIOR -> RowFoldResult.Retain(row)
        }
    }
    if (columns.relaxesRows && (row.lowerDivisor > BIG_ONE || row.upperDivisor > BIG_ONE)) {
        val dL = row.lowerDivisor.toDouble()
        val dU = row.upperDivisor.toDouble()
        val lo = if (row.hasLower) row.lower.toDouble() / dL else Double.NEGATIVE_INFINITY
        val hi = if (row.hasUpper) row.upper.toDouble() / dU else Double.POSITIVE_INFINITY
        val aL = a.toDouble() / dL
        val aU = a.toDouble() / dU
        return foldSingleIntFloatNumerical(
            row = row, v = v, aLower = aL, aUpper = aU, lower = lo, upper = hi,
            lowerStrict = row.lowerStrict, upperStrict = row.upperStrict,
            columns = columns, journal = journal,
        )
    }
    var newLo: Long? = null
    var newHi: Long? = null
    if (row.hasLower) {
        val rhs = if (row.lowerStrict) {
            addExactOrNull(row.lower, 1L) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        } else {
            row.lower
        }
        if (a > 0L) {
            newLo = ceilDivLong(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        } else {
            newHi = floorDivLong(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        }
    }
    if (row.hasUpper) {
        val rhs = if (row.upperStrict) {
            subExactOrNull(row.upper, 1L) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        } else {
            row.upper
        }
        if (a > 0L) {
            val cand = floorDivLong(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
            newHi = if (newHi == null) cand else minOf(newHi, cand)
        } else {
            val cand = ceilDivLong(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
            newLo = if (newLo == null) cand else maxOf(newLo, cand)
        }
    }
    var changed = false
    if (newLo != null && columns.tightenIntLower(v, newLo, journal)) changed = true
    if (!columns.infeasible && newHi != null && columns.tightenIntUpper(v, newHi, journal)) changed = true
    return RowFoldResult.Tombstone(changedInt = if (changed) v else -1)
}

private fun foldSingleIntWide(
    row: MatrixRow.WideRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val a = row.coeffs[0]
    if (row.excluded) {
        val point = row.lower ?: return RowFoldResult.Tombstone()
        if (!(point % a).isZero()) return RowFoldResult.Tombstone()
        val q = point / a
        if (!q.fitsLong()) {
            val outOfBounds = (q.signum() > 0 && columns.hasIntUpper(v)) || (q.signum() < 0 && columns.hasIntLower(v))
            return if (outOfBounds) RowFoldResult.Tombstone() else RowFoldResult.Retain(row)
        }
        return when (columns.excludeIntValue(v, q.toLongExact(), journal)) {
            IntExcludeResult.ALREADY_EXCLUDED -> RowFoldResult.Tombstone()
            IntExcludeResult.EXCLUDED, IntExcludeResult.INFEASIBLE -> RowFoldResult.Tombstone(changedInt = v)
            IntExcludeResult.RETAIN_OPEN_INTERIOR -> RowFoldResult.Retain(row)
        }
    }
    var derivedLo: BigInt? = null
    var derivedHi: BigInt? = null
    row.lower?.let { raw ->
        val rhs = if (row.lowerStrict) raw + BIG_ONE else raw
        if (a.signum() > 0) {
            derivedLo = ceilDiv(rhs, a)
        } else {
            derivedHi = floorDiv(rhs, a)
        }
    }
    row.upper?.let { raw ->
        val rhs = if (row.upperStrict) raw - BIG_ONE else raw
        if (a.signum() > 0) {
            val cand = floorDiv(rhs, a)
            derivedHi = if (derivedHi == null || cand < derivedHi) cand else derivedHi
        } else {
            val cand = ceilDiv(rhs, a)
            derivedLo = if (derivedLo == null || cand > derivedLo) cand else derivedLo
        }
    }
    if (derivedLo != null && derivedHi != null && derivedLo > derivedHi) {
        journal?.recordMatrixInfeasible()
        columns.markInfeasible()
        return RowFoldResult.Tombstone(changedInt = v)
    }
    var changed = false
    var retainRow = false
    derivedLo?.let { lo ->
        when {
            lo.fitsLong() -> if (columns.tightenIntLower(v, lo.toLongExact(), journal)) changed = true
            lo.signum() > 0 -> {
                if (columns.hasIntUpper(v)) {
                    journal?.recordMatrixInfeasible()
                    columns.markInfeasible()
                    return RowFoldResult.Tombstone(changedInt = v)
                }
                retainRow = true
            }
            else -> if (!columns.hasIntLower(v)) retainRow = true
        }
    }
    if (!columns.infeasible) {
        derivedHi?.let { hi ->
            when {
                hi.fitsLong() -> if (columns.tightenIntUpper(v, hi.toLongExact(), journal)) changed = true
                hi.signum() < 0 -> {
                    if (columns.hasIntLower(v)) {
                        journal?.recordMatrixInfeasible()
                        columns.markInfeasible()
                        return RowFoldResult.Tombstone(changedInt = v)
                    }
                    retainRow = true
                }
                else -> if (!columns.hasUpper(v)) retainRow = true
            }
        }
    }
    val ch = if (changed) v else -1
    return if (retainRow &&
        !columns.infeasible) RowFoldResult.Retain(row, changedInt = ch) else RowFoldResult.Tombstone(changedInt = ch)
}

private fun MatrixColumns.hasUpper(v: Int): Boolean = hasIntUpper(v)

private fun foldSingleIntDouble(
    row: MatrixRow.DoubleRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (columns.relaxesRows) {
        if (row.excluded || row.lowerStrict || row.upperStrict) return RowFoldResult.Retain(row)
        val a = row.coeffs[0]
        return foldSingleIntFloatNumerical(
            row = row, v = v, aLower = a, aUpper = a, lower = row.lower, upper = row.upper,
            lowerStrict = false, upperStrict = false, columns = columns, journal = journal,
        )
    }
    // Exact mode: interpret binary64 constants as their exact rationals.
    val exactA = BigFraction.ofDouble(row.coeffs[0]) ?: return RowFoldResult.Retain(row)
    if (row.excluded) {
        val exactPoint = BigFraction.ofDouble(row.lower) ?: return RowFoldResult.Retain(row)
        val q = exactPoint * exactA.reciprocal()
        if (q.den != BIG_ONE) return RowFoldResult.Tombstone()
        if (!q.num.fitsLong()) {
            val outOfBounds = (q.num.signum() > 0 && columns.hasIntUpper(v)) ||
                (q.num.signum() < 0 && columns.hasIntLower(v))
            return if (outOfBounds) RowFoldResult.Tombstone() else RowFoldResult.Retain(row)
        }
        return when (columns.excludeIntValue(v, q.num.toLongExact(), journal)) {
            IntExcludeResult.ALREADY_EXCLUDED -> RowFoldResult.Tombstone()
            IntExcludeResult.EXCLUDED, IntExcludeResult.INFEASIBLE -> RowFoldResult.Tombstone(changedInt = v)
            IntExcludeResult.RETAIN_OPEN_INTERIOR -> RowFoldResult.Retain(row)
        }
    }
    var derivedLo: BigInt? = null
    var derivedHi: BigInt? = null
    if (row.hasLower) {
        val exactLo = BigFraction.ofDouble(row.lower) ?: return RowFoldResult.Retain(row)
        val ratio = exactLo * exactA.reciprocal()
        if (exactA.num.signum() > 0) {
            derivedLo = exactIntLower(ratio, row.lowerStrict)
        } else {
            derivedHi = exactIntUpper(ratio, row.lowerStrict)
        }
    }
    if (row.hasUpper) {
        val exactHi = BigFraction.ofDouble(row.upper) ?: return RowFoldResult.Retain(row)
        val ratio = exactHi * exactA.reciprocal()
        if (exactA.num.signum() > 0) {
            val cand = exactIntUpper(ratio, row.upperStrict)
            derivedHi = if (derivedHi == null || cand < derivedHi) cand else derivedHi
        } else {
            val cand = exactIntLower(ratio, row.upperStrict)
            derivedLo = if (derivedLo == null || cand > derivedLo) cand else derivedLo
        }
    }
    if (derivedLo != null && derivedHi != null && derivedLo > derivedHi) {
        journal?.recordMatrixInfeasible()
        columns.markInfeasible()
        return RowFoldResult.Tombstone(changedInt = v)
    }
    var changed = false
    var retain = false
    derivedLo?.let { lo ->
        if (lo.fitsLong()) {
            if (columns.tightenIntLower(v, lo.toLongExact(), journal)) changed = true
        } else if (lo.signum() > 0 && columns.hasIntUpper(v)) {
            journal?.recordMatrixInfeasible()
            columns.markInfeasible()
            return RowFoldResult.Tombstone(changedInt = v)
        } else if (!columns.hasIntLower(v) || lo.signum() > 0) {
            retain = true
        }
    }
    if (!columns.infeasible) {
        derivedHi?.let { hi ->
            if (hi.fitsLong()) {
                if (columns.tightenIntUpper(v, hi.toLongExact(), journal)) changed = true
            } else if (hi.signum() < 0 && columns.hasIntLower(v)) {
                journal?.recordMatrixInfeasible()
                columns.markInfeasible()
                return RowFoldResult.Tombstone(changedInt = v)
            } else if (!columns.hasIntUpper(v) || hi.signum() < 0) {
                retain = true
            }
        }
    }
    val ch = if (changed) v else -1
    return if (retain &&
        !columns.infeasible) RowFoldResult.Retain(row, changedInt = ch) else RowFoldResult.Tombstone(changedInt = ch)
}

private fun exactIntLower(ratio: BigFraction, strict: Boolean): BigInt {
    val q = ceilDiv(ratio.num, ratio.den)
    return if (strict && ratio.den == BIG_ONE) q + BIG_ONE else q
}

private fun exactIntUpper(ratio: BigFraction, strict: Boolean): BigInt {
    val q = floorDiv(ratio.num, ratio.den)
    return if (strict && ratio.den == BIG_ONE) q - BIG_ONE else q
}

// Pure float-arithmetic conservative folding for integer bounds under source tolerance; zero exact fallback.
private fun foldSingleIntFloatNumerical(
    row: MatrixRow,
    v: Int,
    aLower: Double,
    aUpper: Double,
    lower: Double,
    upper: Double,
    lowerStrict: Boolean,
    upperStrict: Boolean,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (lowerStrict || upperStrict) return RowFoldResult.Retain(row)
    if (lower.isFinite() && (!aLower.isFinite() || aLower == 0.0)) return RowFoldResult.Retain(row)
    if (upper.isFinite() && (!aUpper.isFinite() || aUpper == 0.0)) return RowFoldResult.Retain(row)
    var changed = false
    var allFolded = true
    if (lower.isFinite()) {
        val effL = widenLowerBoundFloat(lower, columns)
        val raw = effL / aLower
        if (aLower > 0.0) {
            val cand = if (isExactDoubleDivision(effL, aLower, raw)) raw else raw.nextDown()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                if (columns.tightenIntLower(v, ceil(cand).toLong(), journal)) changed = true
            } else if (cand < -SAFE_INT_DOUBLE_LIMIT && columns.hasIntLower(v)) {
                // Redundant against existing finite lower bound.
            } else {
                allFolded = false
            }
        } else {
            val cand = if (isExactDoubleDivision(effL, aLower, raw)) raw else raw.nextUp()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                if (columns.tightenIntUpper(v, floor(cand).toLong(), journal)) changed = true
            } else if (cand > SAFE_INT_DOUBLE_LIMIT && columns.hasIntUpper(v)) {
                // Redundant against existing finite upper bound.
            } else {
                allFolded = false
            }
        }
    }
    if (!columns.infeasible && upper.isFinite()) {
        val effU = widenUpperBoundFloat(upper, columns)
        val raw = effU / aUpper
        if (aUpper > 0.0) {
            val cand = if (isExactDoubleDivision(effU, aUpper, raw)) raw else raw.nextUp()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                if (columns.tightenIntUpper(v, floor(cand).toLong(), journal)) changed = true
            } else if (cand > SAFE_INT_DOUBLE_LIMIT && columns.hasIntUpper(v)) {
                // Redundant against existing finite upper bound.
            } else {
                allFolded = false
            }
        } else {
            val cand = if (isExactDoubleDivision(effU, aUpper, raw)) raw else raw.nextDown()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                if (columns.tightenIntLower(v, ceil(cand).toLong(), journal)) changed = true
            } else if (cand < -SAFE_INT_DOUBLE_LIMIT && columns.hasIntLower(v)) {
                // Redundant against existing finite lower bound.
            } else {
                allFolded = false
            }
        }
    }
    val ch = if (changed) v else -1
    return if (allFolded || columns.infeasible) {
        RowFoldResult.Tombstone(changedInt = ch)
    } else {
        RowFoldResult.Retain(row, changedInt = ch)
    }
}

private fun widenUpperBoundFloat(upper: Double, columns: MatrixColumns): Double {
    val absTol = columns.absTolerance
    val relTol = columns.relTolerance
    val s1 = upper + absTol
    if (relTol == 0.0) return if (absTol == 0.0) upper else s1.nextUp()
    val s2 = upper + relTol * abs(upper)
    val s3 = if (relTol < 1.0) {
        if (upper >= 0.0) upper / (1.0 - relTol) else upper / (1.0 + relTol)
    } else {
        Double.POSITIVE_INFINITY
    }
    return maxOf(s1, s2, s3).nextUp()
}

private fun widenLowerBoundFloat(lower: Double, columns: MatrixColumns): Double {
    val absTol = columns.absTolerance
    val relTol = columns.relTolerance
    val s1 = lower - absTol
    if (relTol == 0.0) return if (absTol == 0.0) lower else s1.nextDown()
    val s2 = lower - relTol * abs(lower)
    val s3 = if (relTol < 1.0) {
        if (lower <= 0.0) lower / (1.0 - relTol) else lower / (1.0 + relTol)
    } else {
        Double.NEGATIVE_INFINITY
    }
    return minOf(s1, s2, s3).nextDown()
}

private fun foldSingleReal(
    row: MatrixRow,
    r: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (row.excluded || row.lowerStrict || row.upperStrict) return RowFoldResult.Retain(row)
    // Numerical mode retains 1-variable real rows: variable bounds and scaled rows carry distinct
    // feasibility tolerances, and outward binary64 widening shifts optima when a row is tombstoned.
    if (columns.relaxesRows) return RowFoldResult.Retain(row)
    return foldSingleRealExact(row, r, columns, journal)
}

// Exact mode: fold only sides whose quotient bound/a is exact in binary64; retain non-dyadic exact sides.
private fun foldSingleRealExact(
    row: MatrixRow,
    r: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val positiveCoeff: Boolean
    val lowerQuotient: Double?
    val upperQuotient: Double?
    val hasLower: Boolean
    val hasUpper: Boolean
    when (row) {
        is MatrixRow.DoubleRow -> {
            val a = row.coeffs[0]
            positiveCoeff = a > 0.0
            hasLower = row.hasLower
            hasUpper = row.hasUpper
            lowerQuotient = if (hasLower) exactBinary64Quotient(row.lower, a) else null
            upperQuotient = if (hasUpper) exactBinary64Quotient(row.upper, a) else null
        }
        is MatrixRow.LongRow -> {
            val a = bigIntOf(row.coeffs[0])
            positiveCoeff = row.coeffs[0] > 0L
            hasLower = row.hasLower
            hasUpper = row.hasUpper
            lowerQuotient = if (hasLower) exactBinary64Quotient(bigIntOf(row.lower), a) else null
            upperQuotient = if (hasUpper) exactBinary64Quotient(bigIntOf(row.upper), a) else null
        }
        is MatrixRow.WideRow -> {
            val a = row.coeffs[0]
            positiveCoeff = a.signum() > 0
            hasLower = row.hasLower
            hasUpper = row.hasUpper
            lowerQuotient = row.lower?.let { exactBinary64Quotient(it, a) }
            upperQuotient = row.upper?.let { exactBinary64Quotient(it, a) }
        }
    }
    val foldedLower = !hasLower || lowerQuotient != null
    val foldedUpper = !hasUpper || upperQuotient != null
    var changed = false
    if (lowerQuotient != null) {
        val tightened = if (positiveCoeff) {
            columns.tightenRealLower(r, lowerQuotient, journal)
        } else {
            columns.tightenRealUpper(r, lowerQuotient, journal)
        }
        if (tightened) changed = true
    }
    if (!columns.infeasible && upperQuotient != null) {
        val tightened = if (positiveCoeff) {
            columns.tightenRealUpper(r, upperQuotient, journal)
        } else {
            columns.tightenRealLower(r, upperQuotient, journal)
        }
        if (tightened) changed = true
    }
    val ch = if (changed) r else -1
    if ((foldedLower && foldedUpper) || columns.infeasible) {
        return RowFoldResult.Tombstone(changedReal = ch)
    }
    if (!hasLower || !hasUpper || (!foldedLower && !foldedUpper)) {
        return RowFoldResult.Retain(row, changedReal = ch)
    }
    // One side of a two-sided exact real row folded into column bounds; retain only the remaining non-dyadic side.
    val remaining = dropFoldedSide(row, dropLower = foldedLower)
    return RowFoldResult.Retain(remaining, changedReal = ch)
}

private fun dropFoldedSide(row: MatrixRow, dropLower: Boolean): MatrixRow = when (row) {
    is MatrixRow.DoubleRow -> MatrixRow.ofDouble(
        refs = row.refs,
        coeffs = row.coeffs,
        lower = if (dropLower) Double.NEGATIVE_INFINITY else row.lower,
        upper = if (dropLower) row.upper else Double.POSITIVE_INFINITY,
        activator = row.activator,
    )
    is MatrixRow.LongRow -> MatrixRow.ofLong(
        refs = row.refs,
        coeffs = row.coeffs,
        hasLower = !dropLower && row.hasLower,
        lower = if (dropLower) 0L else row.lower,
        hasUpper = dropLower && row.hasUpper,
        upper = if (dropLower) row.upper else 0L,
        activator = row.activator,
        lowerDivisor = if (dropLower) BIG_ONE else row.lowerDivisor,
        upperDivisor = if (dropLower) row.upperDivisor else BIG_ONE,
    )
    is MatrixRow.WideRow -> MatrixRow.ofWide(
        refs = row.refs,
        coeffs = row.coeffs,
        lower = if (dropLower) null else row.lower,
        upper = if (dropLower) row.upper else null,
        activator = row.activator,
        lowerDivisor = if (dropLower) BIG_ONE else row.lowerDivisor,
        upperDivisor = if (dropLower) row.upperDivisor else BIG_ONE,
    )
}
