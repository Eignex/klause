package com.eignex.klause.presolve

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.forEachEqualTermGroup
import com.eignex.klause.ir.termOrderKey
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.klause.util.VELTKAMP_SPLIT
import com.eignex.klause.util.ceilDivOrNull
import com.eignex.klause.util.floorDivOrNull
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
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

// Outcome of folding a 0- or 1-variable unconditional MatrixRow into column bounds, with the column it changed.
internal sealed class RowFoldResult(val changedBool: Int, val changedInt: Int, val changedReal: Int) {
    val changesColumn: Boolean get() = changedBool >= 0 || changedInt >= 0 || changedReal >= 0

    class Tombstone(changedBool: Int = -1, changedInt: Int = -1, changedReal: Int = -1) :
        RowFoldResult(changedBool, changedInt, changedReal)

    class Retain(val row: MatrixRow, changedBool: Int = -1, changedInt: Int = -1, changedReal: Int = -1) :
        RowFoldResult(changedBool, changedInt, changedReal)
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

    // Whether column bounds, or the activator alone, can hold this row.
    val isFoldable: Boolean get() = size == 0 || (isUnconditional && size == 1)

    abstract val hasLower: Boolean
    abstract val hasUpper: Boolean
    open val lowerDivisor: BigInt get() = BIG_ONE
    open val upperDivisor: BigInt get() = BIG_ONE

    // Whether both sides are the same number.
    val isPoint: Boolean get() = hasLower && hasUpper && when (this) {
        is LongRow -> lower == upper
        is WideRow -> lower == upper
        is DoubleRow -> lower == upper
    }

    // The one comparison this row states, or null when its sides need two.
    val relation: LinearOp? get() = when {
        excluded -> LinearOp.NE
        hasLower && hasUpper -> LinearOp.EQ.takeIf { isPoint && !lowerStrict && !upperStrict }
        hasUpper -> LinearOp.LE
        hasLower -> LinearOp.GE
        else -> null
    }

    fun ref(k: Int): Int = refs[k]

    fun exactCoeff(k: Int): BigFraction? = when (this) {
        is LongRow -> BigFraction.ofLong(coeffs[k])
        is WideRow -> BigFraction.of(coeffs[k], BIG_ONE)
        is DoubleRow -> BigFraction.ofDouble(coeffs[k])
    }

    // Null when the side is open. An excluded row has no sides, and its lower one holds the point it forbids.
    fun exactLower(): BigFraction? = when (this) {
        is LongRow -> if (hasLower || excluded) BigFraction.ofLong(lower) else null
        is WideRow -> lower?.let { BigFraction.of(it, BIG_ONE) }
        is DoubleRow -> BigFraction.ofDouble(lower)
    }

    fun exactUpper(): BigFraction? = when (this) {
        is LongRow -> if (hasUpper) BigFraction.ofLong(upper) else null
        is WideRow -> upper?.let { BigFraction.of(it, BIG_ONE) }
        is DoubleRow -> BigFraction.ofDouble(upper)
    }

    // The row in binary64, with a fresh coefficient array and an open side at infinity.
    class InDoubles(row: MatrixRow, val coeffs: DoubleArray, val lower: Double, val upper: Double) {
        val lowerDivisor: Double = row.lowerDivisor.toDouble()
        val upperDivisor: Double = row.upperDivisor.toDouble()
    }

    // An excluded row has no sides, and `lower` holds the point it forbids.
    fun inDoubles(): InDoubles = when (this) {
        is DoubleRow -> InDoubles(this, coeffs.copyOf(), lower, upper)
        is LongRow -> InDoubles(
            this,
            DoubleArray(size) { coeffs[it].toDouble() },
            if (hasLower || excluded) lower.toDouble() else Double.NEGATIVE_INFINITY,
            if (hasUpper) upper.toDouble() else Double.POSITIVE_INFINITY,
        )
        is WideRow -> InDoubles(
            this,
            DoubleArray(size) { coeffs[it].toDouble() },
            lower?.toDouble() ?: Double.NEGATIVE_INFINITY,
            upper?.toDouble() ?: Double.POSITIVE_INFINITY,
        )
    }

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
        return withRefs(mappedRefs, nextAct)
    }

    // This row over other terms, in canonical form, with its coefficients and sides unchanged.
    fun withRefs(newRefs: IntArray, newActivator: Int = activator): MatrixRow = when (this) {
        is LongRow -> ofLong(
            refs = newRefs,
            coeffs = coeffs,
            hasLower = hasLower,
            lower = lower,
            hasUpper = hasUpper,
            upper = upper,
            lowerStrict = lowerStrict,
            upperStrict = upperStrict,
            excluded = excluded,
            activator = newActivator,
            lowerDivisor = lowerDivisor,
            upperDivisor = upperDivisor,
        )
        is WideRow -> ofWide(
            refs = newRefs,
            coeffs = coeffs,
            lower = lower,
            upper = upper,
            lowerStrict = lowerStrict,
            upperStrict = upperStrict,
            excluded = excluded,
            activator = newActivator,
            lowerDivisor = lowerDivisor,
            upperDivisor = upperDivisor,
        )
        is DoubleRow -> ofDouble(
            refs = newRefs,
            coeffs = coeffs,
            lower = lower,
            upper = upper,
            lowerStrict = lowerStrict,
            upperStrict = upperStrict,
            excluded = excluded,
            activator = newActivator,
        )
    }

    // This row with one side opened, keeping the strictness and the divisor of the other.
    fun withoutSide(dropLower: Boolean): MatrixRow = when (this) {
        is LongRow -> LongRow(
            refs = refs,
            coeffs = coeffs,
            hasLower = !dropLower && hasLower,
            lower = if (dropLower) 0L else lower,
            hasUpper = dropLower && hasUpper,
            upper = if (dropLower) upper else 0L,
            lowerStrict = !dropLower && lowerStrict,
            upperStrict = dropLower && upperStrict,
            excluded = false,
            activator = activator,
            lowerDivisor = if (dropLower) BIG_ONE else lowerDivisor,
            upperDivisor = if (dropLower) upperDivisor else BIG_ONE,
        )
        is WideRow -> ofWide(
            refs = refs,
            coeffs = coeffs,
            lower = if (dropLower) null else lower,
            upper = if (dropLower) upper else null,
            lowerStrict = !dropLower && lowerStrict,
            upperStrict = dropLower && upperStrict,
            activator = activator,
            lowerDivisor = if (dropLower) BIG_ONE else lowerDivisor,
            upperDivisor = if (dropLower) upperDivisor else BIG_ONE,
        )
        is DoubleRow -> DoubleRow(
            refs = refs,
            coeffs = coeffs,
            lower = if (dropLower) Double.NEGATIVE_INFINITY else lower,
            upper = if (dropLower) upper else Double.POSITIVE_INFINITY,
            lowerStrict = !dropLower && lowerStrict,
            upperStrict = dropLower && upperStrict,
            excluded = false,
            activator = activator,
        )
    }

    // Compact 64-bit integral storage (fast path, zero BigInt allocations on common rows).
    class LongRow internal constructor(
        refs: IntArray,
        val coeffs: LongArray,
        override val hasLower: Boolean,
        val lower: Long,
        override val hasUpper: Boolean,
        val upper: Long,
        lowerStrict: Boolean = false,
        upperStrict: Boolean = false,
        excluded: Boolean = false,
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
        override val hasLower: Boolean get() = !excluded && lower != null
        override val hasUpper: Boolean get() = !excluded && upper != null

        fun coeff(k: Int): BigInt = coeffs[k]
    }

    // Floating binary64 storage for RealConstants rows.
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
        override val hasLower: Boolean get() = !excluded && lower.isFinite()
        override val hasUpper: Boolean get() = !excluded && upper.isFinite()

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
        if (columns.semantics.relaxesRows(base.realCount)) {
            return substituteRelaxedRow(base, nextActivator, nextActivator != activator, columns)
        }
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

    private fun canComplementSingleRelation(): Boolean = !hasLower || !hasUpper || relation == LinearOp.EQ

    // Folds a 0-variable row (unconditional or reified) or a 1-variable unconditional row into column bounds.
    fun foldUnconditional(columns: MatrixColumns, journal: MatrixUndoJournal? = null): RowFoldResult {
        if (size == 0) {
            return if (activator == LinearRow.ALWAYS) {
                foldZeroVar(this, columns, journal)
            } else {
                foldZeroVarActivated(this, activator, columns, journal)
            }
        }
        if (!isFoldable) return RowFoldResult.Retain(this)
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

        internal fun canonicalOrderKey(ref: Int): Long = termOrderKey(ref)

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
            fun widened(): MatrixRow = ofWide(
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
            var shift = 0L
            val rawCanonical = IntArray(n)
            val rawCoeffs = LongArray(n)
            for (k in 0 until n) {
                val r = refs[k]
                val c = coeffs[k]
                if (Term.isBool(r) && !Lit.isPositive(Term.lit(r))) {
                    rawCanonical[k] = Term.ofLit(Lit.make(Lit.variable(Term.lit(r)), true))
                    if (c == Long.MIN_VALUE) return widened()
                    rawCoeffs[k] = -c
                    shift = addExactOrNull(shift, c) ?: return widened()
                } else {
                    rawCanonical[k] = r
                    rawCoeffs[k] = c
                }
            }
            val shiftedLower = if (hasLower || excluded) {
                subExactOrNull(lower, shift) ?: return widened()
            } else {
                0L
            }
            val shiftedUpper = if (hasUpper) {
                subExactOrNull(upper, shift) ?: return widened()
            } else {
                0L
            }

            val outRefs = IntArray(n)
            val outCoeffs = LongArray(n)
            var outSize = 0
            var hasReal = false
            var sum = 0L
            forEachEqualTermGroup(rawCanonical, { sum = rawCoeffs[it] }, {
                sum = addExactOrNull(sum, rawCoeffs[it]) ?: return widened()
            }) { ref ->
                if (sum != 0L) {
                    outRefs[outSize] = ref
                    outCoeffs[outSize] = sum
                    outSize++
                    if (Term.isReal(ref)) hasReal = true
                }
            }

            var finalLower = shiftedLower
            var finalUpper = shiftedUpper
            var finalLoStrict = lowerStrict
            var finalHiStrict = upperStrict
            if (!excluded && !hasReal) {
                if (hasLower && finalLoStrict) {
                    finalLower = addExactOrNull(finalLower, 1L) ?: return widened()
                    finalLoStrict = false
                }
                if (hasUpper && finalHiStrict) {
                    finalUpper = subExactOrNull(finalUpper, 1L) ?: return widened()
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
            val outRefs = IntArray(n)
            val outCoeffs = ArrayList<BigInt>(n)
            var hasReal = false
            var sum = BIG_ZERO
            forEachEqualTermGroup(rawCanonical, { sum = rawCoeffs[it] }, { sum += rawCoeffs[it] }) { ref ->
                if (!sum.isZero()) {
                    outRefs[outCoeffs.size] = ref
                    outCoeffs.add(sum)
                    if (Term.isReal(ref)) hasReal = true
                }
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

        // Canonical binary64 row when every polarity shift and coalescing sum is exact; null if any rounded.
        @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
        fun ofDoubleIfExact(
            refs: IntArray,
            coeffs: DoubleArray,
            lower: Double,
            upper: Double,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            excluded: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): DoubleRow? {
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
                    val nextShift = shift + c
                    if (!isExactDoubleSum(shift, c, nextShift)) return null
                    shift = nextShift
                } else {
                    rawCanonical[k] = r
                    rawCoeffs[k] = MatrixColumns.normalizeZero(c)
                }
            }
            val outRefs = IntArray(n)
            val outCoeffs = DoubleArray(n)
            var outSize = 0
            var sum = 0.0
            var rounded = false
            forEachEqualTermGroup(
                rawCanonical,
                { sum = rawCoeffs[it] },
                {
                    val add = rawCoeffs[it]
                    val next = sum + add
                    if (!isExactDoubleSum(sum, add, next)) rounded = true
                    sum = next
                },
            ) { ref ->
                if (sum != 0.0) {
                    outRefs[outSize] = ref
                    outCoeffs[outSize] = MatrixColumns.normalizeZero(sum)
                    outSize++
                }
            }
            if (rounded) return null
            val finalLower = if (excluded || lower.isFinite()) {
                val shifted = lower - shift
                if (shift != 0.0 && !isExactDoubleSum(lower, -shift, shifted)) return null
                MatrixColumns.normalizeZero(shifted)
            } else {
                Double.NEGATIVE_INFINITY
            }
            val finalUpper = if (!excluded && upper.isFinite()) {
                val shifted = upper - shift
                if (shift != 0.0 && !isExactDoubleSum(upper, -shift, shifted)) return null
                MatrixColumns.normalizeZero(shifted)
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

        // Exact-mode binary64 ingestion: stays a DoubleRow when error-free, otherwise promotes to exact integer form.
        @Suppress("LongParameterList", "ReturnCount")
        fun ofDoubleExact(
            refs: IntArray,
            coeffs: DoubleArray,
            lower: Double,
            upper: Double,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            excluded: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): MatrixRow {
            ofDoubleIfExact(
                refs, coeffs, lower, upper, lowerStrict, upperStrict, excluded, activator,
            )?.let { return it }
            val exactCoeffs = Array(coeffs.size) { k ->
                BigFraction.ofDouble(coeffs[k]) ?: return ofDouble(
                    refs, coeffs, lower, upper, lowerStrict, upperStrict, excluded, activator,
                )
            }
            val exactLower = if (excluded || lower.isFinite()) {
                BigFraction.ofDouble(lower) ?: return ofDouble(
                    refs, coeffs, lower, upper, lowerStrict, upperStrict, excluded, activator,
                )
            } else {
                null
            }
            val exactUpper = if (!excluded && upper.isFinite()) {
                BigFraction.ofDouble(upper) ?: return ofDouble(
                    refs, coeffs, lower, upper, lowerStrict, upperStrict, excluded, activator,
                )
            } else {
                null
            }
            return ofExactFractions(
                refs, exactCoeffs, exactLower, exactUpper, lowerStrict, upperStrict, excluded, activator,
            )
        }

        // Clears rational denominators exactly and canonicalizes via [ofWide]. Used only under exact row semantics.
        @Suppress("LongParameterList")
        fun ofExactFractions(
            refs: IntArray,
            coeffs: Array<BigFraction>,
            lower: BigFraction?,
            upper: BigFraction?,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            excluded: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): MatrixRow {
            var scale = BIG_ONE
            fun absorb(f: BigFraction?) {
                if (f != null && f.den != BIG_ONE) scale = (scale / scale.gcd(f.den)) * f.den
            }
            for (c in coeffs) absorb(c)
            absorb(lower)
            absorb(upper)
            val scaledCoeffs = Array(coeffs.size) { k -> coeffs[k].num * (scale / coeffs[k].den) }
            val scaledLower = lower?.let { it.num * (scale / it.den) }
            val scaledUpper = upper?.let { it.num * (scale / it.den) }
            return ofWide(
                refs = refs,
                coeffs = scaledCoeffs,
                lower = scaledLower,
                upper = scaledUpper,
                lowerStrict = lowerStrict,
                upperStrict = upperStrict,
                excluded = excluded,
                activator = activator,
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
            val outRefs = IntArray(n)
            val outCoeffs = DoubleArray(n)
            var outSize = 0
            var sum = 0.0
            forEachEqualTermGroup(rawCanonical, { sum = rawCoeffs[it] }, { sum += rawCoeffs[it] }) { ref ->
                if (sum != 0.0) {
                    outRefs[outSize] = ref
                    outCoeffs[outSize] = MatrixColumns.normalizeZero(sum)
                    outSize++
                }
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

        // A row `terms relation bound`. An equality or an exclusion has no strict form, so it ignores [strict].
        fun ofRelation(
            refs: IntArray,
            coeffs: LongArray,
            relation: LinearOp,
            bound: Long,
            strict: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
            lowerDivisor: BigInt = BIG_ONE,
            upperDivisor: BigInt = BIG_ONE,
        ): MatrixRow {
            val hasUpper = relation == LinearOp.LE || relation == LinearOp.EQ
            return ofLong(
                refs, coeffs,
                hasLower = relation == LinearOp.GE || relation == LinearOp.EQ,
                lower = if (relation == LinearOp.LE) 0L else bound,
                hasUpper = hasUpper, upper = if (hasUpper) bound else 0L,
                lowerStrict = strict && relation == LinearOp.GE, upperStrict = strict && relation == LinearOp.LE,
                excluded = relation == LinearOp.NE, activator = activator,
                lowerDivisor = lowerDivisor, upperDivisor = upperDivisor,
            )
        }

        fun ofRelation(
            refs: IntArray,
            coeffs: Array<BigInt>,
            relation: LinearOp,
            bound: BigInt?,
            strict: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
            lowerDivisor: BigInt = BIG_ONE,
            upperDivisor: BigInt = BIG_ONE,
        ): MatrixRow = ofWide(
            refs, coeffs,
            lower = if (relation == LinearOp.LE) null else bound,
            upper = if (relation == LinearOp.LE || relation == LinearOp.EQ) bound else null,
            lowerStrict = strict && relation == LinearOp.GE, upperStrict = strict && relation == LinearOp.LE,
            excluded = relation == LinearOp.NE, activator = activator,
            lowerDivisor = lowerDivisor, upperDivisor = upperDivisor,
        )

        fun ofRelation(
            refs: IntArray,
            coeffs: DoubleArray,
            relation: LinearOp,
            bound: Double,
            strict: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): DoubleRow = ofDouble(
            refs, coeffs,
            lower = if (relation == LinearOp.LE) Double.NEGATIVE_INFINITY else bound,
            upper = if (relation == LinearOp.LE || relation == LinearOp.EQ) bound else Double.POSITIVE_INFINITY,
            lowerStrict = strict && relation == LinearOp.GE, upperStrict = strict && relation == LinearOp.LE,
            excluded = relation == LinearOp.NE, activator = activator,
        )

        fun ofRelationIfExact(
            refs: IntArray,
            coeffs: DoubleArray,
            relation: LinearOp,
            bound: Double,
            strict: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): DoubleRow? = ofDoubleIfExact(
            refs, coeffs,
            lower = if (relation == LinearOp.LE) Double.NEGATIVE_INFINITY else bound,
            upper = if (relation == LinearOp.LE || relation == LinearOp.EQ) bound else Double.POSITIVE_INFINITY,
            lowerStrict = strict && relation == LinearOp.GE, upperStrict = strict && relation == LinearOp.LE,
            excluded = relation == LinearOp.NE, activator = activator,
        )

        fun ofRelationExact(
            refs: IntArray,
            coeffs: DoubleArray,
            relation: LinearOp,
            bound: Double,
            strict: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): MatrixRow = ofDoubleExact(
            refs, coeffs,
            lower = if (relation == LinearOp.LE) Double.NEGATIVE_INFINITY else bound,
            upper = if (relation == LinearOp.LE || relation == LinearOp.EQ) bound else Double.POSITIVE_INFINITY,
            lowerStrict = strict && relation == LinearOp.GE, upperStrict = strict && relation == LinearOp.LE,
            excluded = relation == LinearOp.NE, activator = activator,
        )
    }
}

// Knuth TwoSum exactness check: true iff `a + b == sum` in binary64 with zero rounding error.
internal fun isExactDoubleSum(a: Double, b: Double, sum: Double): Boolean {
    if (!a.isFinite() || !b.isFinite() || !sum.isFinite()) return false
    val bb = sum - a
    return (a - (sum - bb)) + (b - bb) == 0.0
}

private fun isPowerOfTwo(value: Double): Boolean =
    value.isFinite() && value != 0.0 && (value.toRawBits() and 0x000F_FFFF_FFFF_FFFFL) == 0L

// Pure binary64 exactness check for q = b / a without touching exact rational arithmetic.
internal fun isExactDoubleDivision(b: Double, a: Double, q: Double): Boolean {
    if (b == 0.0) return q == 0.0
    if (!q.isFinite() || !a.isFinite() || !b.isFinite()) return false
    if (isPowerOfTwo(a)) return q * a == b
    val absQ = abs(q)
    val absA = abs(a)
    if (absQ < 1e-140 || absQ > 1e140 || absA < 1e-140 || absA > 1e140) return false
    val p = q * a
    if (p != b) return false
    val cq = VELTKAMP_SPLIT * q
    val qHi = cq - (cq - q)
    val qLo = q - qHi
    val ca = VELTKAMP_SPLIT * a
    val aHi = ca - (ca - a)
    val aLo = a - aHi
    val err = ((qHi * aHi - p) + qHi * aLo + qLo * aHi) + qLo * aLo
    return err == 0.0
}

// The binary64 value of [exact], or null when rounding would change it.
internal fun exactBinary64OrNull(exact: BigFraction): Double? {
    val rounded = exact.toDouble()
    return if (BigFraction.ofDouble(rounded) == exact) MatrixColumns.normalizeZero(rounded) else null
}

private fun complementRow(row: MatrixRow): MatrixRow {
    val relation = when {
        row.excluded -> LinearOp.EQ
        row.hasLower && row.hasUpper -> LinearOp.NE
        row.hasUpper -> LinearOp.GE
        else -> LinearOp.LE
    }
    val fromUpper = relation == LinearOp.GE
    val strict = if (fromUpper) !row.upperStrict else !row.lowerStrict
    return when (row) {
        is MatrixRow.LongRow -> MatrixRow.ofRelation(
            row.refs, row.coeffs, relation, if (fromUpper) row.upper else row.lower, strict,
            lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        is MatrixRow.WideRow -> MatrixRow.ofRelation(
            row.refs, row.coeffs, relation, if (fromUpper) row.upper else row.lower, strict,
            lowerDivisor = row.lowerDivisor, upperDivisor = row.upperDivisor,
        )
        is MatrixRow.DoubleRow -> MatrixRow.ofRelation(
            row.refs, row.coeffs, relation, if (fromUpper) row.upper else row.lower, strict,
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

// The value an integral row substitutes for a term, or null while the term stays. A real column counts only when
// its fixed value is an integer in the range where binary64 holds every integer.
private fun fixedIntegerOrNull(ref: Int, columns: MatrixColumns): Long? {
    if (Term.isBool(ref)) return columns.boolValueOrNull(Lit.variable(Term.lit(ref)))?.let { if (it) 1L else 0L }
    if (Term.isInt(ref)) {
        val v = Term.intVar(ref)
        return if (columns.isIntFixed(v)) columns.intFixedValue(v) else null
    }
    val r = Term.realVar(ref)
    if (!columns.isRealFixed(r)) return null
    val value = columns.realLower(r)
    return if (value == floor(value) && abs(value) <= SAFE_INT_DOUBLE_LIMIT) value.toLong() else null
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
        val fixedVal = fixedIntegerOrNull(ref, columns)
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
        val fixedVal = fixedIntegerOrNull(ref, columns)
        if (fixedVal == null) {
            keepRefs[keepCoeffs.size] = ref
            keepCoeffs.add(c)
        } else if (fixedVal != 0L) {
            shift += c * bigIntOf(fixedVal)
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

private fun fixedDoubleOrNull(ref: Int, columns: MatrixColumns): Double? = when {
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

// Pure binary64 substitution for tolerance-relaxed rows: preserves row equilibration and relative
// activity slack, evaluates all-fixed rows against pre-substitution slack, and never uses BigFraction.
@Suppress("CyclomaticComplexMethod", "ReturnCount")
private fun substituteRelaxedRow(
    base: MatrixRow,
    nextActivator: Int,
    activatorChanged: Boolean,
    columns: MatrixColumns,
): MatrixRow {
    val n = base.size
    if (n == 0) {
        return if (!activatorChanged) base else base.withRefs(base.refs, nextActivator)
    }
    val source = base.inDoubles()
    val coeffs = source.coeffs
    val fixed = BooleanArray(n)
    val fixedVals = DoubleArray(n)
    var fixedCount = 0
    var maxAbsAll = 0.0
    var maxAbsRemaining = 0.0
    for (k in 0 until n) {
        val ac = abs(coeffs[k])
        if (!ac.isFinite()) return if (!activatorChanged) base else base.withRefs(base.refs, nextActivator)
        if (ac > maxAbsAll) maxAbsAll = ac
        val v = fixedDoubleOrNull(base.refs[k], columns)
        if (v != null && v.isFinite()) {
            fixed[k] = true
            fixedVals[k] = v
            fixedCount++
        } else if (ac > maxAbsRemaining) {
            maxAbsRemaining = ac
        }
    }
    if (fixedCount == 0) {
        return if (!activatorChanged) base else base.withRefs(base.refs, nextActivator)
    }

    // All terms fixed: evaluate against the original row's full equilibration and activity slack.
    if (fixedCount == n && !base.excluded) {
        val gamma = (n + 2).toDouble() * HIGHAM_U
        if (gamma < 0.01 && source.lowerDivisor.isFinite() && source.lowerDivisor > 0.0 &&
            source.upperDivisor.isFinite() && source.upperDivisor > 0.0
        ) {
            var act = 0.0
            var actMag = 0.0
            var allExactIntTerms = base !is MatrixRow.DoubleRow &&
                source.lowerDivisor == 1.0 && source.upperDivisor == 1.0
            for (k in 0 until n) {
                val c = coeffs[k]
                val v = fixedVals[k]
                if (allExactIntTerms && (
                        abs(c) > SAFE_INT_DOUBLE_LIMIT ||
                            abs(v) > SAFE_INT_DOUBLE_LIMIT ||
                            floor(v) != v
                        )
                ) {
                    allExactIntTerms = false
                }
                val prod = c * v
                act += prod
                actMag += abs(prod)
            }
            if (act.isFinite() && actMag.isFinite()) {
                val exactIntSum = allExactIntTerms && actMag <= SAFE_INT_DOUBLE_LIMIT
                val err = if (exactIntSum) 0.0 else gamma * actMag + RELAXED_ROUNDING_ERROR_FLOOR
                val equilScale = maxOf(1.0, 2.0 * maxAbsAll)
                val absTol = columns.absTolerance
                val relTol = columns.relTolerance
                val effLowerScale = maxOf(source.lowerDivisor, equilScale)
                val effUpperScale = maxOf(source.upperDivisor, equilScale)
                val lo = source.lower
                val hi = source.upper
                val lowerSlack = if (!base.hasLower || base.lowerStrict) 0.0 else {
                    maxOf(absTol * effLowerScale, relTol * maxOf(abs(lo), actMag))
                }
                val upperSlack = if (!base.hasUpper || base.upperStrict) 0.0 else {
                    maxOf(absTol * effUpperScale, relTol * maxOf(abs(hi), actMag))
                }
                val lowerViolated = base.hasLower && (
                    if (base.lowerStrict) act + err <= lo else act + err < lo - lowerSlack
                    )
                val upperViolated = base.hasUpper && (
                    if (base.upperStrict) act - err >= hi else act - err > hi + upperSlack
                    )
                if (lowerViolated || upperViolated) {
                    return MatrixRow.ofDouble(
                        refs = IntArray(0), coeffs = DoubleArray(0),
                        lower = 1.0, upper = -1.0, activator = nextActivator,
                    )
                }
                if (nextActivator == LinearRow.ALWAYS) {
                    val strictLowerHolds = !base.hasLower || !base.lowerStrict || act - err > lo
                    val strictUpperHolds = !base.hasUpper || !base.upperStrict || act + err < hi
                    if (strictLowerHolds && strictUpperHolds) {
                        return MatrixRow.ofDouble(
                            refs = IntArray(0), coeffs = DoubleArray(0),
                            lower = Double.NEGATIVE_INFINITY, upper = Double.POSITIVE_INFINITY,
                        )
                    }
                    return if (!activatorChanged) base else base.withRefs(base.refs, nextActivator)
                }
                val nominalLowerHolds = !base.hasLower || (
                    if (base.lowerStrict) act - err > lo else act - err >= lo
                    )
                val nominalUpperHolds = !base.hasUpper || (
                    if (base.upperStrict) act + err < hi else act + err <= hi
                    )
                if (nominalLowerHolds && nominalUpperHolds) {
                    return MatrixRow.ofDouble(
                        refs = IntArray(0), coeffs = DoubleArray(0),
                        lower = Double.NEGATIVE_INFINITY, upper = Double.POSITIVE_INFINITY,
                        activator = nextActivator,
                    )
                }
                return if (!activatorChanged) base else base.withRefs(base.refs, nextActivator)
            }
        }
    }

    // Partial substitution: keep any fixed term whose removal would shrink row equilibration or
    // relative activity slack, or whose cumulative binary64 shift error exceeds a small share of absTolerance.
    val scaleFloor = maxOf(NO_SCALING_MAX_MAGNITUDE, maxAbsRemaining)
    val relZero = columns.relTolerance == 0.0
    val shiftErrBudget = columns.absTolerance * RELAXED_SUBSTITUTION_ERROR_FRACTION
    var shiftMag = maxOf(
        if (base.hasLower || base.excluded) abs(source.lower) else 0.0,
        if (base.hasUpper) abs(source.upper) else 0.0,
    )
    if (!shiftMag.isFinite()) shiftMag = Double.POSITIVE_INFINITY
    val canSub = BooleanArray(n)
    var subCount = 0
    for (k in 0 until n) {
        if (!fixed[k]) continue
        val v = fixedVals[k]
        if (v != 0.0 && !relZero) continue
        val ac = abs(coeffs[k])
        if (ac > scaleFloor) continue
        if (base is MatrixRow.DoubleRow && v != 0.0) {
            val prod = coeffs[k] * v
            val nextMag = shiftMag + abs(prod)
            val nextGamma = (subCount + 3).toDouble() * HIGHAM_U
            if (!prod.isFinite() || !nextMag.isFinite() || nextGamma >= 0.01 ||
                nextGamma * nextMag > shiftErrBudget
            ) {
                continue
            }
            shiftMag = nextMag
        } else if (base !is MatrixRow.DoubleRow && !isTermSubstitutable(base, k, columns)) {
            continue
        }
        canSub[k] = true
        subCount++
    }
    if (subCount == 0) {
        return if (!activatorChanged) base else base.withRefs(base.refs, nextActivator)
    }
    if (subCount == fixedCount) {
        return when (base) {
            is MatrixRow.LongRow -> substituteLongRow(base, nextActivator, columns)
            is MatrixRow.WideRow -> substituteWideRow(base, nextActivator, columns)
            is MatrixRow.DoubleRow -> substituteDoubleRow(base, nextActivator, columns)
        }
    }
    return substituteSelectedTerms(base, canSub, nextActivator, columns)
}

private fun substituteSelectedTerms(
    base: MatrixRow,
    canSub: BooleanArray,
    nextActivator: Int,
    columns: MatrixColumns,
): MatrixRow = when (base) {
    is MatrixRow.LongRow -> {
        var shift = 0L
        var overflowed = false
        val keepRefs = IntArray(base.size)
        val keepCoeffs = LongArray(base.size)
        var kept = 0
        for (k in 0 until base.size) {
            val ref = base.refs[k]
            val c = base.coeffs[k]
            val fixedVal = if (canSub[k]) fixedIntegerOrNull(ref, columns) else null
            if (fixedVal == null) {
                keepRefs[kept] = ref
                keepCoeffs[kept] = c
                kept++
            } else if (fixedVal != 0L) {
                val prod = mulExactOrNull(c, fixedVal)
                val next = prod?.let { addExactOrNull(shift, it) }
                if (next == null) {
                    overflowed = true
                    break
                }
                shift = next
            }
        }
        val nextLo = if (!overflowed && (base.hasLower || base.excluded)) subExactOrNull(base.lower, shift) else 0L
        val nextHi = if (!overflowed && base.hasUpper) subExactOrNull(base.upper, shift) else 0L
        if (overflowed || ((base.hasLower || base.excluded) && nextLo == null) || (base.hasUpper && nextHi == null)) {
            substituteSelectedTerms(base.toWide(), canSub, nextActivator, columns)
        } else {
            MatrixRow.ofLong(
                refs = keepRefs.copyOf(kept), coeffs = keepCoeffs.copyOf(kept),
                hasLower = base.hasLower, lower = nextLo ?: 0L,
                hasUpper = base.hasUpper, upper = nextHi ?: 0L,
                lowerStrict = base.lowerStrict, upperStrict = base.upperStrict,
                excluded = base.excluded, activator = nextActivator,
                lowerDivisor = base.lowerDivisor, upperDivisor = base.upperDivisor,
            )
        }
    }
    is MatrixRow.WideRow -> {
        var shift = BIG_ZERO
        val keepRefs = IntArray(base.size)
        val keepCoeffs = ArrayList<BigInt>(base.size)
        for (k in 0 until base.size) {
            val ref = base.refs[k]
            val c = base.coeffs[k]
            val fixedVal = if (canSub[k]) fixedIntegerOrNull(ref, columns) else null
            if (fixedVal == null) {
                keepRefs[keepCoeffs.size] = ref
                keepCoeffs.add(c)
            } else if (fixedVal != 0L) {
                shift += c * bigIntOf(fixedVal)
            }
        }
        MatrixRow.ofWide(
            refs = keepRefs.copyOf(keepCoeffs.size), coeffs = keepCoeffs.toTypedArray(),
            lower = base.lower?.let { it - shift }, upper = base.upper?.let { it - shift },
            lowerStrict = base.lowerStrict, upperStrict = base.upperStrict,
            excluded = base.excluded, activator = nextActivator,
            lowerDivisor = base.lowerDivisor, upperDivisor = base.upperDivisor,
        )
    }
    is MatrixRow.DoubleRow -> {
        var lower = base.lower
        var upper = base.upper
        val keepRefs = IntArray(base.size)
        val keepCoeffs = DoubleArray(base.size)
        var kept = 0
        for (k in 0 until base.size) {
            val ref = base.refs[k]
            val c = base.coeffs[k]
            val v = if (canSub[k]) fixedDoubleOrNull(ref, columns) else null
            if (v == null) {
                keepRefs[kept] = ref
                keepCoeffs[kept] = c
                kept++
            } else if (v != 0.0) {
                val prod = c * v
                if (base.hasLower || base.excluded) lower = MatrixColumns.normalizeZero(lower - prod)
                if (base.hasUpper) upper = MatrixColumns.normalizeZero(upper - prod)
            }
        }
        MatrixRow.ofDouble(
            refs = keepRefs.copyOf(kept), coeffs = keepCoeffs.copyOf(kept),
            lower = lower, upper = upper,
            lowerStrict = base.lowerStrict, upperStrict = base.upperStrict,
            excluded = base.excluded, activator = nextActivator,
        )
    }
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
        if (!columns.semantics.relaxesRows(row.realCount)) {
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
    return BigFraction.ofDouble(bound)?.let { exactBinary64OrNull(it - shift) }
}

private fun foldZeroVar(
    row: MatrixRow,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val ok = satisfies(row, atOne = false, columns)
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
    val holdsExact = satisfiesExactly(row, atOne = false)
    // Reified rows with false activator hold their exact complement; true activator holds within source slack.
    return when {
        !columns.semantics.relaxesRows(row.realCount) || holdsExact ->
            pinFolded(activator, holdsExact, columns, journal)
        !satisfies(row, atOne = false, columns) -> pinFolded(activator, false, columns, journal)
        else -> RowFoldResult.Retain(row)
    }
}

private fun pinFolded(
    boolVar: Int,
    value: Boolean,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val changed = columns.pinBool(boolVar, value, journal)
    columns.markInitialBoolPinConsumed(boolVar, journal)
    return RowFoldResult.Tombstone(changedBool = if (changed) boolVar else -1)
}

// Whether the row holds without tolerance when its single variable is one, or when every variable is zero.
private fun satisfiesExactly(row: MatrixRow, atOne: Boolean): Boolean {
    val lowerOrder: Int
    val upperOrder: Int
    when (row) {
        is MatrixRow.LongRow -> {
            val value = if (atOne) row.coeffs[0] else 0L
            lowerOrder = value.compareTo(row.lower)
            upperOrder = value.compareTo(row.upper)
        }
        is MatrixRow.WideRow -> {
            val value = if (atOne) row.coeffs[0] else BIG_ZERO
            lowerOrder = row.lower?.let { value.compareTo(it) } ?: 1
            upperOrder = row.upper?.let { value.compareTo(it) } ?: -1
        }
        is MatrixRow.DoubleRow -> {
            val value = if (atOne) row.coeffs[0] else 0.0
            lowerOrder = value.compareTo(MatrixColumns.normalizeZero(row.lower))
            upperOrder = value.compareTo(MatrixColumns.normalizeZero(row.upper))
        }
    }
    if (row.excluded) return lowerOrder != 0
    if (row.hasLower && (lowerOrder < 0 || (row.lowerStrict && lowerOrder == 0))) return false
    return !row.hasUpper || (upperOrder <= 0 && !(row.upperStrict && upperOrder == 0))
}

// `satisfiesExactly` within the source tolerance of each side, measured on the scale of the source row.
private fun satisfies(row: MatrixRow, atOne: Boolean, columns: MatrixColumns): Boolean {
    if (row.excluded || !columns.semantics.relaxesRows(row.realCount)) return satisfiesExactly(row, atOne)
    val source = row.inDoubles()
    val coeff = if (row.size == 1) abs(source.coeffs[0]) else 0.0
    val equilScale = if (row.size == 1 && coeff.isFinite()) maxOf(1.0, 2.0 * coeff) else 1.0
    val value = if (atOne) source.coeffs[0] else 0.0
    if (row.hasLower) {
        val side = source.lower / source.lowerDivisor
        val scaled = value / source.lowerDivisor
        val absSlack = columns.absTolerance * maxOf(1.0, equilScale / source.lowerDivisor)
        val slack = if (row.lowerStrict) 0.0 else maxOf(absSlack, columns.rowSlack(side, abs(scaled)))
        if (scaled < side - slack || (row.lowerStrict && scaled <= side)) return false
    }
    if (row.hasUpper) {
        val side = source.upper / source.upperDivisor
        val scaled = value / source.upperDivisor
        val absSlack = columns.absTolerance * maxOf(1.0, equilScale / source.upperDivisor)
        val slack = if (row.upperStrict) 0.0 else maxOf(absSlack, columns.rowSlack(side, abs(scaled)))
        if (scaled > side + slack || (row.upperStrict && scaled >= side)) return false
    }
    return true
}

private fun foldSingleBool(
    row: MatrixRow,
    boolVar: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val holds0 = satisfies(row, atOne = false, columns)
    val holds1 = satisfies(row, atOne = true, columns)
    return when {
        !holds0 && !holds1 -> {
            journal?.recordMatrixInfeasible()
            columns.markInfeasible()
            RowFoldResult.Tombstone()
        }
        holds0 && holds1 -> RowFoldResult.Tombstone()
        else -> pinFolded(boolVar, holds1, columns, journal)
    }
}

private fun foldSingleInt(
    row: MatrixRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult = when (row) {
    is MatrixRow.LongRow -> foldSingleIntLong(row, v, columns, journal)
    is MatrixRow.WideRow -> if (columns.semantics.relaxesRows(0)) {
        foldSingleIntWideNumerical(row, v, columns, journal)
    } else {
        foldSingleIntExact(row, v, columns, journal)
    }
    is MatrixRow.DoubleRow -> foldSingleIntDouble(row, v, columns, journal)
}

private fun foldSingleIntWideNumerical(
    row: MatrixRow.WideRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (row.excluded || row.lowerStrict || row.upperStrict) return RowFoldResult.Retain(row)
    val dL = row.lowerDivisor.toDouble()
    val dU = row.upperDivisor.toDouble()
    if (!dL.isFinite() || dL <= 0.0 || !dU.isFinite() || dU <= 0.0) return RowFoldResult.Retain(row)
    val a = row.coeffs[0].toDouble()
    val lo = row.lower?.toDouble()?.div(dL) ?: Double.NEGATIVE_INFINITY
    val hi = row.upper?.toDouble()?.div(dU) ?: Double.POSITIVE_INFINITY
    return foldSingleIntFloatNumerical(
        row = row, v = v, aLower = a / dL, aUpper = a / dU, lower = lo, upper = hi,
        lowerStrict = false, upperStrict = false, columns = columns, journal = journal,
    )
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
        return foldExcludedInt(row, v, row.lower / a, columns, journal)
    }
    val absA = abs(a.toDouble())
    val equilSlackAdmitsInt = columns.semantics.relaxesRows(0) && (
        row.lowerDivisor > BIG_ONE || row.upperDivisor > BIG_ONE ||
            columns.relTolerance > 0.0 ||
            (absA > NO_SCALING_MAX_MAGNITUDE && columns.absTolerance * (2.0 * absA) >= 0.5)
        )
    if (equilSlackAdmitsInt) {
        val dL = row.lowerDivisor.toDouble()
        val dU = row.upperDivisor.toDouble()
        if (!dL.isFinite() || dL <= 0.0 || !dU.isFinite() || dU <= 0.0) return RowFoldResult.Retain(row)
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
            addExactOrNull(row.lower, 1L) ?: return foldSingleIntExact(row.toWide(), v, columns, journal)
        } else {
            row.lower
        }
        if (a > 0L) {
            newLo = ceilDivOrNull(rhs, a) ?: return foldSingleIntExact(row.toWide(), v, columns, journal)
        } else {
            newHi = floorDivOrNull(rhs, a) ?: return foldSingleIntExact(row.toWide(), v, columns, journal)
        }
    }
    if (row.hasUpper) {
        val rhs = if (row.upperStrict) {
            subExactOrNull(row.upper, 1L) ?: return foldSingleIntExact(row.toWide(), v, columns, journal)
        } else {
            row.upper
        }
        if (a > 0L) {
            val cand = floorDivOrNull(rhs, a) ?: return foldSingleIntExact(row.toWide(), v, columns, journal)
            newHi = if (newHi == null) cand else minOf(newHi, cand)
        } else {
            val cand = ceilDivOrNull(rhs, a) ?: return foldSingleIntExact(row.toWide(), v, columns, journal)
            newLo = if (newLo == null) cand else maxOf(newLo, cand)
        }
    }
    var changed = false
    if (newLo != null && columns.tightenIntLower(v, newLo, journal)) changed = true
    if (!columns.infeasible && newHi != null && columns.tightenIntUpper(v, newHi, journal)) changed = true
    return RowFoldResult.Tombstone(changedInt = if (changed) v else -1)
}

private fun foldSingleIntExact(
    row: MatrixRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    val inverse = row.exactCoeff(0)?.reciprocal() ?: return RowFoldResult.Retain(row)
    val lower = row.exactLower()
    val upper = row.exactUpper()
    if (row.excluded) {
        val point = lower?.let { it * inverse } ?: return RowFoldResult.Retain(row)
        if (!point.isInteger) return RowFoldResult.Tombstone()
        return foldExcludedInt(row, v, point.floorInteger(), columns, journal)
    }
    var derivedLo: BigInt? = null
    var derivedHi: BigInt? = null
    if (lower != null) {
        val ratio = lower * inverse
        if (inverse.signum() > 0) {
            derivedLo = exactIntLower(ratio, row.lowerStrict)
        } else {
            derivedHi = exactIntUpper(ratio, row.lowerStrict)
        }
    }
    if (upper != null) {
        val ratio = upper * inverse
        if (inverse.signum() > 0) {
            val cand = exactIntUpper(ratio, row.upperStrict)
            derivedHi = if (derivedHi == null || cand < derivedHi) cand else derivedHi
        } else {
            val cand = exactIntLower(ratio, row.upperStrict)
            derivedLo = if (derivedLo == null || cand > derivedLo) cand else derivedLo
        }
    }
    return foldDerivedInt(row, v, derivedLo, derivedHi, columns, journal)
}

private fun foldExcludedInt(
    row: MatrixRow,
    v: Int,
    point: Long,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult = when (columns.excludeIntValue(v, point, journal)) {
    IntExcludeResult.ALREADY_EXCLUDED -> RowFoldResult.Tombstone()
    IntExcludeResult.EXCLUDED, IntExcludeResult.INFEASIBLE -> RowFoldResult.Tombstone(changedInt = v)
    IntExcludeResult.RETAIN_OPEN_INTERIOR -> RowFoldResult.Retain(row)
}

private fun foldExcludedInt(
    row: MatrixRow,
    v: Int,
    point: BigInt,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (point.fitsLong()) return foldExcludedInt(row, v, point.toLongExact(), columns, journal)
    val outOfBounds = if (point.signum() > 0) columns.hasIntUpper(v) else columns.hasIntLower(v)
    return if (outOfBounds) RowFoldResult.Tombstone() else RowFoldResult.Retain(row)
}

// Moves the exact bounds a row derives for `v` into the column. The row stays when a bound beyond Long meets an
// open side, which the column cannot store.
private fun foldDerivedInt(
    row: MatrixRow,
    v: Int,
    derivedLo: BigInt?,
    derivedHi: BigInt?,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    fun infeasible(): RowFoldResult {
        journal?.recordMatrixInfeasible()
        columns.markInfeasible()
        return RowFoldResult.Tombstone(changedInt = v)
    }
    if (derivedLo != null && derivedHi != null && derivedLo > derivedHi) return infeasible()
    var changed = false
    var retain = false
    if (derivedLo != null) {
        when {
            derivedLo.fitsLong() -> changed = columns.tightenIntLower(v, derivedLo.toLongExact(), journal)
            derivedLo.signum() < 0 -> retain = !columns.hasIntLower(v)
            columns.hasIntUpper(v) -> return infeasible()
            else -> retain = true
        }
    }
    if (derivedHi != null && !columns.infeasible) {
        when {
            derivedHi.fitsLong() -> if (columns.tightenIntUpper(v, derivedHi.toLongExact(), journal)) changed = true
            derivedHi.signum() > 0 -> if (!columns.hasIntUpper(v)) retain = true
            columns.hasIntLower(v) -> return infeasible()
            else -> retain = true
        }
    }
    val ch = if (changed) v else -1
    return if (retain && !columns.infeasible) {
        RowFoldResult.Retain(row, changedInt = ch)
    } else {
        RowFoldResult.Tombstone(changedInt = ch)
    }
}

private fun foldSingleIntDouble(
    row: MatrixRow.DoubleRow,
    v: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (columns.semantics.relaxesRows(0)) {
        if (row.excluded || row.lowerStrict || row.upperStrict) return RowFoldResult.Retain(row)
        val a = row.coeffs[0]
        return foldSingleIntFloatNumerical(
            row = row, v = v, aLower = a, aUpper = a, lower = row.lower, upper = row.upper,
            lowerStrict = false, upperStrict = false, columns = columns, journal = journal,
        )
    }
    return foldSingleIntExact(row, v, columns, journal)
}

private fun exactIntLower(ratio: BigFraction, strict: Boolean): BigInt {
    val q = ratio.ceilInteger()
    return if (strict && ratio.isInteger) q + BIG_ONE else q
}

private fun exactIntUpper(ratio: BigFraction, strict: Boolean): BigInt {
    val q = ratio.floorInteger()
    return if (strict && ratio.isInteger) q - BIG_ONE else q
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
    if (row.hasLower && (!lower.isFinite() || !aLower.isFinite() || aLower == 0.0)) return RowFoldResult.Retain(row)
    if (row.hasUpper && (!upper.isFinite() || !aUpper.isFinite() || aUpper == 0.0)) return RowFoldResult.Retain(row)
    var changed = false
    var allFolded = true

    // Bounds `v` by `widened / a`, rounded so that no admitted value is lost.
    // Tombstones only when every integer within the resulting column bound satisfies the original side.
    fun foldSide(origSide: Double, widened: Double, a: Double, below: Boolean) {
        val raw = widened / a
        val exact = isExactDoubleDivision(widened, a, raw)
        val unwidened = origSide / a
        if (below) {
            val cand = if (exact) raw else raw.nextDown()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                val bound = ceil(cand).toLong()
                if (columns.tightenIntLower(v, bound, journal)) changed = true
                if (!columns.infeasible &&
                    !endpointSatisfiesRowSide(row, bound, origSide, a, below = true, columns)
                ) {
                    allFolded = false
                }
            } else {
                val redundant = cand < -SAFE_INT_DOUBLE_LIMIT && columns.hasIntLower(v) && (
                    unwidened == Double.NEGATIVE_INFINITY || (
                        unwidened.isFinite() &&
                            columns.intLower(v).toDouble().nextDown() >=
                            unwidened + 4.0 * HIGHAM_U * abs(unwidened)
                        )
                    )
                if (!redundant) allFolded = false
            }
        } else {
            val cand = if (exact) raw else raw.nextUp()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                val bound = floor(cand).toLong()
                if (columns.tightenIntUpper(v, bound, journal)) changed = true
                if (!columns.infeasible &&
                    !endpointSatisfiesRowSide(row, bound, origSide, a, below = false, columns)
                ) {
                    allFolded = false
                }
            } else {
                val redundant = cand > SAFE_INT_DOUBLE_LIMIT && columns.hasIntUpper(v) && (
                    unwidened == Double.POSITIVE_INFINITY || (
                        unwidened.isFinite() &&
                            columns.intUpper(v).toDouble().nextUp() <=
                            unwidened - 4.0 * HIGHAM_U * abs(unwidened)
                        )
                    )
                if (!redundant) allFolded = false
            }
        }
    }
    if (row.hasLower) {
        foldSide(lower, -widenUpperBoundFloat(-lower, aLower, columns), aLower, below = aLower > 0.0)
    }
    if (!columns.infeasible && row.hasUpper) {
        foldSide(upper, widenUpperBoundFloat(upper, aUpper, columns), aUpper, below = aUpper < 0.0)
    }
    val ch = if (changed) v else -1
    return if (allFolded || columns.infeasible) {
        RowFoldResult.Tombstone(changedInt = ch)
    } else {
        RowFoldResult.Retain(row, changedInt = ch)
    }
}

private fun endpointSatisfiesRowSide(
    row: MatrixRow,
    bound: Long,
    origSide: Double,
    a: Double,
    below: Boolean,
    columns: MatrixColumns,
): Boolean {
    val x = bound.toDouble()
    val prod = a * x
    if (!prod.isFinite()) return false
    val isUpperOnRow = below == (a < 0.0)
    val violation = if (isUpperOnRow) prod - origSide else origSide - prod
    if (row is MatrixRow.DoubleRow && violation <= 0.0 && (x == 0.0 || isExactDoubleDivision(prod, a, x))) {
        return true
    }
    // Tombstoning requires a guaranteed lower bound on source slack, not the 2*|a| equilibration upper bound.
    // Power-of-two equilibration keeps 2^-p >= 1 for |a| >= 1 and >= |a|/2 below 1.
    val relaxes = columns.semantics.relaxesRows(0)
    val absScale = if (abs(a) >= 1.0) 1.0 else 0.5 * abs(a)
    val relScale = maxOf(if (origSide.isFinite()) abs(origSide) else 0.0, abs(prod))
    val slack = if (relaxes) maxOf(columns.absTolerance * absScale, columns.relTolerance * relScale) else 0.0
    val errOps = if (row is MatrixRow.DoubleRow) 2.0 else 4.0
    val err = errOps * HIGHAM_U * maxOf(abs(prod), abs(origSide))
    return violation + err <= slack
}

private fun widenUpperBoundFloat(upper: Double, coeff: Double, columns: MatrixColumns): Double {
    val absTol = columns.absTolerance * maxOf(1.0, 2.0 * abs(coeff))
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

private fun foldSingleReal(
    row: MatrixRow,
    r: Int,
    columns: MatrixColumns,
    journal: MatrixUndoJournal?,
): RowFoldResult {
    if (row.excluded || row.lowerStrict || row.upperStrict) return RowFoldResult.Retain(row)
    // A row reads the absolute tolerance on its equilibrated scale and a declaration reads it unscaled. A bound
    // standing in for the row could therefore admit a value that the source check of the row refuses.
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
    val a = row.exactCoeff(0) ?: return RowFoldResult.Retain(row)
    val positiveCoeff = a.signum() > 0
    val lower = row.exactLower()
    val upper = row.exactUpper()
    val lowerQuotient = lower?.let { exactBinary64OrNull(it * a.reciprocal()) }
    val upperQuotient = upper?.let { exactBinary64OrNull(it * a.reciprocal()) }
    val foldedLower = lower == null || lowerQuotient != null
    val foldedUpper = upper == null || upperQuotient != null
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
    if (lower == null || upper == null || (!foldedLower && !foldedUpper)) {
        return RowFoldResult.Retain(row, changedReal = ch)
    }
    // One side of a two-sided exact real row folded into column bounds; retain only the remaining non-dyadic side.
    val remaining = row.withoutSide(dropLower = foldedLower)
    return RowFoldResult.Retain(remaining, changedReal = ch)
}
