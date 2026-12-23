package com.eignex.klause.presolve

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.forEachEqualTermGroup
import com.eignex.klause.ir.termOrderKey
import com.eignex.klause.util.VELTKAMP_SPLIT
import com.eignex.klause.util.ceilDivOrNull
import com.eignex.klause.util.floorDivOrNull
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

    abstract val hasLower: Boolean
    abstract val hasUpper: Boolean
    open val lowerDivisor: BigInt get() = BIG_ONE
    open val upperDivisor: BigInt get() = BIG_ONE

    fun ref(k: Int): Int = refs[k]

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
    }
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
        !columns.relaxesRows || holdsExact -> pinFolded(activator, holdsExact, columns, journal)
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
    if (row.excluded || !columns.relaxesRows) return satisfiesExactly(row, atOne)
    val value: Double
    val lower: Double
    val upper: Double
    when (row) {
        is MatrixRow.LongRow -> {
            value = if (atOne) row.coeffs[0].toDouble() else 0.0
            lower = row.lower.toDouble()
            upper = row.upper.toDouble()
        }
        is MatrixRow.WideRow -> {
            value = if (atOne) row.coeffs[0].toDouble() else 0.0
            lower = row.lower?.toDouble() ?: 0.0
            upper = row.upper?.toDouble() ?: 0.0
        }
        is MatrixRow.DoubleRow -> {
            value = if (atOne) row.coeffs[0] else 0.0
            lower = row.lower
            upper = row.upper
        }
    }
    if (row.hasLower) {
        val divisor = row.lowerDivisor.toDouble()
        val side = lower / divisor
        val scaled = value / divisor
        val slack = if (row.lowerStrict) 0.0 else columns.rowSlack(side, abs(scaled))
        if (scaled < side - slack || (row.lowerStrict && scaled <= side)) return false
    }
    if (row.hasUpper) {
        val divisor = row.upperDivisor.toDouble()
        val side = upper / divisor
        val scaled = value / divisor
        val slack = if (row.upperStrict) 0.0 else columns.rowSlack(side, abs(scaled))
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
        return foldExcludedInt(row, v, row.lower / a, columns, journal)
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
            newLo = ceilDivOrNull(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        } else {
            newHi = floorDivOrNull(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        }
    }
    if (row.hasUpper) {
        val rhs = if (row.upperStrict) {
            subExactOrNull(row.upper, 1L) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
        } else {
            row.upper
        }
        if (a > 0L) {
            val cand = floorDivOrNull(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
            newHi = if (newHi == null) cand else minOf(newHi, cand)
        } else {
            val cand = ceilDivOrNull(rhs, a) ?: return foldSingleIntWide(row.toWide(), v, columns, journal)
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
        return foldExcludedInt(row, v, point / a, columns, journal)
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
        if (!q.isInteger) return RowFoldResult.Tombstone()
        return foldExcludedInt(row, v, q.floorInteger(), columns, journal)
    }
    var derivedLo: BigInt? = null
    var derivedHi: BigInt? = null
    if (row.hasLower) {
        val exactLo = BigFraction.ofDouble(row.lower) ?: return RowFoldResult.Retain(row)
        val ratio = exactLo * exactA.reciprocal()
        if (exactA.signum() > 0) {
            derivedLo = exactIntLower(ratio, row.lowerStrict)
        } else {
            derivedHi = exactIntUpper(ratio, row.lowerStrict)
        }
    }
    if (row.hasUpper) {
        val exactHi = BigFraction.ofDouble(row.upper) ?: return RowFoldResult.Retain(row)
        val ratio = exactHi * exactA.reciprocal()
        if (exactA.signum() > 0) {
            val cand = exactIntUpper(ratio, row.upperStrict)
            derivedHi = if (derivedHi == null || cand < derivedHi) cand else derivedHi
        } else {
            val cand = exactIntLower(ratio, row.upperStrict)
            derivedLo = if (derivedLo == null || cand > derivedLo) cand else derivedLo
        }
    }
    return foldDerivedInt(row, v, derivedLo, derivedHi, columns, journal)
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
    if (lower.isFinite() && (!aLower.isFinite() || aLower == 0.0)) return RowFoldResult.Retain(row)
    if (upper.isFinite() && (!aUpper.isFinite() || aUpper == 0.0)) return RowFoldResult.Retain(row)
    var changed = false
    var allFolded = true

    // Bounds `v` by `side / a`, rounded so that no admitted value is lost.
    fun foldSide(side: Double, a: Double, below: Boolean) {
        val raw = side / a
        val exact = isExactDoubleDivision(side, a, raw)
        if (below) {
            val cand = if (exact) raw else raw.nextDown()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                if (columns.tightenIntLower(v, ceil(cand).toLong(), journal)) changed = true
            } else if (!(cand < -SAFE_INT_DOUBLE_LIMIT && columns.hasIntLower(v))) {
                allFolded = false
            }
        } else {
            val cand = if (exact) raw else raw.nextUp()
            if (cand.isFinite() && abs(cand) <= SAFE_INT_DOUBLE_LIMIT) {
                if (columns.tightenIntUpper(v, floor(cand).toLong(), journal)) changed = true
            } else if (!(cand > SAFE_INT_DOUBLE_LIMIT && columns.hasIntUpper(v))) {
                allFolded = false
            }
        }
    }
    if (lower.isFinite()) foldSide(-widenUpperBoundFloat(-lower, columns), aLower, below = aLower > 0.0)
    if (!columns.infeasible && upper.isFinite()) {
        foldSide(widenUpperBoundFloat(upper, columns), aUpper, below = aUpper < 0.0)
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
    val remaining = row.withoutSide(dropLower = foldedLower).let { it.withRefs(it.refs) }
    return RowFoldResult.Retain(remaining, changedReal = ch)
}
