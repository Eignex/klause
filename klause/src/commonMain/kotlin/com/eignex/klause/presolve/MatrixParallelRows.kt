package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.equalityIsIndivisible
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.hash.splitmix64
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

// Outcome of one MatrixParallelRows reconciliation pass.
internal class ParallelRowsResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// Persistent canonical parallel-row hashing and two-tier non-linear duplicate detector over PresolveMatrix.
// Consumes a MatrixChangeCursor so subsequent rounds process only added, modified, or tombstoned slots.
// Integral discrete rows normalize by GCD with positive leading coefficient; real/floating rows normalize
// by max-abs with positive leading coefficient. Under positive source feasibility tolerance, real/relaxed
// rows stay purely in binary64 arithmetic without touching BigInt/BigFraction and preserve unscaled
// feasibility tolerance envelopes.
internal class MatrixParallelRows {
    private val cursor = MatrixChangeCursor()
    private var needsRebuild = false

    // Discrete integral buckets (all Bool/Int, no Reals).
    private val integralBuckets = HashMap<IntegralKey, IntegralBucket>()

    // Exact-mode integral buckets with Real variables (only populated when !columns.relaxesRows).
    private val exactRealBuckets = HashMap<IntegralKey, ExactRealBucket>()

    // Floating / real max-abs scaled buckets (DoubleRow, plus relaxed real/divisor rows).
    private val doubleBuckets = HashMap<DoubleKey, DoubleBucket>()

    // Exact duplicate index for reified MatrixRow slots (activator != ALWAYS).
    private val reifiedRows = HashMap<ReifiedRowKey, Int>()

    // Two-tier shallowKey -> structuralKey deduplication for non-linear Factor slots (including Clauses).
    private val shallowSingle = MutableLongObjectMap<Int>()
    private val shallowMulti = MutableLongObjectMap<HashMap<StructuralKey, Int>>()

    // Per-slot indexed state for O(1) retraction when a slot is modified or tombstoned.
    private val indexedSlots = MutableIntObjectMap<SlotRecord>()

    fun reset() {
        cursor.reset()
        needsRebuild = false
        clearIndices()
    }

    private fun clearIndices() {
        integralBuckets.clear()
        exactRealBuckets.clear()
        doubleBuckets.clear()
        reifiedRows.clear()
        shallowSingle.clear()
        shallowMulti.clear()
        indexedSlots.clear()
    }

    fun reconcile(
        matrix: PresolveMatrix,
        control: ExecutionControl = ExecutionControl.Never,
    ): ParallelRowsResult {
        if (matrix.infeasible) return ParallelRowsResult(changed = false, infeasible = true, interrupted = false)
        if (control.presolveStopped()) {
            return ParallelRowsResult(changed = false, infeasible = false, interrupted = true)
        }

        val slotLogStart = matrix.changeLog.slotLogSize
        PresolveScan(control).use { scan ->
            if (scan.poll()) {
                return ParallelRowsResult(changed = false, infeasible = false, interrupted = true)
            }
            if (needsRebuild) {
                clearIndices()
                cursor.reset()
                needsRebuild = false
            }

            val firstVisit = !cursor.hasVisitedSlots
            val touchedIntegral = HashSet<IntegralKey>()
            val touchedExactReal = HashSet<IntegralKey>()
            val touchedDouble = HashSet<DoubleKey>()
            val txResult = matrix.runTransaction(scan) {
                val changedSlots = matrix.drainChangedSlotIds(cursor, scan)
                for (slot in changedSlots) {
                    if (scan.poll()) return@runTransaction false
                    if (!firstVisit) {
                        retractSlot(slot, touchedIntegral, touchedExactReal, touchedDouble)
                    }
                    if (!matrix.isLive(slot)) continue
                    val ok = indexLiveSlot(
                        matrix, slot, touchedIntegral, touchedExactReal, touchedDouble, scan,
                    )
                    if (matrix.infeasible) return@runTransaction true
                    if (!ok) return@runTransaction false
                }

                // Reconcile every dirty integral bucket.
                for (key in touchedIntegral) {
                    if (scan.poll()) return@runTransaction false
                    val bucket = integralBuckets[key] ?: continue
                    if (!reconcileIntegralBucket(matrix, key, bucket, scan)) return@runTransaction false
                    if (matrix.infeasible) return@runTransaction true
                    if (bucket.isEmpty()) integralBuckets.remove(key)
                }

                // Reconcile every dirty exact-mode real/mixed integral bucket.
                for (key in touchedExactReal) {
                    if (scan.poll()) return@runTransaction false
                    val bucket = exactRealBuckets[key] ?: continue
                    if (!reconcileExactRealBucket(matrix, key, bucket, scan)) return@runTransaction false
                    if (matrix.infeasible) return@runTransaction true
                    if (bucket.isEmpty()) exactRealBuckets.remove(key)
                }

                // Reconcile every dirty floating max-abs bucket.
                val promotedExactReal = HashSet<IntegralKey>()
                val promotedIntegral = HashSet<IntegralKey>()
                for (key in touchedDouble) {
                    if (scan.poll()) return@runTransaction false
                    val bucket = doubleBuckets[key] ?: continue
                    if (!reconcileDoubleBucket(matrix, key, bucket, promotedExactReal, promotedIntegral, scan)) {
                        return@runTransaction false
                    }
                    if (matrix.infeasible) return@runTransaction true
                    if (bucket.isEmpty()) doubleBuckets.remove(key)
                }

                for (key in promotedExactReal) {
                    if (scan.poll()) return@runTransaction false
                    val bucket = exactRealBuckets[key] ?: continue
                    if (!reconcileExactRealBucket(matrix, key, bucket, scan)) return@runTransaction false
                    if (matrix.infeasible) return@runTransaction true
                    if (bucket.isEmpty()) exactRealBuckets.remove(key)
                }

                for (key in promotedIntegral) {
                    if (scan.poll()) return@runTransaction false
                    val bucket = integralBuckets[key] ?: continue
                    if (!reconcileIntegralBucket(matrix, key, bucket, scan)) return@runTransaction false
                    if (matrix.infeasible) return@runTransaction true
                    if (bucket.isEmpty()) integralBuckets.remove(key)
                }

                !scan.poll()
            }

            if (txResult != true) {
                needsRebuild = true
                return ParallelRowsResult(changed = false, infeasible = false, interrupted = true)
            }
            matrix.syncCursor(cursor)
            val changed = matrix.infeasible || matrix.changeLog.slotLogSize > slotLogStart
            return ParallelRowsResult(changed = changed, infeasible = matrix.infeasible, interrupted = false)
        }
    }

    // --- Slot indexing and retraction ---

    private sealed interface SlotRecord {
        class IntegralRow(val key: IntegralKey, val entry: IntegralEntry) : SlotRecord
        class ExactRealRow(val key: IntegralKey, val entry: ExactRealEntry) : SlotRecord
        class DoubleRowRec(val key: DoubleKey, val entry: DoubleEntry) : SlotRecord
        class ReifiedRec(val key: ReifiedRowKey) : SlotRecord
        class NonLinearRec(
            val factor: Factor,
            val shallowKey: Long,
            val integralOffers: List<Pair<IntegralKey, IntegralEntry>>,
            val exactRealOffers: List<Pair<IntegralKey, ExactRealEntry>>,
            val doubleOffers: List<Pair<DoubleKey, DoubleEntry>>,
        ) : SlotRecord
    }

    private fun retractSlot(
        slot: Int,
        touchedIntegral: MutableSet<IntegralKey>,
        touchedExactReal: MutableSet<IntegralKey>,
        touchedDouble: MutableSet<DoubleKey>,
    ) {
        val record = indexedSlots[slot] ?: return
        indexedSlots.remove(slot)
        when (record) {
            is SlotRecord.IntegralRow -> {
                integralBuckets[record.key]?.let { bucket ->
                    bucket.remove(record.entry)
                    if (bucket.isEmpty()) integralBuckets.remove(record.key) else touchedIntegral.add(record.key)
                }
            }
            is SlotRecord.ExactRealRow -> {
                exactRealBuckets[record.key]?.let { bucket ->
                    bucket.remove(record.entry)
                    if (bucket.isEmpty()) exactRealBuckets.remove(record.key) else touchedExactReal.add(record.key)
                }
            }
            is SlotRecord.DoubleRowRec -> {
                doubleBuckets[record.key]?.let { bucket ->
                    bucket.remove(record.entry)
                    if (bucket.isEmpty()) doubleBuckets.remove(record.key) else touchedDouble.add(record.key)
                }
            }
            is SlotRecord.ReifiedRec -> {
                if (reifiedRows[record.key] == slot) reifiedRows.remove(record.key)
            }
            is SlotRecord.NonLinearRec -> {
                deregisterNonLinearP1(slot, record.factor, record.shallowKey)
                for ((k, e) in record.integralOffers) {
                    integralBuckets[k]?.let { bucket ->
                        bucket.remove(e)
                        if (bucket.isEmpty()) integralBuckets.remove(k) else touchedIntegral.add(k)
                    }
                }
                for ((k, e) in record.exactRealOffers) {
                    exactRealBuckets[k]?.let { bucket ->
                        bucket.remove(e)
                        if (bucket.isEmpty()) exactRealBuckets.remove(k) else touchedExactReal.add(k)
                    }
                }
                for ((k, e) in record.doubleOffers) {
                    doubleBuckets[k]?.let { bucket ->
                        bucket.remove(e)
                        if (bucket.isEmpty()) doubleBuckets.remove(k) else touchedDouble.add(k)
                    }
                }
            }
        }
    }

    // Returns false if cancelled/interrupted.
    private fun indexLiveSlot(
        matrix: PresolveMatrix,
        slot: Int,
        touchedIntegral: MutableSet<IntegralKey>,
        touchedExactReal: MutableSet<IntegralKey>,
        touchedDouble: MutableSet<DoubleKey>,
        scan: PresolveScan,
    ): Boolean {
        val row = matrix.readRow(slot, scan)
        if (row != null) {
            return indexMatrixRow(matrix, slot, row, touchedIntegral, touchedExactReal, touchedDouble, scan)
        }
        val factor = matrix.factorOrNull(slot) ?: return true
        return indexNonLinearFactor(matrix, slot, factor, touchedIntegral, touchedExactReal, touchedDouble, scan)
    }

    private fun indexMatrixRow(
        matrix: PresolveMatrix,
        slot: Int,
        row: MatrixRow,
        touchedIntegral: MutableSet<IntegralKey>,
        touchedExactReal: MutableSet<IntegralKey>,
        touchedDouble: MutableSet<DoubleKey>,
        scan: PresolveScan,
    ): Boolean {
        scan.charge(WORK_WEIGHT * (1L + row.size))
        if (scan.poll()) return false
        if (row.size == 0) return true

        if (!row.isUnconditional) {
            val rKey = ReifiedRowKey.of(row)
            val existing = reifiedRows[rKey]
            if (existing != null && existing != slot && matrix.isLive(existing)) {
                matrix.tombstone(slot, scan)
                return !scan.stopped
            }
            reifiedRows[rKey] = slot
            indexedSlots.put(slot, SlotRecord.ReifiedRec(rKey))
            return true
        }

        val columns = matrix.columns
        val relaxes = columns.relaxesRows

        // Route DoubleRow, or relaxed real/divisor rows, into the max-abs floating bucket.
        if (row is MatrixRow.DoubleRow ||
            (relaxes && (row.hasReals || row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE))
        ) {
            if (row.excluded) return true
            val canonical = canonicalizeDoubleRow(row, slot, droppable = true, columns, scan) ?: return !scan.stopped
            val (key, entry) = canonical
            val bucket = doubleBuckets.getOrPut(key) { DoubleBucket() }
            bucket.entries.add(entry)
            indexedSlots.put(slot, SlotRecord.DoubleRowRec(key, entry))
            if (bucket.entries.size >= 2) touchedDouble.add(key)
            return true
        }

        // Exact-mode integral row containing Real variables.
        if (row.hasReals) {
            if (row.excluded) return true
            val canonical = canonicalizeExactRealRow(row, slot, droppable = true, scan) ?: return !scan.stopped
            val (key, entry) = canonical
            val bucket = exactRealBuckets.getOrPut(key) { ExactRealBucket() }
            bucket.entries.add(entry)
            indexedSlots.put(slot, SlotRecord.ExactRealRow(key, entry))
            if (bucket.entries.size >= 2) touchedExactReal.add(key)
            return true
        }

        // Discrete integral row (Bool/Int only, LongRow or WideRow).
        val canonical = canonicalizeDiscreteIntegralRow(matrix, row, slot, droppable = true, scan)
        if (matrix.infeasible) return true
        if (canonical == null) return !scan.stopped
        val (key, entry) = canonical
        val bucket = integralBuckets.getOrPut(key) { IntegralBucket() }
        bucket.entries.add(entry)
        indexedSlots.put(slot, SlotRecord.IntegralRow(key, entry))
        if (bucket.entries.size >= 2 || entry.excluded) touchedIntegral.add(key)
        return true
    }

    private fun indexNonLinearFactor(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Factor,
        touchedIntegral: MutableSet<IntegralKey>,
        touchedExactReal: MutableSet<IntegralKey>,
        touchedDouble: MutableSet<DoubleKey>,
        scan: PresolveScan,
    ): Boolean {
        val sk = shallowKey(factor, scan)
        if (scan.poll()) return false
        if (!registerNonLinearP1(matrix, slot, factor, sk, scan)) {
            if (scan.stopped) return false
            matrix.tombstone(slot, scan)
            return !scan.stopped
        }

        // Pure Clauses stay out of linear buckets; LinearForm.Disjunction has empty impliedLinearRows.
        var intOffers: MutableList<Pair<IntegralKey, IntegralEntry>>? = null
        var exactOffers: MutableList<Pair<IntegralKey, ExactRealEntry>>? = null
        var dblOffers: MutableList<Pair<DoubleKey, DoubleEntry>>? = null

        if (factor !is Clause) {
            val implied = factor.impliedLinearRows
            if (implied.isNotEmpty()) {
                val droppable = factor.linearForm is LinearForm.Conjunction && implied.size == 1
                val columns = matrix.columns
                for (row in implied) {
                    scan.charge(WORK_WEIGHT)
                    PresolveMatrix.recordRowVisit(scan, 1L)
                    if (scan.poll()) return false
                    if (row.activator != LinearRow.ALWAYS || row.size == 0) continue
                    val mRow = rowFromLinearRowMetered(row, scan) ?: return false
                    if (mRow.size == 0) continue
                    if (mRow is MatrixRow.DoubleRow ||
                        (columns.relaxesRows && (mRow.hasReals || mRow.lowerDivisor != BIG_ONE ||
                            mRow.upperDivisor != BIG_ONE))
                    ) {
                        if (mRow.excluded) continue
                        val canon = canonicalizeDoubleRow(mRow, slot, droppable = false, columns, scan)
                            ?: if (scan.stopped) return false else continue
                        val (k, e) = canon
                        val bucket = doubleBuckets.getOrPut(k) { DoubleBucket() }
                        bucket.entries.add(e)
                        (dblOffers ?: ArrayList<Pair<DoubleKey, DoubleEntry>>(1).also { dblOffers = it }).add(k to e)
                        if (bucket.entries.size >= 2) touchedDouble.add(k)
                    } else if (mRow.hasReals) {
                        if (mRow.excluded) continue
                        val canon = canonicalizeExactRealRow(mRow, slot, droppable = false, scan)
                            ?: if (scan.stopped) return false else continue
                        val (k, e) = canon
                        val bucket = exactRealBuckets.getOrPut(k) { ExactRealBucket() }
                        bucket.entries.add(e)
                        (exactOffers ?: ArrayList<Pair<IntegralKey, ExactRealEntry>>(1).also { exactOffers = it })
                            .add(k to e)
                        if (bucket.entries.size >= 2) touchedExactReal.add(k)
                    } else {
                        val canon = canonicalizeDiscreteIntegralRow(matrix, mRow, slot, droppable = droppable, scan)
                        if (matrix.infeasible) return true
                        if (canon == null) {
                            if (scan.stopped) return false
                            continue
                        }
                        val (k, e) = canon
                        val bucket = integralBuckets.getOrPut(k) { IntegralBucket() }
                        bucket.entries.add(e)
                        (intOffers ?: ArrayList<Pair<IntegralKey, IntegralEntry>>(1).also { intOffers = it })
                            .add(k to e)
                        if (bucket.entries.size >= 2) touchedIntegral.add(k)
                    }
                }
            }
        }

        indexedSlots.put(
            slot,
            SlotRecord.NonLinearRec(
                factor = factor,
                shallowKey = sk,
                integralOffers = intOffers ?: emptyList(),
                exactRealOffers = exactOffers ?: emptyList(),
                doubleOffers = dblOffers ?: emptyList(),
            ),
        )
        return true
    }

    // Metered ingestion of an implied LinearRow from a non-linear Factor so long term scans poll cooperatively.
    private fun rowFromLinearRowMetered(row: LinearRow, scan: PresolveScan): MatrixRow? {
        val n = row.size
        val refs = IntArray(n)
        for (k in 0 until n) {
            scan.charge(WORK_WEIGHT)
            if (scan.poll()) return null
            refs[k] = row.ref(k)
        }
        return when (val constants = row.constants) {
            is IntegerConstants -> {
                val coeffs = LongArray(n)
                for (k in 0 until n) {
                    scan.charge(WORK_WEIGHT)
                    if (scan.poll()) return null
                    coeffs[k] = constants.coeff(k)
                }
                val b = constants.bound
                when (row.relation) {
                    LinearOp.LE -> MatrixRow.ofLong(refs, coeffs, false, 0L, true, b, upperStrict = row.strict)
                    LinearOp.GE -> MatrixRow.ofLong(refs, coeffs, true, b, false, 0L, lowerStrict = row.strict)
                    LinearOp.EQ -> MatrixRow.ofLong(refs, coeffs, true, b, true, b)
                    LinearOp.NE -> MatrixRow.ofLong(refs, coeffs, false, b, false, 0L, excluded = true)
                }
            }
            is IntegralConstants -> {
                val coeffs = Array(n) { k ->
                    scan.charge(WORK_WEIGHT)
                    if (scan.poll()) return null
                    constants.exactCoeff(k)
                }
                val b = constants.exactBound
                when (row.relation) {
                    LinearOp.LE -> MatrixRow.ofWide(refs, coeffs, null, b, upperStrict = row.strict)
                    LinearOp.GE -> MatrixRow.ofWide(refs, coeffs, b, null, lowerStrict = row.strict)
                    LinearOp.EQ -> MatrixRow.ofWide(refs, coeffs, b, b)
                    LinearOp.NE -> MatrixRow.ofWide(refs, coeffs, b, null, excluded = true)
                }
            }
            is RealConstants -> {
                val intSize = constants.intCoefficients.size
                val coeffs = DoubleArray(n) { k ->
                    scan.charge(WORK_WEIGHT)
                    if (scan.poll()) return null
                    if (k < intSize) constants.intCoefficients.at(k) else constants.realCoefficients.at(k - intSize)
                }
                val b = constants.bound
                when (row.relation) {
                    LinearOp.LE -> MatrixRow.ofDouble(
                        refs, coeffs, Double.NEGATIVE_INFINITY, b, upperStrict = row.strict,
                    )
                    LinearOp.GE -> MatrixRow.ofDouble(
                        refs, coeffs, b, Double.POSITIVE_INFINITY, lowerStrict = row.strict,
                    )
                    LinearOp.EQ -> MatrixRow.ofDouble(refs, coeffs, b, b)
                    LinearOp.NE -> MatrixRow.ofDouble(refs, coeffs, b, Double.POSITIVE_INFINITY, excluded = true)
                }
            }
        }
    }

    // --- Two-tier non-linear duplicate registration ---

    private fun shallowKey(f: Factor, scan: PresolveScan): Long {
        var vsum = 0L
        scan.charge(WORK_WEIGHT)
        for (v in f.intVars) {
            scan.charge(WORK_WEIGHT)
            vsum += splitmix64(v.toLong())
        }
        for (v in f.boolVars) {
            scan.charge(WORK_WEIGHT)
            vsum += splitmix64(v.toLong() or BOOL_VAR_MARK)
        }
        for (r in f.variables.reals) {
            scan.charge(WORK_WEIGHT)
            vsum += splitmix64(r.toLong() or REAL_VAR_MARK)
        }
        return vsum * 31L + f.structuralKeyWeight
    }

    private fun fullKey(factor: Factor, scan: PresolveScan): StructuralKey {
        scan.charge(WORK_WEIGHT * (1L + factor.structuralKeyWeight))
        return factor.structuralKey()
    }

    private fun registerNonLinearP1(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Factor,
        sk: Long,
        scan: PresolveScan,
    ): Boolean {
        val multi = shallowMulti[sk]
        if (multi != null) {
            val fk = fullKey(factor, scan)
            if (scan.poll()) return false
            val existing = multi[fk]
            if (existing != null && matrix.isLive(existing)) return false
            multi[fk] = slot
            return true
        }
        val singleSlot = shallowSingle[sk]
        if (singleSlot == null || !matrix.isLive(singleSlot)) {
            shallowSingle.put(sk, slot)
            return true
        }
        val singleFactor = matrix.factorOrNull(singleSlot)
        if (singleFactor == null) {
            shallowSingle.put(sk, slot)
            return true
        }
        val singleKey = fullKey(singleFactor, scan)
        val fKey = fullKey(factor, scan)
        if (scan.poll()) return false
        if (singleKey == fKey) return false
        shallowMulti.put(sk, hashMapOf(singleKey to singleSlot, fKey to slot))
        shallowSingle.remove(sk)
        return true
    }

    private fun deregisterNonLinearP1(slot: Int, factor: Factor, sk: Long) {
        val multi = shallowMulti[sk]
        if (multi != null) {
            val fk = factor.structuralKey()
            if (multi[fk] == slot) multi.remove(fk)
            if (multi.size == 1) {
                shallowSingle.put(sk, multi.values.first())
                shallowMulti.remove(sk)
            } else if (multi.isEmpty()) {
                shallowMulti.remove(sk)
            }
        } else if (shallowSingle[sk] == slot) {
            shallowSingle.remove(sk)
        }
    }

    // --- Discrete integral canonicalization and reconciliation ---

    private class IntegralKey(
        val refs: IntArray,
        val longCoeffs: LongArray?,
        val wideCoeffs: Array<BigInt>?,
    ) {
        private val hash = 31 * refs.contentHashCode() +
            (longCoeffs?.contentHashCode() ?: wideCoeffs.contentHashCode())

        override fun hashCode(): Int = hash

        override fun equals(other: Any?): Boolean = other is IntegralKey &&
            hash == other.hash &&
            refs.contentEquals(other.refs) &&
            longCoeffs.contentEquals(other.longCoeffs) &&
            wideCoeffs.contentEquals(other.wideCoeffs)
    }

    private class IntegralEntry(
        val slot: Int,
        val droppable: Boolean,
        val fromMatrixRow: Boolean,
        val hasLower: Boolean,
        val lowerLong: Long,
        val lowerWide: BigInt?,
        val hasUpper: Boolean,
        val upperLong: Long,
        val upperWide: BigInt?,
        val excluded: Boolean,
        val negated: Boolean,
        val gcdReduced: Boolean,
    ) {
        fun lowerAsBig(): BigInt? = when {
            !hasLower && !excluded -> null
            lowerWide != null -> lowerWide
            else -> bigIntOf(lowerLong)
        }

        fun upperAsBig(): BigInt? = when {
            !hasUpper -> null
            upperWide != null -> upperWide
            else -> bigIntOf(upperLong)
        }
    }

    private class IntegralBucket {
        val entries = ArrayList<IntegralEntry>(2)

        fun remove(entry: IntegralEntry) {
            entries.remove(entry)
        }

        fun isEmpty(): Boolean = entries.isEmpty()
    }

    private fun canonicalizeDiscreteIntegralRow(
        matrix: PresolveMatrix,
        row: MatrixRow,
        slot: Int,
        droppable: Boolean,
        scan: PresolveScan,
    ): Pair<IntegralKey, IntegralEntry>? {
        val fromMatrix = matrix.isRow(slot)
        if (row is MatrixRow.LongRow) {
            val g = PresolveShared.gcdOf(row.coeffs) { scan.charge(WORK_WEIGHT) }
            if (scan.poll()) return null
            if (row.excluded) {
                if (equalityIsIndivisible(row.lower, g)) {
                    if (droppable) matrix.tombstone(slot, scan)
                    return null
                }
            } else if (row.hasLower && row.hasUpper && row.lower == row.upper) {
                if (equalityIsIndivisible(row.lower, g)) {
                    matrix.markInfeasible()
                    return null
                }
            }
            // Fall through to wide canonicalization if Long.MIN_VALUE appears in coefficients or negated bounds.
            if (g != Long.MIN_VALUE && !hasMinLongCoeffOrBound(row)) {
                val negate = row.coeffs[0] < 0L
                val canonCoeffs = LongArray(row.size) { k ->
                    val c = row.coeffs[k]
                    val oriented = if (negate) -c else c
                    if (g > 1L) oriented / g else oriented
                }
                if (row.excluded) {
                    val orientedPt = if (negate) -row.lower else row.lower
                    val pt = if (g > 1L) orientedPt / g else orientedPt
                    val key = IntegralKey(row.refs, canonCoeffs, null)
                    val entry = IntegralEntry(
                        slot = slot, droppable = droppable, fromMatrixRow = fromMatrix,
                        hasLower = false, lowerLong = pt, lowerWide = null,
                        hasUpper = false, upperLong = 0L, upperWide = null,
                        excluded = true, negated = negate, gcdReduced = g > 1L,
                    )
                    return key to entry
                }
                val effHasLo = if (negate) row.hasUpper else row.hasLower
                val effLoRaw = if (negate) -row.upper else row.lower
                val effHasHi = if (negate) row.hasLower else row.hasUpper
                val effHiRaw = if (negate) -row.lower else row.upper
                val canonLo = if (effHasLo) (if (g > 1L) ceilDivPosLong(effLoRaw, g) else effLoRaw) else 0L
                val canonHi = if (effHasHi) (if (g > 1L) effHiRaw.floorDiv(g) else effHiRaw) else 0L
                if (effHasLo && effHasHi && canonLo > canonHi) {
                    matrix.markInfeasible()
                    return null
                }
                val key = IntegralKey(row.refs, canonCoeffs, null)
                val entry = IntegralEntry(
                    slot = slot, droppable = droppable, fromMatrixRow = fromMatrix,
                    hasLower = effHasLo, lowerLong = canonLo, lowerWide = null,
                    hasUpper = effHasHi, upperLong = canonHi, upperWide = null,
                    excluded = false, negated = negate, gcdReduced = g > 1L,
                )
                return key to entry
            }
            return canonicalizeWideDiscrete(matrix, row.toWide(), slot, droppable, fromMatrix, scan)
        }
        return canonicalizeWideDiscrete(matrix, row as MatrixRow.WideRow, slot, droppable, fromMatrix, scan)
    }

    private fun hasMinLongCoeffOrBound(row: MatrixRow.LongRow): Boolean {
        if ((row.hasLower || row.excluded) && row.lower == Long.MIN_VALUE) return true
        if (row.hasUpper && row.upper == Long.MIN_VALUE) return true
        for (c in row.coeffs) if (c == Long.MIN_VALUE) return true
        return false
    }

    private fun canonicalizeWideDiscrete(
        matrix: PresolveMatrix,
        row: MatrixRow.WideRow,
        slot: Int,
        droppable: Boolean,
        fromMatrix: Boolean,
        scan: PresolveScan,
    ): Pair<IntegralKey, IntegralEntry>? {
        var g = BIG_ZERO
        for (c in row.coeffs) {
            scan.charge(WORK_WEIGHT)
            g = g.gcd(c.abs())
            if (g == BIG_ONE) break
        }
        if (scan.poll()) return null
        if (row.excluded) {
            val pt = row.lower ?: return null
            if (equalityIsIndivisible(pt, g)) {
                if (droppable) matrix.tombstone(slot, scan)
                return null
            }
        } else if (row.lower != null && row.upper != null && row.lower == row.upper) {
            if (equalityIsIndivisible(row.lower, g)) {
                matrix.markInfeasible()
                return null
            }
        }
        val negate = row.coeffs[0].signum() < 0
        val canonBig = Array(row.size) { k ->
            val oriented = if (negate) -row.coeffs[k] else row.coeffs[k]
            if (g > BIG_ONE) oriented / g else oriented
        }
        val key = if (canonBig.all { it.fitsLong() }) {
            IntegralKey(row.refs, LongArray(row.size) { canonBig[it].toLongExact() }, null)
        } else {
            IntegralKey(row.refs, null, canonBig)
        }
        if (row.excluded) {
            val rawPt = checkNotNull(row.lower)
            val oriented = if (negate) -rawPt else rawPt
            val pt = if (g > BIG_ONE) oriented / g else oriented
            val entry = IntegralEntry(
                slot = slot, droppable = droppable, fromMatrixRow = fromMatrix,
                hasLower = false, lowerLong = if (pt.fitsLong()) pt.toLongExact() else 0L,
                lowerWide = if (pt.fitsLong()) null else pt,
                hasUpper = false, upperLong = 0L, upperWide = null,
                excluded = true, negated = negate, gcdReduced = g > BIG_ONE,
            )
            return key to entry
        }
        val effLoRaw = if (negate) row.upper?.let { -it } else row.lower
        val effHiRaw = if (negate) row.lower?.let { -it } else row.upper
        val canonLo = effLoRaw?.let { if (g > BIG_ONE) ceilDiv(it, g) else it }
        val canonHi = effHiRaw?.let { if (g > BIG_ONE) floorDiv(it, g) else it }
        if (canonLo != null && canonHi != null && canonLo > canonHi) {
            matrix.markInfeasible()
            return null
        }
        val entry = IntegralEntry(
            slot = slot, droppable = droppable, fromMatrixRow = fromMatrix,
            hasLower = canonLo != null,
            lowerLong = if (canonLo != null && canonLo.fitsLong()) canonLo.toLongExact() else 0L,
            lowerWide = if (canonLo != null && !canonLo.fitsLong()) canonLo else null,
            hasUpper = canonHi != null,
            upperLong = if (canonHi != null && canonHi.fitsLong()) canonHi.toLongExact() else 0L,
            upperWide = if (canonHi != null && !canonHi.fitsLong()) canonHi else null,
            excluded = false, negated = negate, gcdReduced = g > BIG_ONE,
        )
        return key to entry
    }

    private fun reconcileIntegralBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        bucket: IntegralBucket,
        scan: PresolveScan,
    ): Boolean {
        val entries = bucket.entries
        if (entries.isEmpty()) return true
        scan.charge(WORK_WEIGHT * entries.size)
        if (scan.poll()) return false

        val useWide = key.wideCoeffs != null || entries.any { it.lowerWide != null || it.upperWide != null }
        if (!useWide) {
            return reconcileLongIntegralBucket(matrix, key, bucket, scan)
        }
        return reconcileWideIntegralBucket(matrix, key, bucket, scan)
    }

    private fun reconcileLongIntegralBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        bucket: IntegralBucket,
        scan: PresolveScan,
    ): Boolean {
        val entries = bucket.entries
        var hasLo = false
        var bestLo = Long.MIN_VALUE
        var hasHi = false
        var bestHi = Long.MAX_VALUE
        var offerHasLo = false
        var offerLo = Long.MIN_VALUE
        var offerHasHi = false
        var offerHi = Long.MAX_VALUE

        var droppableCount = 0
        var hasExcluded = false
        for (e in entries) {
            if (e.excluded) {
                hasExcluded = true
                continue
            }
            if (e.hasLower) {
                if (!hasLo || e.lowerLong > bestLo) {
                    hasLo = true
                    bestLo = e.lowerLong
                }
                if (!e.droppable && (!offerHasLo || e.lowerLong > offerLo)) {
                    offerHasLo = true
                    offerLo = e.lowerLong
                }
            }
            if (e.hasUpper) {
                if (!hasHi || e.upperLong < bestHi) {
                    hasHi = true
                    bestHi = e.upperLong
                }
                if (!e.droppable && (!offerHasHi || e.upperLong < offerHi)) {
                    offerHasHi = true
                    offerHi = e.upperLong
                }
            }
            if (e.droppable) droppableCount++
        }

        // Tighten endpoints past excluded points and check contradictions.
        if (hasExcluded) {
            var progressed = true
            while (progressed) {
                progressed = false
                for (e in entries) {
                    if (!e.excluded) continue
                    val pt = e.lowerLong
                    if (hasLo && pt == bestLo) {
                        val next = addExactOrNull(bestLo, 1L)
                        if (next == null) {
                            matrix.markInfeasible()
                            return true
                        }
                        bestLo = next
                        progressed = true
                    }
                    if (hasHi && pt == bestHi) {
                        val next = subExactOrNull(bestHi, 1L)
                        if (next == null) {
                            matrix.markInfeasible()
                            return true
                        }
                        bestHi = next
                        progressed = true
                    }
                }
            }
        }

        if (hasLo && hasHi && bestLo > bestHi) {
            matrix.markInfeasible()
            return true
        }

        // Drop implied or duplicate excluded rows.
        if (hasExcluded) {
            val seenExcluded = HashSet<Long>()
            var idx = entries.size - 1
            while (idx >= 0) {
                val e = entries[idx]
                if (e.excluded && e.droppable) {
                    val pt = e.lowerLong
                    val implied = (hasLo && pt < bestLo) || (hasHi && pt > bestHi)
                    if (implied || !seenExcluded.add(pt)) {
                        entries.removeAt(idx)
                        indexedSlots.remove(e.slot)
                        matrix.tombstone(e.slot, scan)
                    }
                } else if (e.excluded) {
                    seenExcluded.add(e.lowerLong)
                }
                idx--
            }
        }

        if (droppableCount == 0) return true

        val offersImplyAll = (!hasLo || (offerHasLo && offerLo >= bestLo)) &&
            (!hasHi || (offerHasHi && offerHi <= bestHi))
        if (offersImplyAll) {
            var idx = entries.size - 1
            while (idx >= 0) {
                val e = entries[idx]
                if (!e.excluded && e.droppable) {
                    entries.removeAt(idx)
                    indexedSlots.remove(e.slot)
                    matrix.tombstone(e.slot, scan)
                }
                idx--
            }
            return true
        }

        // Prefer a droppable slot that already matches [bestLo, bestHi] to keep its origin intact.
        var survivor: IntegralEntry? = null
        var survivorMatches = false
        for (e in entries) {
            if (e.excluded || !e.droppable) continue
            val eMatches = e.hasLower == hasLo &&
                (!hasLo || e.lowerLong == bestLo) &&
                e.hasUpper == hasHi &&
                (!hasHi || e.upperLong == bestHi)
            if (survivor == null || (eMatches && !survivorMatches) ||
                (eMatches == survivorMatches && e.slot < survivor.slot)
            ) {
                survivor = e
                survivorMatches = eMatches
            }
        }
        val keep = survivor ?: return true

        // Tombstone all other droppable non-excluded slots in this bucket.
        var idx = entries.size - 1
        while (idx >= 0) {
            val e = entries[idx]
            if (!e.excluded && e.droppable && e !== keep) {
                entries.removeAt(idx)
                indexedSlots.remove(e.slot)
                matrix.tombstone(e.slot, scan)
            }
            idx--
        }

        if (!survivorMatches) {
            val mergedRow = MatrixRow.ofLong(
                refs = key.refs,
                coeffs = checkNotNull(key.longCoeffs),
                hasLower = hasLo,
                lower = if (hasLo) bestLo else 0L,
                hasUpper = hasHi,
                upper = if (hasHi) bestHi else 0L,
                activator = LinearRow.ALWAYS,
            )
            val newSlot = if (keep.fromMatrixRow) {
                val live = matrix.replaceRow(keep.slot, mergedRow, foldSingleVar = false, control = scan)
                if (live) keep.slot else -1
            } else {
                val wasImplied = matrix.isImplied(keep.slot)
                matrix.tombstone(keep.slot, scan)
                matrix.addRow(
                    row = mergedRow,
                    implied = wasImplied,
                    origin = null,
                    foldSingleVar = false,
                    control = scan,
                )
            }
            entries.remove(keep)
            indexedSlots.remove(keep.slot)
            if (newSlot >= 0) {
                val updated = IntegralEntry(
                    slot = newSlot, droppable = true, fromMatrixRow = true,
                    hasLower = hasLo, lowerLong = if (hasLo) bestLo else 0L, lowerWide = null,
                    hasUpper = hasHi, upperLong = if (hasHi) bestHi else 0L, upperWide = null,
                    excluded = false, negated = false, gcdReduced = false,
                )
                entries.add(updated)
                indexedSlots.put(newSlot, SlotRecord.IntegralRow(key, updated))
            }
        }
        return !scan.stopped
    }

    private fun reconcileWideIntegralBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        bucket: IntegralBucket,
        scan: PresolveScan,
    ): Boolean {
        val entries = bucket.entries
        var bestLo: BigInt? = null
        var bestHi: BigInt? = null
        var offerLo: BigInt? = null
        var offerHi: BigInt? = null
        var droppableCount = 0
        var hasExcluded = false

        for (e in entries) {
            if (e.excluded) {
                hasExcluded = true
                continue
            }
            val lo = e.lowerAsBig()
            val hi = e.upperAsBig()
            if (lo != null) {
                if (bestLo == null || lo > bestLo) bestLo = lo
                if (!e.droppable && (offerLo == null || lo > offerLo)) offerLo = lo
            }
            if (hi != null) {
                if (bestHi == null || hi < bestHi) bestHi = hi
                if (!e.droppable && (offerHi == null || hi < offerHi)) offerHi = hi
            }
            if (e.droppable) droppableCount++
        }

        if (hasExcluded) {
            var progressed = true
            while (progressed) {
                progressed = false
                for (e in entries) {
                    if (!e.excluded) continue
                    val pt = checkNotNull(e.lowerAsBig())
                    if (bestLo != null && pt == bestLo) {
                        bestLo += BIG_ONE
                        progressed = true
                    }
                    if (bestHi != null && pt == bestHi) {
                        bestHi -= BIG_ONE
                        progressed = true
                    }
                }
            }
        }

        if (bestLo != null && bestHi != null && bestLo > bestHi) {
            matrix.markInfeasible()
            return true
        }

        if (hasExcluded) {
            val seenExcluded = HashSet<BigInt>()
            var idx = entries.size - 1
            while (idx >= 0) {
                val e = entries[idx]
                if (e.excluded && e.droppable) {
                    val pt = checkNotNull(e.lowerAsBig())
                    val implied = (bestLo != null && pt < bestLo) || (bestHi != null && pt > bestHi)
                    if (implied || !seenExcluded.add(pt)) {
                        entries.removeAt(idx)
                        indexedSlots.remove(e.slot)
                        matrix.tombstone(e.slot, scan)
                    }
                } else if (e.excluded) {
                    seenExcluded.add(checkNotNull(e.lowerAsBig()))
                }
                idx--
            }
        }

        if (droppableCount == 0) return true

        val offersImplyAll = (bestLo == null || (offerLo != null && offerLo >= bestLo)) &&
            (bestHi == null || (offerHi != null && offerHi <= bestHi))
        if (offersImplyAll) {
            var idx = entries.size - 1
            while (idx >= 0) {
                val e = entries[idx]
                if (!e.excluded && e.droppable) {
                    entries.removeAt(idx)
                    indexedSlots.remove(e.slot)
                    matrix.tombstone(e.slot, scan)
                }
                idx--
            }
            return true
        }

        var survivor: IntegralEntry? = null
        var survivorMatches = false
        for (e in entries) {
            if (e.excluded || !e.droppable) continue
            val eMatches = e.lowerAsBig() == bestLo && e.upperAsBig() == bestHi
            if (survivor == null || (eMatches && !survivorMatches) ||
                (eMatches == survivorMatches && e.slot < survivor.slot)
            ) {
                survivor = e
                survivorMatches = eMatches
            }
        }
        val keep = survivor ?: return true

        var idx = entries.size - 1
        while (idx >= 0) {
            val e = entries[idx]
            if (!e.excluded && e.droppable && e !== keep) {
                entries.removeAt(idx)
                indexedSlots.remove(e.slot)
                matrix.tombstone(e.slot, scan)
            }
            idx--
        }

        if (!survivorMatches) {
            val coeffs = key.wideCoeffs ?: Array(key.refs.size) { bigIntOf(checkNotNull(key.longCoeffs)[it]) }
            val mergedRow = MatrixRow.ofWide(
                refs = key.refs,
                coeffs = coeffs,
                lower = bestLo,
                upper = bestHi,
                activator = LinearRow.ALWAYS,
            )
            val newSlot = if (keep.fromMatrixRow) {
                val live = matrix.replaceRow(keep.slot, mergedRow, foldSingleVar = false, control = scan)
                if (live) keep.slot else -1
            } else {
                val wasImplied = matrix.isImplied(keep.slot)
                matrix.tombstone(keep.slot, scan)
                matrix.addRow(
                    row = mergedRow,
                    implied = wasImplied,
                    origin = null,
                    foldSingleVar = false,
                    control = scan,
                )
            }
            entries.remove(keep)
            indexedSlots.remove(keep.slot)
            if (newSlot >= 0) {
                val updated = IntegralEntry(
                    slot = newSlot, droppable = true, fromMatrixRow = true,
                    hasLower = bestLo != null,
                    lowerLong = if (bestLo != null && bestLo.fitsLong()) bestLo.toLongExact() else 0L,
                    lowerWide = if (bestLo != null && !bestLo.fitsLong()) bestLo else null,
                    hasUpper = bestHi != null,
                    upperLong = if (bestHi != null && bestHi.fitsLong()) bestHi.toLongExact() else 0L,
                    upperWide = if (bestHi != null && !bestHi.fitsLong()) bestHi else null,
                    excluded = false, negated = false, gcdReduced = false,
                )
                entries.add(updated)
                indexedSlots.put(newSlot, SlotRecord.IntegralRow(key, updated))
            }
        }
        return !scan.stopped
    }

    // --- Exact-mode integral rows with Real variables (only when !columns.relaxesRows) ---

    private class ExactRealEntry(
        val slot: Int,
        val droppable: Boolean,
        val lower: BigFraction?,
        val lowerStrict: Boolean,
        val upper: BigFraction?,
        val upperStrict: Boolean,
    )

    private class ExactRealBucket {
        val entries = ArrayList<ExactRealEntry>(2)

        fun remove(entry: ExactRealEntry) {
            entries.remove(entry)
        }

        fun isEmpty(): Boolean = entries.isEmpty()
    }

    private fun canonicalizeExactRealRow(
        row: MatrixRow,
        slot: Int,
        droppable: Boolean,
        scan: PresolveScan,
    ): Pair<IntegralKey, ExactRealEntry>? {
        val wide = when (row) {
            is MatrixRow.LongRow -> row.toWide()
            is MatrixRow.WideRow -> row
            is MatrixRow.DoubleRow -> return null
        }
        var g = BIG_ZERO
        for (c in wide.coeffs) {
            scan.charge(WORK_WEIGHT)
            g = g.gcd(c.abs())
            if (g == BIG_ONE) break
        }
        if (scan.poll() || g.isZero()) return null
        val negate = wide.coeffs[0].signum() < 0
        val canonBig = Array(wide.size) { k ->
            val oriented = if (negate) -wide.coeffs[k] else wide.coeffs[k]
            if (g > BIG_ONE) oriented / g else oriented
        }
        val key = if (canonBig.all { it.fitsLong() }) {
            IntegralKey(wide.refs, LongArray(wide.size) { canonBig[it].toLongExact() }, null)
        } else {
            IntegralKey(wide.refs, null, canonBig)
        }
        val effLo = (if (negate) wide.upper?.let { -it } else wide.lower)?.let { BigFraction.of(it, g) }
        val effHi = (if (negate) wide.lower?.let { -it } else wide.upper)?.let { BigFraction.of(it, g) }
        val effLoStrict = if (negate) wide.upperStrict else wide.lowerStrict
        val effHiStrict = if (negate) wide.lowerStrict else wide.upperStrict
        val entry = ExactRealEntry(slot, droppable, effLo, effLoStrict, effHi, effHiStrict)
        return key to entry
    }

    private fun reconcileExactRealBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        bucket: ExactRealBucket,
        scan: PresolveScan,
    ): Boolean {
        val entries = bucket.entries
        if (entries.isEmpty()) return true
        scan.charge(WORK_WEIGHT * entries.size)
        if (scan.poll()) return false

        var bestLo: BigFraction? = null
        var bestLoStrict = false
        var bestHi: BigFraction? = null
        var bestHiStrict = false
        var offerLo: BigFraction? = null
        var offerLoStrict = false
        var offerHi: BigFraction? = null
        var offerHiStrict = false
        var droppableCount = 0

        for (e in entries) {
            e.lower?.let { lo ->
                val cmp = if (bestLo == null) 1 else lo.compareTo(bestLo)
                if (cmp > 0 || (cmp == 0 && e.lowerStrict && !bestLoStrict)) {
                    bestLo = lo
                    bestLoStrict = e.lowerStrict
                }
                if (!e.droppable) {
                    val oc = if (offerLo == null) 1 else lo.compareTo(offerLo)
                    if (oc > 0 || (oc == 0 && e.lowerStrict && !offerLoStrict)) {
                        offerLo = lo
                        offerLoStrict = e.lowerStrict
                    }
                }
            }
            e.upper?.let { hi ->
                val cmp = if (bestHi == null) -1 else hi.compareTo(bestHi)
                if (cmp < 0 || (cmp == 0 && e.upperStrict && !bestHiStrict)) {
                    bestHi = hi
                    bestHiStrict = e.upperStrict
                }
                if (!e.droppable) {
                    val oc = if (offerHi == null) -1 else hi.compareTo(offerHi)
                    if (oc < 0 || (oc == 0 && e.upperStrict && !offerHiStrict)) {
                        offerHi = hi
                        offerHiStrict = e.upperStrict
                    }
                }
            }
            if (e.droppable) droppableCount++
        }

        if (bestLo != null && bestHi != null) {
            val cmp = bestLo.compareTo(bestHi)
            if (cmp > 0 || (cmp == 0 && (bestLoStrict || bestHiStrict))) {
                matrix.markInfeasible()
                return true
            }
        }
        if (droppableCount == 0) return true

        val offersImplyLo = bestLo == null || (offerLo != null &&
            (offerLo > bestLo || (offerLo == bestLo && (offerLoStrict || !bestLoStrict))))
        val offersImplyHi = bestHi == null || (offerHi != null &&
            (offerHi < bestHi || (offerHi == bestHi && (offerHiStrict || !bestHiStrict))))
        if (offersImplyLo && offersImplyHi) {
            var idx = entries.size - 1
            while (idx >= 0) {
                val e = entries[idx]
                if (e.droppable) {
                    entries.removeAt(idx)
                    indexedSlots.remove(e.slot)
                    matrix.tombstone(e.slot, scan)
                }
                idx--
            }
            return true
        }

        var survivor: ExactRealEntry? = null
        var matches = false
        for (e in entries) {
            if (!e.droppable) continue
            val eMatches = e.lower == bestLo && e.lowerStrict == bestLoStrict &&
                e.upper == bestHi && e.upperStrict == bestHiStrict
            if (survivor == null || (eMatches && !matches) ||
                (eMatches == matches && e.slot < survivor.slot)
            ) {
                survivor = e
                matches = eMatches
            }
        }
        val keep = survivor ?: return true

        var idx = entries.size - 1
        while (idx >= 0) {
            val e = entries[idx]
            if (e.droppable && e !== keep) {
                entries.removeAt(idx)
                indexedSlots.remove(e.slot)
                matrix.tombstone(e.slot, scan)
            }
            idx--
        }

        if (!matches) {
            var lcmDen = BIG_ONE
            bestLo?.let { lcmDen = (lcmDen / lcmDen.gcd(it.den)) * it.den }
            bestHi?.let { lcmDen = (lcmDen / lcmDen.gcd(it.den)) * it.den }
            val baseCoeffs = key.wideCoeffs ?: Array(key.refs.size) { bigIntOf(checkNotNull(key.longCoeffs)[it]) }
            val scaledCoeffs = if (lcmDen == BIG_ONE) baseCoeffs else Array(baseCoeffs.size) { baseCoeffs[it] * lcmDen }
            val scaledLo = bestLo?.let { it.num * (lcmDen / it.den) }
            val scaledHi = bestHi?.let { it.num * (lcmDen / it.den) }
            val mergedRow = MatrixRow.ofWide(
                refs = key.refs,
                coeffs = scaledCoeffs,
                lower = scaledLo,
                upper = scaledHi,
                lowerStrict = bestLoStrict,
                upperStrict = bestHiStrict,
                activator = LinearRow.ALWAYS,
            )
            val live = matrix.replaceRow(keep.slot, mergedRow, foldSingleVar = false, control = scan)
            entries.remove(keep)
            indexedSlots.remove(keep.slot)
            if (live) {
                val updated = ExactRealEntry(keep.slot, true, bestLo, bestLoStrict, bestHi, bestHiStrict)
                entries.add(updated)
                indexedSlots.put(keep.slot, SlotRecord.ExactRealRow(key, updated))
            }
        }
        return !scan.stopped
    }

    // --- Real / Floating max-abs scaled canonicalization and reconciliation ---

    private class DoubleKey(
        val refs: IntArray,
        val normCoeffs: DoubleArray,
    ) {
        private val hash: Int = run {
            var h = refs.contentHashCode()
            for (c in normCoeffs) {
                val bits = c.toRawBits()
                h = 31 * h + (bits xor (bits ushr 32)).toInt()
            }
            h
        }

        override fun hashCode(): Int = hash

        override fun equals(other: Any?): Boolean {
            if (other !is DoubleKey || hash != other.hash || !refs.contentEquals(other.refs)) return false
            if (normCoeffs.size != other.normCoeffs.size) return false
            for (k in normCoeffs.indices) {
                if (normCoeffs[k].toRawBits() != other.normCoeffs[k].toRawBits()) return false
            }
            return true
        }
    }

    private class DoubleEntry(
        val slot: Int,
        val droppable: Boolean,
        val sourceIsDoubleRow: Boolean,
        val absScale: Double,
        val orientedCoeffs: DoubleArray,
        val hasLower: Boolean,
        val lower: Double,
        val lowerStrict: Boolean,
        val lowerSlack: Double,
        val hasUpper: Boolean,
        val upper: Double,
        val upperStrict: Boolean,
        val upperSlack: Double,
        val originalRow: MatrixRow,
    )

    private class DoubleBucket {
        val entries = ArrayList<DoubleEntry>(2)

        fun remove(entry: DoubleEntry) {
            entries.remove(entry)
        }

        fun isEmpty(): Boolean = entries.isEmpty()
    }

    private fun canonicalizeDoubleRow(
        row: MatrixRow,
        slot: Int,
        droppable: Boolean,
        columns: MatrixColumns,
        scan: PresolveScan,
    ): Pair<DoubleKey, DoubleEntry>? {
        val n = row.size
        val rawCoeffs = DoubleArray(n)
        var rawLo: Double
        var rawHi: Double
        val lowerDiv: Double
        val upperDiv: Double
        when (row) {
            is MatrixRow.DoubleRow -> {
                for (k in 0 until n) rawCoeffs[k] = row.coeffs[k]
                rawLo = row.lower
                rawHi = row.upper
                lowerDiv = 1.0
                upperDiv = 1.0
            }
            is MatrixRow.LongRow -> {
                for (k in 0 until n) rawCoeffs[k] = row.coeffs[k].toDouble()
                rawLo = if (row.hasLower) row.lower.toDouble() else Double.NEGATIVE_INFINITY
                rawHi = if (row.hasUpper) row.upper.toDouble() else Double.POSITIVE_INFINITY
                lowerDiv = row.lowerDivisor.toDouble()
                upperDiv = row.upperDivisor.toDouble()
            }
            is MatrixRow.WideRow -> {
                for (k in 0 until n) rawCoeffs[k] = row.coeffs[k].toDouble()
                rawLo = row.lower?.toDouble() ?: Double.NEGATIVE_INFINITY
                rawHi = row.upper?.toDouble() ?: Double.POSITIVE_INFINITY
                lowerDiv = row.lowerDivisor.toDouble()
                upperDiv = row.upperDivisor.toDouble()
            }
        }
        if (!lowerDiv.isFinite() || lowerDiv <= 0.0 || !upperDiv.isFinite() || upperDiv <= 0.0) return null
        var maxAbs = 0.0
        for (k in 0 until n) {
            scan.charge(WORK_WEIGHT)
            val c = rawCoeffs[k]
            if (!c.isFinite() || c == 0.0) return null
            val a = abs(c)
            if (a > maxAbs) maxAbs = a
        }
        if (scan.poll() || !maxAbs.isFinite() || maxAbs == 0.0) return null

        val negate = rawCoeffs[0] < 0.0
        val scale = if (negate) -maxAbs else maxAbs
        val normCoeffs = DoubleArray(n)
        val orientedCoeffs = DoubleArray(n)
        for (k in 0 until n) {
            val nc = MatrixColumns.normalizeZero(rawCoeffs[k] / scale)
            if (!nc.isFinite() || nc == 0.0) return null
            normCoeffs[k] = nc
            orientedCoeffs[k] = MatrixColumns.normalizeZero(if (negate) -rawCoeffs[k] else rawCoeffs[k])
        }

        val effHasLo = if (negate) rawHi.isFinite() else rawLo.isFinite()
        val effLo = if (effHasLo) {
            MatrixColumns.normalizeZero(if (negate) -rawHi else rawLo)
        } else {
            Double.NEGATIVE_INFINITY
        }
        val effLoStrict = if (negate) row.upperStrict else row.lowerStrict
        val effLoDiv = if (negate) upperDiv else lowerDiv

        val effHasHi = if (negate) rawLo.isFinite() else rawHi.isFinite()
        val effHi = if (effHasHi) {
            MatrixColumns.normalizeZero(if (negate) -rawLo else rawHi)
        } else {
            Double.POSITIVE_INFINITY
        }
        val effHiStrict = if (negate) row.lowerStrict else row.upperStrict
        val effHiDiv = if (negate) lowerDiv else upperDiv

        val loSlack = if (effHasLo && !effLoStrict && columns.relaxesRows) {
            columns.boundSlack(effLo / effLoDiv) * effLoDiv
        } else {
            0.0
        }
        val hiSlack = if (effHasHi && !effHiStrict && columns.relaxesRows) {
            columns.boundSlack(effHi / effHiDiv) * effHiDiv
        } else {
            0.0
        }

        val key = DoubleKey(row.refs, normCoeffs)
        val entry = DoubleEntry(
            slot = slot,
            droppable = droppable,
            sourceIsDoubleRow = row is MatrixRow.DoubleRow,
            absScale = maxAbs,
            orientedCoeffs = orientedCoeffs,
            hasLower = effHasLo,
            lower = effLo,
            lowerStrict = effLoStrict,
            lowerSlack = loSlack,
            hasUpper = effHasHi,
            upper = effHi,
            upperStrict = effHiStrict,
            upperSlack = hiSlack,
            originalRow = row,
        )
        return key to entry
    }

    private fun reconcileDoubleBucket(
        matrix: PresolveMatrix,
        key: DoubleKey,
        bucket: DoubleBucket,
        promotedExactReal: MutableSet<IntegralKey>,
        promotedIntegral: MutableSet<IntegralKey>,
        scan: PresolveScan,
    ): Boolean {
        val entries = bucket.entries
        if (entries.size < 2) return true
        scan.charge(WORK_WEIGHT * entries.size)
        if (scan.poll()) return false

        return if (matrix.columns.relaxesRows) {
            reconcileDoubleBucketNumerical(matrix, key, bucket, scan)
        } else {
            reconcileDoubleBucketExact(matrix, key, bucket, promotedExactReal, promotedIntegral, scan)
        }
    }

    // Pure binary64 numerical parallel-row reconciliation: zero BigInt/BigFraction, preserves unscaled
    // MPS feasibility tolerance envelopes, and never falsely refutes bounds overlapping within slack.
    private fun reconcileDoubleBucketNumerical(
        matrix: PresolveMatrix,
        key: DoubleKey,
        bucket: DoubleBucket,
        scan: PresolveScan,
    ): Boolean {
        val columns = matrix.columns
        val entries = bucket.entries
        val relTolZero = columns.relTolerance == 0.0

        // Step 1: Check refutation across all live entries when relative tolerance is zero.
        // Account for source row equilibration (2^-p(i) up to 2 * absScale) and denominator clearing
        // so rows overlapping within their equilibrated tolerance bands are never falsely refuted.
        if (relTolZero) {
            var maxFeasLo = Double.NEGATIVE_INFINITY
            var maxFeasLoStrict = false
            var minFeasHi = Double.POSITIVE_INFINITY
            var minFeasHiStrict = false
            for (e in entries) {
                val eqSlack = columns.absTolerance * maxOf(1.0, 2.0 * e.absScale)
                if (e.hasLower) {
                    val slack = if (e.lowerStrict) 0.0 else maxOf(e.lowerSlack, eqSlack)
                    val eff = divDown(e.lower - slack, e.absScale)
                    if (eff > maxFeasLo || (eff == maxFeasLo && e.lowerStrict && !maxFeasLoStrict)) {
                        maxFeasLo = eff
                        maxFeasLoStrict = e.lowerStrict
                    }
                }
                if (e.hasUpper) {
                    val slack = if (e.upperStrict) 0.0 else maxOf(e.upperSlack, eqSlack)
                    val eff = divUp(e.upper + slack, e.absScale)
                    if (eff < minFeasHi || (eff == minFeasHi && e.upperStrict && !minFeasHiStrict)) {
                        minFeasHi = eff
                        minFeasHiStrict = e.upperStrict
                    }
                }
            }
            if (maxFeasLo.isFinite() && minFeasHi.isFinite()) {
                if (maxFeasLo > minFeasHi || (maxFeasLo == minFeasHi && (maxFeasLoStrict || minFeasHiStrict))) {
                    matrix.markInfeasible()
                    return true
                }
            }
        }

        // Step 2: Same-direction dominance (drops looser rows across any scale without rescaling survivors).
        val dropFlags = BooleanArray(entries.size)
        for (i in entries.indices) {
            val cand = entries[i]
            if (!cand.droppable) continue
            var lowerDominated = !cand.hasLower
            var upperDominated = !cand.hasUpper
            for (j in entries.indices) {
                if (i == j || dropFlags[j]) continue
                val other = entries[j]
                if (!lowerDominated && other.hasLower && dominatesLowerNumerical(other, cand, relTolZero)) {
                    lowerDominated = true
                }
                if (!upperDominated && other.hasUpper && dominatesUpperNumerical(other, cand, relTolZero)) {
                    upperDominated = true
                }
                if (lowerDominated && upperDominated) break
            }
            if (lowerDominated && upperDominated) {
                dropFlags[i] = true
            }
        }

        var idx = entries.size - 1
        while (idx >= 0) {
            if (dropFlags[idx]) {
                val dropped = entries.removeAt(idx)
                indexedSlots.remove(dropped.slot)
                matrix.tombstone(dropped.slot, scan)
            }
            idx--
        }
        if (entries.size < 2) return !scan.stopped

        // Step 3: Fuse surviving droppable rows that share the exact same absScale (preserving exact tolerance scale).
        val scaleGroups = HashMap<Long, MutableList<DoubleEntry>>()
        for (e in entries) {
            if (!e.droppable) continue
            if (e.originalRow.lowerDivisor != BIG_ONE || e.originalRow.upperDivisor != BIG_ONE) continue
            val bits = e.absScale.toRawBits()
            scaleGroups.getOrPut(bits) { ArrayList(2) }.add(e)
        }
        for (group in scaleGroups.values) {
            if (group.size < 2) continue
            var hasLo = false
            var bestLo = Double.NEGATIVE_INFINITY
            var bestLoStrict = false
            var hasHi = false
            var bestHi = Double.POSITIVE_INFINITY
            var bestHiStrict = false
            var survivor = group[0]
            var allSameLongRow = true
            for (e in group) {
                if (e.slot < survivor.slot) survivor = e
                if (e.originalRow !is MatrixRow.LongRow) allSameLongRow = false
                if (e.hasLower) {
                    if (!hasLo || e.lower > bestLo || (e.lower == bestLo && e.lowerStrict && !bestLoStrict)) {
                        hasLo = true
                        bestLo = e.lower
                        bestLoStrict = e.lowerStrict
                    }
                }
                if (e.hasUpper) {
                    if (!hasHi || e.upper < bestHi || (e.upper == bestHi && e.upperStrict && !bestHiStrict)) {
                        hasHi = true
                        bestHi = e.upper
                        bestHiStrict = e.upperStrict
                    }
                }
            }
            // Do not merge crossing bounds that only overlap within tolerance slack.
            if (hasLo && hasHi && (bestLo > bestHi || (bestLo == bestHi && (bestLoStrict || bestHiStrict)))) {
                continue
            }
            // Verify oriented coefficients match bitwise within this same-scale group.
            val refOriented = survivor.orientedCoeffs
            var coeffsExactMatch = true
            for (e in group) {
                for (k in refOriented.indices) {
                    if (e.orientedCoeffs[k].toRawBits() != refOriented[k].toRawBits()) {
                        coeffsExactMatch = false
                        break
                    }
                }
                if (!coeffsExactMatch) break
            }
            if (!coeffsExactMatch) continue

            val mergedRow: MatrixRow = if (allSameLongRow) {
                val baseLong = survivor.originalRow as MatrixRow.LongRow
                val negBase = baseLong.coeffs[0] < 0L
                val coeffsL = LongArray(baseLong.size) { k -> if (negBase) -baseLong.coeffs[k] else baseLong.coeffs[k] }
                var loLong = 0L
                var hiLong = 0L
                var loOk = !hasLo
                var hiOk = !hasHi
                for (e in group) {
                    val lr = e.originalRow as MatrixRow.LongRow
                    val negE = lr.coeffs[0] < 0L
                    if (e.hasLower && e.lower == bestLo && !loOk) {
                        val raw = if (negE) -lr.upper else lr.lower
                        if (raw != Long.MIN_VALUE) {
                            loLong = raw
                            loOk = true
                        }
                    }
                    if (e.hasUpper && e.upper == bestHi && !hiOk) {
                        val raw = if (negE) -lr.lower else lr.upper
                        if (raw != Long.MIN_VALUE) {
                            hiLong = raw
                            hiOk = true
                        }
                    }
                }
                if (loOk && hiOk) {
                    MatrixRow.ofLong(
                        refs = key.refs, coeffs = coeffsL,
                        hasLower = hasLo, lower = loLong,
                        hasUpper = hasHi, upper = hiLong,
                        lowerStrict = bestLoStrict, upperStrict = bestHiStrict,
                        activator = LinearRow.ALWAYS,
                    )
                } else {
                    MatrixRow.ofDouble(
                        refs = key.refs, coeffs = refOriented.copyOf(),
                        lower = if (hasLo) bestLo else Double.NEGATIVE_INFINITY,
                        upper = if (hasHi) bestHi else Double.POSITIVE_INFINITY,
                        lowerStrict = bestLoStrict, upperStrict = bestHiStrict,
                        activator = LinearRow.ALWAYS,
                    )
                }
            } else {
                MatrixRow.ofDouble(
                    refs = key.refs, coeffs = refOriented.copyOf(),
                    lower = if (hasLo) bestLo else Double.NEGATIVE_INFINITY,
                    upper = if (hasHi) bestHi else Double.POSITIVE_INFINITY,
                    lowerStrict = bestLoStrict, upperStrict = bestHiStrict,
                    activator = LinearRow.ALWAYS,
                )
            }

            for (e in group) {
                if (e !== survivor) {
                    entries.remove(e)
                    indexedSlots.remove(e.slot)
                    matrix.tombstone(e.slot, scan)
                }
            }
            val live = matrix.replaceRow(survivor.slot, mergedRow, foldSingleVar = false, control = scan)
            entries.remove(survivor)
            indexedSlots.remove(survivor.slot)
            if (live) {
                val updated = canonicalizeDoubleRow(mergedRow, survivor.slot, droppable = true, columns, scan)
                if (updated != null) {
                    entries.add(updated.second)
                    indexedSlots.put(survivor.slot, SlotRecord.DoubleRowRec(key, updated.second))
                }
            }
        }
        return !scan.stopped
    }

    // Returns true if entry [a]'s upper side is at least as tight as [b]'s upper side in both nominal and slack bands.
    private fun dominatesUpperNumerical(a: DoubleEntry, b: DoubleEntry, relTolZero: Boolean): Boolean {
        if (a.absScale == b.absScale) {
            val tighter = a.upper < b.upper || (a.upper == b.upper && (a.upperStrict || !b.upperStrict))
            if (!tighter) return false
            if (a.upper == b.upper && a.upperStrict == b.upperStrict) {
                // Break ties deterministically: non-droppable wins, then two-sided/EQ wins, then smaller slot wins.
                if (!a.droppable && b.droppable) return true
                if (a.droppable && !b.droppable) return false
                if (a.hasLower && !b.hasLower) return true
                if (!a.hasLower && b.hasLower) return false
                return a.slot < b.slot
            }
            return true
        }
        if (!relTolZero) return false
        val aNomUp = divUp(a.upper, a.absScale)
        val bNomDown = divDown(b.upper, b.absScale)
        if (aNomUp > bNomDown) return false
        if (aNomUp == bNomDown && b.upperStrict && !a.upperStrict) return false
        val aTolUp = divUp(a.upper + a.upperSlack, a.absScale)
        val bTolDown = divDown(b.upper + b.upperSlack, b.absScale)
        if (aTolUp > bTolDown) return false
        if (aNomUp == bNomDown && aTolUp == bTolDown && a.upperStrict == b.upperStrict) {
            if (!a.droppable && b.droppable) return true
            if (a.droppable && !b.droppable) return false
            if (a.absScale > b.absScale) return true
            if (a.absScale < b.absScale) return false
            return a.slot < b.slot
        }
        return true
    }

    private fun dominatesLowerNumerical(a: DoubleEntry, b: DoubleEntry, relTolZero: Boolean): Boolean {
        if (a.absScale == b.absScale) {
            val tighter = a.lower > b.lower || (a.lower == b.lower && (a.lowerStrict || !b.lowerStrict))
            if (!tighter) return false
            if (a.lower == b.lower && a.lowerStrict == b.lowerStrict) {
                if (!a.droppable && b.droppable) return true
                if (a.droppable && !b.droppable) return false
                if (a.hasUpper && !b.hasUpper) return true
                if (!a.hasUpper && b.hasUpper) return false
                return a.slot < b.slot
            }
            return true
        }
        if (!relTolZero) return false
        val aNomDown = divDown(a.lower, a.absScale)
        val bNomUp = divUp(b.lower, b.absScale)
        if (aNomDown < bNomUp) return false
        if (aNomDown == bNomUp && b.lowerStrict && !a.lowerStrict) return false
        val aTolDown = divDown(a.lower - a.lowerSlack, a.absScale)
        val bTolUp = divUp(b.lower - b.lowerSlack, b.absScale)
        if (aTolDown < bTolUp) return false
        if (aNomDown == bNomUp && aTolDown == bTolUp && a.lowerStrict == b.lowerStrict) {
            if (!a.droppable && b.droppable) return true
            if (a.droppable && !b.droppable) return false
            if (a.absScale > b.absScale) return true
            if (a.absScale < b.absScale) return false
            return a.slot < b.slot
        }
        return true
    }

    // Exact-mode DoubleRow reconciliation (!columns.relaxesRows): verifies exact proportionality via BigFraction,
    // intersects [lower, upper] exactly, refutes empty intersections, and merges proportional rows in place.
    private fun reconcileDoubleBucketExact(
        matrix: PresolveMatrix,
        key: DoubleKey,
        bucket: DoubleBucket,
        promotedExactReal: MutableSet<IntegralKey>,
        promotedIntegral: MutableSet<IntegralKey>,
        scan: PresolveScan,
    ): Boolean {
        val entries = bucket.entries
        // Partition entries by exact normalized BigFraction direction (divided by leading oriented coeff c_0 > 0).
        val exactGroups = LinkedHashMap<List<BigFraction>, MutableList<Pair<DoubleEntry, BigFraction>>>()
        for (e in entries) {
            val c0 = BigFraction.ofDouble(e.orientedCoeffs[0]) ?: continue
            if (c0.num.signum() <= 0) continue
            val invC0 = c0.reciprocal()
            val ratios = List(e.orientedCoeffs.size) { k ->
                val ck = BigFraction.ofDouble(e.orientedCoeffs[k]) ?: return@reconcileDoubleBucketExact true
                ck * invC0
            }
            exactGroups.getOrPut(ratios) { ArrayList(2) }.add(e to c0)
        }

        for ((ratios, group) in exactGroups) {
            if (group.size < 2) continue
            var bestLo: BigFraction? = null
            var bestLoStrict = false
            var bestHi: BigFraction? = null
            var bestHiStrict = false
            var offerLo: BigFraction? = null
            var offerLoStrict = false
            var offerHi: BigFraction? = null
            var offerHiStrict = false
            var droppableCount = 0

            for ((e, c0) in group) {
                val invC0 = c0.reciprocal()
                if (e.hasLower) {
                    val lo = (BigFraction.ofDouble(e.lower) ?: continue) * invC0
                    val cmp = if (bestLo == null) 1 else lo.compareTo(bestLo)
                    if (cmp > 0 || (cmp == 0 && e.lowerStrict && !bestLoStrict)) {
                        bestLo = lo
                        bestLoStrict = e.lowerStrict
                    }
                    if (!e.droppable) {
                        val oc = if (offerLo == null) 1 else lo.compareTo(offerLo)
                        if (oc > 0 || (oc == 0 && e.lowerStrict && !offerLoStrict)) {
                            offerLo = lo
                            offerLoStrict = e.lowerStrict
                        }
                    }
                }
                if (e.hasUpper) {
                    val hi = (BigFraction.ofDouble(e.upper) ?: continue) * invC0
                    val cmp = if (bestHi == null) -1 else hi.compareTo(bestHi)
                    if (cmp < 0 || (cmp == 0 && e.upperStrict && !bestHiStrict)) {
                        bestHi = hi
                        bestHiStrict = e.upperStrict
                    }
                    if (!e.droppable) {
                        val oc = if (offerHi == null) -1 else hi.compareTo(offerHi)
                        if (oc < 0 || (oc == 0 && e.upperStrict && !offerHiStrict)) {
                            offerHi = hi
                            offerHiStrict = e.upperStrict
                        }
                    }
                }
                if (e.droppable) droppableCount++
            }

            if (bestLo != null && bestHi != null) {
                val cmp = bestLo.compareTo(bestHi)
                if (cmp > 0 || (cmp == 0 && (bestLoStrict || bestHiStrict))) {
                    matrix.markInfeasible()
                    return true
                }
            }
            if (droppableCount == 0) continue

            val offersImplyLo = bestLo == null || (offerLo != null &&
                (offerLo > bestLo || (offerLo == bestLo && (offerLoStrict || !bestLoStrict))))
            val offersImplyHi = bestHi == null || (offerHi != null &&
                (offerHi < bestHi || (offerHi == bestHi && (offerHiStrict || !bestHiStrict))))
            if (offersImplyLo && offersImplyHi) {
                for ((e, _) in group) {
                    if (e.droppable) {
                        entries.remove(e)
                        indexedSlots.remove(e.slot)
                        matrix.tombstone(e.slot, scan)
                    }
                }
                continue
            }

            // Pick a droppable survivor; prefer one whose scale represents both bounds exactly as binary64.
            var survivorPair: Pair<DoubleEntry, BigFraction>? = null
            var exactDoubleMerged: MatrixRow.DoubleRow? = null
            for (pair in group) {
                val (e, c0) = pair
                if (!e.droppable) continue
                if (survivorPair == null || e.slot < survivorPair.first.slot) survivorPair = pair
                if (exactDoubleMerged == null) {
                    val loScaled = bestLo?.let { exactDoubleOf(it * c0) }
                    val hiScaled = bestHi?.let { exactDoubleOf(it * c0) }
                    if ((bestLo == null || loScaled != null) && (bestHi == null || hiScaled != null)) {
                        survivorPair = pair
                        exactDoubleMerged = MatrixRow.ofDouble(
                            refs = key.refs,
                            coeffs = e.orientedCoeffs.copyOf(),
                            lower = loScaled ?: Double.NEGATIVE_INFINITY,
                            upper = hiScaled ?: Double.POSITIVE_INFINITY,
                            lowerStrict = bestLoStrict,
                            upperStrict = bestHiStrict,
                            activator = LinearRow.ALWAYS,
                        )
                    }
                }
            }
            val keep = survivorPair?.first ?: continue

            val mergedRow: MatrixRow = exactDoubleMerged ?: run {
                // Non-dyadic exact combination: clear denominators into exact WideRow/LongRow.
                var lcmDen = BIG_ONE
                for (r in ratios) lcmDen = (lcmDen / lcmDen.gcd(r.den)) * r.den
                bestLo?.let { lcmDen = (lcmDen / lcmDen.gcd(it.den)) * it.den }
                bestHi?.let { lcmDen = (lcmDen / lcmDen.gcd(it.den)) * it.den }
                val coeffs = Array(ratios.size) { k -> ratios[k].num * (lcmDen / ratios[k].den) }
                val loBig = bestLo?.let { it.num * (lcmDen / it.den) }
                val hiBig = bestHi?.let { it.num * (lcmDen / it.den) }
                MatrixRow.ofWide(
                    refs = key.refs,
                    coeffs = coeffs,
                    lower = loBig,
                    upper = hiBig,
                    lowerStrict = bestLoStrict,
                    upperStrict = bestHiStrict,
                    activator = LinearRow.ALWAYS,
                )
            }

            for ((e, _) in group) {
                if (e.droppable && e !== keep) {
                    entries.remove(e)
                    indexedSlots.remove(e.slot)
                    matrix.tombstone(e.slot, scan)
                }
            }
            val live = matrix.replaceRow(keep.slot, mergedRow, foldSingleVar = false, control = scan)
            entries.remove(keep)
            indexedSlots.remove(keep.slot)
            if (live) {
                when {
                    mergedRow is MatrixRow.DoubleRow -> {
                        val updated =
                            canonicalizeDoubleRow(mergedRow, keep.slot, droppable = true, matrix.columns, scan)
                        if (updated != null) {
                            entries.add(updated.second)
                            indexedSlots.put(keep.slot, SlotRecord.DoubleRowRec(key, updated.second))
                        }
                    }
                    mergedRow.hasReals -> {
                        val updated = canonicalizeExactRealRow(mergedRow, keep.slot, droppable = true, scan)
                        if (updated != null) {
                            val (eKey, eEntry) = updated
                            val eBucket = exactRealBuckets.getOrPut(eKey) { ExactRealBucket() }
                            eBucket.entries.add(eEntry)
                            indexedSlots.put(keep.slot, SlotRecord.ExactRealRow(eKey, eEntry))
                            if (eBucket.entries.size >= 2) promotedExactReal.add(eKey)
                        }
                    }
                    else -> {
                        val updated =
                            canonicalizeDiscreteIntegralRow(matrix, mergedRow, keep.slot, droppable = true, scan)
                        if (matrix.infeasible) return true
                        if (updated != null) {
                            val (iKey, iEntry) = updated
                            val iBucket = integralBuckets.getOrPut(iKey) { IntegralBucket() }
                            iBucket.entries.add(iEntry)
                            indexedSlots.put(keep.slot, SlotRecord.IntegralRow(iKey, iEntry))
                            if (iBucket.entries.size >= 2 || iEntry.excluded) promotedIntegral.add(iKey)
                        }
                    }
                }
            }
        }
        return !scan.stopped
    }

    // --- Reified MatrixRow duplicate key ---

    private class ReifiedRowKey(
        val activator: Int,
        val refs: IntArray,
        val lowerStrict: Boolean,
        val upperStrict: Boolean,
        val excluded: Boolean,
        val longCoeffs: LongArray?,
        val longLower: Long,
        val longUpper: Long,
        val hasLower: Boolean,
        val hasUpper: Boolean,
        val wideCoeffs: Array<BigInt>?,
        val wideLower: BigInt?,
        val wideUpper: BigInt?,
        val doubleCoeffs: DoubleArray?,
        val doubleLowerBits: Long,
        val doubleUpperBits: Long,
    ) {
        private val hash: Int = run {
            var h = activator
            h = 31 * h + refs.contentHashCode()
            h = 31 * h + lowerStrict.hashCode()
            h = 31 * h + upperStrict.hashCode()
            h = 31 * h + excluded.hashCode()
            h = 31 * h + hasLower.hashCode()
            h = 31 * h + hasUpper.hashCode()
            h = 31 * h + (longCoeffs?.contentHashCode() ?: 0)
            h = 31 * h + longLower.hashCode()
            h = 31 * h + longUpper.hashCode()
            h = 31 * h + (wideCoeffs?.contentHashCode() ?: 0)
            h = 31 * h + (wideLower?.hashCode() ?: 0)
            h = 31 * h + (wideUpper?.hashCode() ?: 0)
            if (doubleCoeffs != null) {
                for (c in doubleCoeffs) h = 31 * h + c.toRawBits().hashCode()
            }
            h = 31 * h + doubleLowerBits.hashCode()
            h = 31 * h + doubleUpperBits.hashCode()
            h
        }

        override fun hashCode(): Int = hash

        override fun equals(other: Any?): Boolean {
            if (other !is ReifiedRowKey || hash != other.hash) return false
            if (activator != other.activator || lowerStrict != other.lowerStrict ||
                upperStrict != other.upperStrict || excluded != other.excluded ||
                hasLower != other.hasLower || hasUpper != other.hasUpper ||
                longLower != other.longLower || longUpper != other.longUpper ||
                doubleLowerBits != other.doubleLowerBits || doubleUpperBits != other.doubleUpperBits
            ) return false
            if (!refs.contentEquals(other.refs)) return false
            if (!longCoeffs.contentEquals(other.longCoeffs)) return false
            if (!wideCoeffs.contentEquals(other.wideCoeffs)) return false
            if (wideLower != other.wideLower || wideUpper != other.wideUpper) return false
            if ((doubleCoeffs == null) != (other.doubleCoeffs == null)) return false
            if (doubleCoeffs != null && other.doubleCoeffs != null) {
                if (doubleCoeffs.size != other.doubleCoeffs.size) return false
                for (k in doubleCoeffs.indices) {
                    if (doubleCoeffs[k].toRawBits() != other.doubleCoeffs[k].toRawBits()) return false
                }
            }
            return true
        }

        companion object {
            fun of(row: MatrixRow): ReifiedRowKey = when (row) {
                is MatrixRow.LongRow -> ReifiedRowKey(
                    activator = row.activator, refs = row.refs,
                    lowerStrict = row.lowerStrict, upperStrict = row.upperStrict, excluded = row.excluded,
                    longCoeffs = row.coeffs, longLower = row.lower, longUpper = row.upper,
                    hasLower = row.hasLower, hasUpper = row.hasUpper,
                    wideCoeffs = null, wideLower = null, wideUpper = null,
                    doubleCoeffs = null, doubleLowerBits = 0L, doubleUpperBits = 0L,
                )
                is MatrixRow.WideRow -> ReifiedRowKey(
                    activator = row.activator, refs = row.refs,
                    lowerStrict = row.lowerStrict, upperStrict = row.upperStrict, excluded = row.excluded,
                    longCoeffs = null, longLower = 0L, longUpper = 0L,
                    hasLower = row.hasLower, hasUpper = row.hasUpper,
                    wideCoeffs = row.coeffs, wideLower = row.lower, wideUpper = row.upper,
                    doubleCoeffs = null, doubleLowerBits = 0L, doubleUpperBits = 0L,
                )
                is MatrixRow.DoubleRow -> ReifiedRowKey(
                    activator = row.activator, refs = row.refs,
                    lowerStrict = row.lowerStrict, upperStrict = row.upperStrict, excluded = row.excluded,
                    longCoeffs = null, longLower = 0L, longUpper = 0L,
                    hasLower = row.hasLower, hasUpper = row.hasUpper,
                    wideCoeffs = null, wideLower = null, wideUpper = null,
                    doubleCoeffs = row.coeffs,
                    doubleLowerBits = row.lower.toRawBits(),
                    doubleUpperBits = row.upper.toRawBits(),
                )
            }
        }
    }

    companion object {
        private const val WORK_WEIGHT = 10L
        private const val BOOL_VAR_MARK = 1L shl 40
        private const val REAL_VAR_MARK = 1L shl 41
        private const val DEKKER_SPLIT = 134217729.0

        private fun ceilDivPosLong(a: Long, g: Long): Long {
            val q = a.floorDiv(g)
            return if (a % g != 0L) q + 1L else q
        }

        private fun isPowerOfTwo(value: Double): Boolean =
            value.isFinite() && value != 0.0 && (value.toRawBits() and 0x000F_FFFF_FFFF_FFFFL) == 0L

        private fun isExactDiv(b: Double, a: Double, q: Double): Boolean {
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

        private fun divUp(num: Double, den: Double): Double {
            val q = MatrixColumns.normalizeZero(num / den)
            return if (isExactDiv(num, den, q)) q else q.nextUp()
        }

        private fun divDown(num: Double, den: Double): Double {
            val q = MatrixColumns.normalizeZero(num / den)
            return if (isExactDiv(num, den, q)) q else q.nextDown()
        }

        private fun exactDoubleOf(frac: BigFraction): Double? {
            val d = frac.toDouble()
            if (!d.isFinite()) return null
            val rt = BigFraction.ofDouble(d) ?: return null
            return if (rt == frac) MatrixColumns.normalizeZero(d) else null
        }

        // Fast two-tier duplicate-only scan for pure-clausal models without loading a PresolveMatrix.
        internal fun deduplicateClausesOnly(
            factors: Array<Factor>,
            control: ExecutionControl,
        ): IntArray? = PresolveScan(control).use { scan ->
            if (scan.poll()) return null
            val index = ClauseShallowIndex(factors)
            val keysByShallow = MutableLongObjectMap<HashSet<StructuralKey>>()
            var dropped: IntArrayList? = null
            for (i in factors.indices) {
                scan.charge(WORK_WEIGHT)
                if (scan.poll()) return null
                val clause = factors[i]
                var vsum = 0L
                for (v in clause.boolVars) {
                    scan.charge(WORK_WEIGHT)
                    vsum += splitmix64(v.toLong() or BOOL_VAR_MARK)
                }
                val sk = vsum * 31L + clause.structuralKeyWeight
                val first = index.findOrInsert(sk, i, scan)
                if (scan.stopped) return null
                if (first < 0) continue
                val keys = keysByShallow[sk] ?: hashSetOf(
                    factors[first].structuralKey().also {
                        scan.charge(
                            WORK_WEIGHT * (1L + factors[first].structuralKeyWeight))
                    },
                ).also { keysByShallow.put(sk, it) }
                scan.charge(WORK_WEIGHT * (1L + clause.structuralKeyWeight))
                if (scan.poll()) return null
                if (!keys.add(clause.structuralKey())) {
                    (dropped ?: IntArrayList(4).also { dropped = it }).add(i)
                }
            }
            if (scan.poll()) return null
            dropped?.toIntArray() ?: EMPTY_DROPS
        }

        private val EMPTY_DROPS = IntArray(0)

        private class ClauseShallowIndex(private val factors: Array<Factor>) {
            private val indexBits = Int.SIZE_BITS - maxOf(factors.size, 1).countLeadingZeroBits()
            private val indexMask = -1 ushr (Int.SIZE_BITS - indexBits)
            private val heads = IntArray(maxOf(factors.size / 2, 1))
            private val links = IntArray(factors.size)

            fun findOrInsert(key: Long, occurrence: Int, scan: PresolveScan): Int {
                val bucket = (key ushr 33).toInt() % heads.size
                val fingerprint = key.toInt() shl indexBits
                var link = heads[bucket]
                while (link != 0) {
                    if (scan.poll()) return -1
                    val previous = link - 1
                    val entry = links[previous]
                    if ((entry and indexMask.inv()) == fingerprint) {
                        val prev = factors[previous]
                        var vsum = 0L
                        for (v in prev.boolVars) vsum += splitmix64(v.toLong() or BOOL_VAR_MARK)
                        if (vsum * 31L + prev.structuralKeyWeight == key) return previous
                    }
                    link = entry and indexMask
                }
                links[occurrence] = fingerprint or heads[bucket]
                heads[bucket] = occurrence + 1
                return -1
            }
        }
    }
}
