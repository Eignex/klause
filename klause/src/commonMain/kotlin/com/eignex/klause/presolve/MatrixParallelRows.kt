package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ceilDivLong
import com.eignex.klause.util.equalityIsIndivisible
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap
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
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

// Persistent canonical parallel-row hashing and two-tier non-linear duplicate detector over PresolveMatrix.
// Consumes a MatrixChangeCursor so subsequent rounds process only added, modified, or tombstoned slots.
// Integral discrete rows normalize by GCD with positive leading coefficient; real/floating rows normalize
// by max-abs with positive leading coefficient. Under positive source feasibility tolerance, real/relaxed
// rows stay purely in binary64 arithmetic without touching BigInt/BigFraction and preserve unscaled
// feasibility tolerance envelopes.
internal class MatrixParallelRows {
    private val cursor = MatrixChangeCursor()
    private var needsRebuild = false
    private val workWeight = DEFAULT_PASS_WORK_WEIGHT

    // Discrete integral buckets (all Bool/Int, no Reals).
    private val integralBuckets = RowBuckets<IntegralKey, IntegralEntry>()

    // Exact-mode integral buckets with Real variables (only populated when !columns.relaxesRows).
    private val exactRealBuckets = RowBuckets<IntegralKey, ExactRealEntry>()

    // Floating / real max-abs scaled buckets (DoubleRow, plus relaxed real/divisor rows).
    private val doubleBuckets = RowBuckets<DoubleKey, DoubleEntry>()

    // Exact duplicate index for reified MatrixRow slots (activator != ALWAYS).
    private val reifiedRows = HashMap<ReifiedRowKey, Int>()

    // Two-tier shallowKey -> structuralKey deduplication for non-linear Factor slots (including Clauses).
    private val shallowSingle = MutableLongIntMap()
    private val shallowMulti = MutableLongObjectMap<HashMap<StructuralKey, Int>>()

    // Per-slot indexed state for O(1) retraction when a slot is modified or tombstoned.
    private val indexedSlots = MutableIntObjectMap<SlotRecord>()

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
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (control.presolveStopped()) return MatrixPassResult.INTERRUPTED

        val slotLogStart = matrix.changeLog.slotLogSize
        PresolveScan(control).use { scan ->
            if (scan.poll()) return MatrixPassResult.INTERRUPTED
            if (needsRebuild) {
                clearIndices()
                cursor.reset()
                needsRebuild = false
            }

            val firstVisit = !cursor.hasVisitedSlots
            val txResult = matrix.runTransaction(scan) {
                val changedSlots = matrix.drainChangedSlotIds(cursor, scan)
                for (slot in changedSlots) {
                    if (scan.poll()) return@runTransaction null
                    if (!firstVisit) {
                        retractSlot(slot)
                    }
                    if (!matrix.isLive(slot)) continue
                    val ok = indexLiveSlot(matrix, slot, scan)
                    if (matrix.infeasible) return@runTransaction true
                    if (!ok) return@runTransaction null
                }

                // Merging floating rows can promote the result into an exact or integral bucket, so those run again.
                val reconciled = reconcileIntegralBuckets(matrix, scan) && reconcileExactRealBuckets(matrix, scan) &&
                    doubleBuckets.reconcileTouched(matrix, scan) { key, entries ->
                        reconcileDoubleBucket(matrix, key, entries, scan)
                    } &&
                    reconcileExactRealBuckets(matrix, scan) && reconcileIntegralBuckets(matrix, scan) &&
                    (matrix.infeasible || !scan.poll())
                if (reconciled) true else null
            }

            if (txResult != true) {
                needsRebuild = true
                return MatrixPassResult.INTERRUPTED
            }
            matrix.syncCursor(cursor)
            val changed = matrix.infeasible || matrix.changeLog.slotLogSize > slotLogStart
            return MatrixPassResult(changed = changed, infeasible = matrix.infeasible)
        }
    }

    private fun reconcileIntegralBuckets(matrix: PresolveMatrix, scan: PresolveScan): Boolean =
        integralBuckets.reconcileTouched(matrix, scan) { key, entries ->
            reconcileIntegralBucket(matrix, key, entries, scan)
        }

    private fun reconcileExactRealBuckets(matrix: PresolveMatrix, scan: PresolveScan): Boolean =
        exactRealBuckets.reconcileTouched(matrix, scan) { key, entries ->
            reconcileExactRealBucket(matrix, key, entries, scan)
        }

    // --- Buckets ---

    // A matrix row, or a row that a non-linear factor implies. An excluded entry forbids a point instead of bounding
    // an interval.
    private abstract class BucketEntry(val slot: Int, val droppable: Boolean, val excluded: Boolean = false)

    // Rows grouped by canonical direction, with the groups that changed since they were last reconciled.
    private class RowBuckets<K : Any, E : BucketEntry> {
        private val buckets = HashMap<K, ArrayList<E>>()
        private var touched = HashSet<K>()

        fun clear() {
            buckets.clear()
            touched = HashSet()
        }

        fun add(row: Pair<K, E>): SlotRecord.Bucketed<K, E> {
            val (key, entry) = row
            val entries = buckets.getOrPut(key) { ArrayList(2) }
            entries.add(entry)
            if (entries.size >= 2) touched.add(key)
            return SlotRecord.Bucketed(this, key, entry)
        }

        fun retract(key: K, entry: E) {
            val entries = buckets[key] ?: return
            entries.remove(entry)
            if (entries.isEmpty()) buckets.remove(key) else touched.add(key)
        }

        // False when interrupted; stops early once the matrix is infeasible.
        inline fun reconcileTouched(
            matrix: PresolveMatrix,
            scan: PresolveScan,
            reconcile: (key: K, entries: ArrayList<E>) -> Boolean,
        ): Boolean {
            if (matrix.infeasible) return true
            val keys = touched
            touched = HashSet()
            for (key in keys) {
                if (scan.poll()) return false
                val entries = buckets[key] ?: continue
                if (!reconcile(key, entries)) return false
                if (matrix.infeasible) return true
                if (entries.isEmpty()) buckets.remove(key)
            }
            return true
        }
    }

    private fun <E : BucketEntry> dropRow(
        matrix: PresolveMatrix,
        entries: MutableList<E>,
        entry: E,
        scan: PresolveScan,
    ) {
        entries.remove(entry)
        indexedSlots.remove(entry.slot)
        matrix.tombstone(entry.slot, scan)
    }

    private inline fun <E : BucketEntry> dropRows(
        matrix: PresolveMatrix,
        entries: MutableList<E>,
        scan: PresolveScan,
        drop: (E) -> Boolean,
    ) {
        for (idx in entries.indices.reversed()) {
            if (!drop(entries[idx])) continue
            val dropped = entries.removeAt(idx)
            indexedSlots.remove(dropped.slot)
            matrix.tombstone(dropped.slot, scan)
        }
    }

    // Rewrites the matrix row of [keep] and removes its entry. False when the row folded away.
    private fun <E : BucketEntry> replaceRow(
        matrix: PresolveMatrix,
        entries: MutableList<E>,
        keep: E,
        row: MatrixRow,
        scan: PresolveScan,
    ): Boolean {
        val live = matrix.replaceRow(keep.slot, row, foldSingleVar = false, control = scan)
        entries.remove(keep)
        indexedSlots.remove(keep.slot)
        return live
    }

    // Folds the droppable intervals of a bucket into one row that states the merged bounds, or into none when rows
    // that must stay state them already. A row that [matches] the bounds is kept to leave its origin intact.
    private inline fun <E : BucketEntry> foldIntervals(
        matrix: PresolveMatrix,
        entries: MutableList<E>,
        scan: PresolveScan,
        stated: Boolean,
        matches: (E) -> Boolean,
        rewrite: (keep: E) -> Unit,
    ): Boolean {
        val rows = entries.filter { it.droppable && !it.excluded }
        if (rows.isEmpty()) return true
        val exact = rows.filter(matches).minByOrNull { it.slot }
        val keep = if (stated) null else exact ?: rows.minBy { it.slot }
        dropRows(matrix, entries, scan) { it.droppable && !it.excluded && it !== keep }
        if (keep == null) return true
        if (exact == null) rewrite(keep)
        return !scan.stopped
    }

    // --- Slot indexing and retraction ---

    private sealed interface SlotRecord {
        class Bucketed<K : Any, E : BucketEntry>(
            private val buckets: RowBuckets<K, E>,
            private val key: K,
            private val entry: E,
        ) : SlotRecord {
            fun retract() = buckets.retract(key, entry)
        }

        class ReifiedRec(val key: ReifiedRowKey) : SlotRecord

        class NonLinearRec(
            val factor: Factor,
            val shallowKey: Long,
            val offers: List<Bucketed<*, *>>,
        ) : SlotRecord
    }

    private fun retractSlot(slot: Int) {
        val record = indexedSlots[slot] ?: return
        indexedSlots.remove(slot)
        when (record) {
            is SlotRecord.Bucketed<*, *> -> record.retract()
            is SlotRecord.ReifiedRec -> if (reifiedRows[record.key] == slot) reifiedRows.remove(record.key)
            is SlotRecord.NonLinearRec -> {
                deregisterNonLinearP1(slot, record.factor, record.shallowKey)
                for (offer in record.offers) offer.retract()
            }
        }
    }

    // Returns false if cancelled/interrupted.
    private fun indexLiveSlot(
        matrix: PresolveMatrix,
        slot: Int,
        scan: PresolveScan,
    ): Boolean {
        val row = matrix.readRow(slot, scan)
        if (row != null) {
            return indexMatrixRow(matrix, slot, row, scan)
        }
        val factor = matrix.factorOrNull(slot) ?: return true
        return indexNonLinearFactor(matrix, slot, factor, scan)
    }

    private fun indexMatrixRow(
        matrix: PresolveMatrix,
        slot: Int,
        row: MatrixRow,
        scan: PresolveScan,
    ): Boolean {
        scan.charge(DEFAULT_PASS_WORK_WEIGHT * (1L + row.size))
        if (scan.poll()) return false
        if (row.size == 0) return true

        if (!row.isUnconditional) {
            val rKey = ReifiedRowKey(row)
            val existing = reifiedRows[rKey]
            if (existing != null && existing != slot && matrix.isLive(existing)) {
                matrix.tombstone(slot, scan)
                return !scan.stopped
            }
            reifiedRows[rKey] = slot
            indexedSlots.put(slot, SlotRecord.ReifiedRec(rKey))
            return true
        }

        val record = bucketRow(matrix, row, slot, discreteDroppable = true, realDroppable = true, scan)
        if (matrix.infeasible) return true
        if (record == null) return !scan.stopped
        indexedSlots.put(slot, record)
        return true
    }

    // Null when the row has nothing to compare, the scan stopped or the matrix turned infeasible.
    private fun bucketRow(
        matrix: PresolveMatrix,
        row: MatrixRow,
        slot: Int,
        discreteDroppable: Boolean,
        realDroppable: Boolean,
        scan: PresolveScan,
    ): SlotRecord.Bucketed<*, *>? {
        val columns = matrix.columns
        // A DoubleRow, or any tolerance-relaxed row, belongs in the max-abs floating bucket.
        val floating = row is MatrixRow.DoubleRow || columns.semantics.relaxesRows(row.realCount)
        return when {
            !floating && !row.hasReals ->
                canonicalizeDiscreteIntegralRow(matrix, row, slot, discreteDroppable, scan)?.let(integralBuckets::add)
            row.excluded -> null
            floating -> canonicalizeDoubleRow(row, slot, realDroppable, columns, scan)?.let(doubleBuckets::add)
            else -> canonicalizeExactRealRow(row, slot, realDroppable, scan)?.let(exactRealBuckets::add)
        }
    }

    private fun indexNonLinearFactor(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Factor,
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
        val offers: List<SlotRecord.Bucketed<*, *>> = if (factor is Clause) {
            emptyList()
        } else {
            val list = ArrayList<SlotRecord.Bucketed<*, *>>(1)
            val implied = factor.impliedLinearRows
            if (implied.isNotEmpty()) {
                val droppable = factor.linearForm is LinearForm.Conjunction && implied.size == 1
                for (row in implied) {
                    scan.charge(workWeight)
                    PresolveMatrix.recordRowVisit(scan, 1L)
                    if (scan.poll()) return false
                    if (row.activator != LinearRow.ALWAYS || row.size == 0) continue
                    val mRow = rowFromLinearRowMetered(row, scan) ?: return false
                    if (mRow.size == 0) continue
                    val offer = bucketRow(matrix, mRow, slot, droppable, realDroppable = false, scan)
                    if (matrix.infeasible) return true
                    if (offer != null) list.add(offer) else if (scan.stopped) return false
                }
            }
            list
        }

        indexedSlots.put(slot, SlotRecord.NonLinearRec(factor, sk, offers))
        return true
    }

    // Metered ingestion of an implied LinearRow from a non-linear Factor so long term scans poll cooperatively.
    private fun rowFromLinearRowMetered(row: LinearRow, scan: PresolveScan): MatrixRow? {
        val n = row.size
        val refs = IntArray(n)
        for (k in 0 until n) {
            scan.charge(workWeight)
            if (scan.poll()) return null
            refs[k] = row.ref(k)
        }
        return when (val constants = row.constants) {
            is IntegerConstants -> {
                val coeffs = LongArray(n)
                for (k in 0 until n) {
                    scan.charge(workWeight)
                    if (scan.poll()) return null
                    coeffs[k] = constants.coeff(k)
                }
                MatrixRow.ofRelation(refs, coeffs, row.relation, constants.bound, row.strict)
            }
            is IntegralConstants -> {
                val coeffs = Array(n) { k ->
                    scan.charge(workWeight)
                    if (scan.poll()) return null
                    constants.exactCoeff(k)
                }
                MatrixRow.ofRelation(refs, coeffs, row.relation, constants.exactBound, row.strict)
            }
            is RealConstants -> {
                val intSize = constants.intCoefficients.size
                val coeffs = DoubleArray(n) { k ->
                    scan.charge(workWeight)
                    if (scan.poll()) return null
                    if (k < intSize) constants.intCoefficients.at(k) else constants.realCoefficients.at(k - intSize)
                }
                MatrixRow.ofRelation(refs, coeffs, row.relation, constants.bound, row.strict)
            }
        }
    }

    // --- Two-tier non-linear duplicate registration ---

    private fun shallowKey(f: Factor, scan: PresolveScan): Long {
        if (f is Clause && !f.tautological) {
            val lits = f.literals
            var vsum = 0L
            scan.charge(workWeight * (1L + lits.size))
            for (lit in lits) {
                vsum += splitmix64(Lit.variable(lit).toLong() or BOOL_VAR_MARK)
            }
            return vsum * 31L + lits.size
        }
        var vsum = 0L
        scan.charge(workWeight)
        val vars = f.variables
        for (v in vars.ints) {
            scan.charge(workWeight)
            vsum += splitmix64(v.toLong())
        }
        for (v in vars.boolVars) {
            scan.charge(workWeight)
            vsum += splitmix64(v.toLong() or BOOL_VAR_MARK)
        }
        for (r in vars.reals) {
            scan.charge(workWeight)
            vsum += splitmix64(r.toLong() or REAL_VAR_MARK)
        }
        return vsum * 31L + f.structuralKeyWeight
    }

    private fun fullKey(factor: Factor, scan: PresolveScan): StructuralKey {
        val weight = if (factor is Clause && !factor.tautological) factor.literals.size else factor.structuralKeyWeight
        scan.charge(workWeight * (1L + weight))
        return factor.structuralKey()
    }

    private fun sameShortClause(a: Clause, b: Clause): Boolean {
        val la = a.literals
        val lb = b.literals
        if (la.size != lb.size) return false
        if (la.contentEquals(lb)) return true
        return when (la.size) {
            2 -> la[0] == lb[1] && la[1] == lb[0]
            3 -> sameTriple(la[0], la[1], la[2], lb[0], lb[1], lb[2])
            else -> false
        }
    }

    @Suppress("LongParameterList")
    private fun sameTriple(x0: Int, x1: Int, x2: Int, y0: Int, y1: Int, y2: Int): Boolean {
        var a0 = x0
        var a1 = x1
        var a2 = x2
        if (a0 > a1) {
            val t = a0
            a0 = a1
            a1 = t
        }
        if (a1 > a2) {
            val t = a1
            a1 = a2
            a2 = t
        }
        if (a0 > a1) {
            val t = a0
            a0 = a1
            a1 = t
        }
        var b0 = y0
        var b1 = y1
        var b2 = y2
        if (b0 > b1) {
            val t = b0
            b0 = b1
            b1 = t
        }
        if (b1 > b2) {
            val t = b1
            b1 = b2
            b2 = t
        }
        if (b0 > b1) {
            val t = b0
            b0 = b1
            b1 = t
        }
        return a0 == b0 && a1 == b1 && a2 == b2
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
        val singleSlot = shallowSingle.getOrDefault(sk, ABSENT_SLOT)
        if (singleSlot == ABSENT_SLOT || !matrix.isLive(singleSlot)) {
            shallowSingle.put(sk, slot)
            return true
        }
        val singleFactor = matrix.factorOrNull(singleSlot)
        if (singleFactor == null) {
            shallowSingle.put(sk, slot)
            return true
        }
        if (singleFactor is Clause && factor is Clause && sameShortClause(singleFactor, factor)) {
            val w1 = if (!singleFactor.tautological) singleFactor.literals.size else singleFactor.structuralKeyWeight
            val w2 = if (!factor.tautological) factor.literals.size else factor.structuralKeyWeight
            scan.charge(workWeight * (2L + w1 + w2))
            scan.poll()
            return false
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
        } else if (shallowSingle.getOrDefault(sk, ABSENT_SLOT) == slot) {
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

        fun coefficient(k: Int): BigInt = wideCoeffs?.get(k) ?: bigIntOf(checkNotNull(longCoeffs)[k])
    }

    private class IntegralEntry(
        slot: Int,
        droppable: Boolean,
        val fromMatrixRow: Boolean,
        val hasLower: Boolean,
        val lowerLong: Long,
        val hasUpper: Boolean,
        val upperLong: Long,
        val lowerWide: BigInt? = null,
        val upperWide: BigInt? = null,
        excluded: Boolean = false,
    ) : BucketEntry(slot, droppable, excluded) {
        constructor(
            slot: Int,
            droppable: Boolean,
            fromMatrixRow: Boolean,
            lower: BigInt?,
            upper: BigInt?,
            excluded: Boolean = false,
        ) : this(
            slot, droppable, fromMatrixRow,
            hasLower = lower != null && !excluded,
            lowerLong = lower?.takeIf { it.fitsLong() }?.toLongExact() ?: 0L,
            hasUpper = upper != null,
            upperLong = upper?.takeIf { it.fitsLong() }?.toLongExact() ?: 0L,
            lowerWide = lower?.takeIf { !it.fitsLong() },
            upperWide = upper?.takeIf { !it.fitsLong() },
            excluded = excluded,
        )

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

    private fun canonicalizeDiscreteIntegralRow(
        matrix: PresolveMatrix,
        row: MatrixRow,
        slot: Int,
        droppable: Boolean,
        scan: PresolveScan,
    ): Pair<IntegralKey, IntegralEntry>? {
        val fromMatrix = matrix.isRow(slot)
        if (row is MatrixRow.LongRow) {
            val g = PresolveShared.gcdOf(row.coeffs) { scan.charge(workWeight) }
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
                    return IntegralKey(row.refs, canonCoeffs, null) to IntegralEntry(
                        slot, droppable, fromMatrix,
                        hasLower = false, lowerLong = pt, hasUpper = false, upperLong = 0L, excluded = true,
                    )
                }
                val effHasLo = if (negate) row.hasUpper else row.hasLower
                val effLoRaw = if (negate) -row.upper else row.lower
                val effHasHi = if (negate) row.hasLower else row.hasUpper
                val effHiRaw = if (negate) -row.lower else row.upper
                val canonLo = if (effHasLo) (if (g > 1L) ceilDivLong(effLoRaw, g) else effLoRaw) else 0L
                val canonHi = if (effHasHi) (if (g > 1L) effHiRaw.floorDiv(g) else effHiRaw) else 0L
                if (effHasLo && effHasHi && canonLo > canonHi) {
                    matrix.markInfeasible()
                    return null
                }
                return IntegralKey(row.refs, canonCoeffs, null) to IntegralEntry(
                    slot, droppable, fromMatrix,
                    hasLower = effHasLo, lowerLong = canonLo, hasUpper = effHasHi, upperLong = canonHi,
                )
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

    // Zero when the scan stopped.
    private fun wideGcd(row: MatrixRow.WideRow, scan: PresolveScan): BigInt {
        var g = BIG_ZERO
        for (c in row.coeffs) {
            scan.charge(workWeight)
            g = g.gcd(c.abs())
            if (g == BIG_ONE) break
        }
        return if (scan.poll()) BIG_ZERO else g
    }

    // The direction of [row] over [g], with a positive leading coefficient.
    private fun wideKey(row: MatrixRow.WideRow, g: BigInt): IntegralKey {
        val negate = row.coeffs[0].signum() < 0
        val coeffs = Array(row.size) { k ->
            val oriented = if (negate) -row.coeffs[k] else row.coeffs[k]
            if (g > BIG_ONE) oriented / g else oriented
        }
        return if (coeffs.all { it.fitsLong() }) {
            IntegralKey(row.refs, LongArray(row.size) { coeffs[it].toLongExact() }, null)
        } else {
            IntegralKey(row.refs, null, coeffs)
        }
    }

    private fun canonicalizeWideDiscrete(
        matrix: PresolveMatrix,
        row: MatrixRow.WideRow,
        slot: Int,
        droppable: Boolean,
        fromMatrix: Boolean,
        scan: PresolveScan,
    ): Pair<IntegralKey, IntegralEntry>? {
        val g = wideGcd(row, scan)
        if (scan.stopped) return null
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
        val key = wideKey(row, g)
        if (row.excluded) {
            val rawPt = checkNotNull(row.lower)
            val oriented = if (negate) -rawPt else rawPt
            val pt = if (g > BIG_ONE) oriented / g else oriented
            return key to IntegralEntry(slot, droppable, fromMatrix, lower = pt, upper = null, excluded = true)
        }
        val effLoRaw = if (negate) row.upper?.let { -it } else row.lower
        val effHiRaw = if (negate) row.lower?.let { -it } else row.upper
        val canonLo = effLoRaw?.let { if (g > BIG_ONE) ceilDiv(it, g) else it }
        val canonHi = effHiRaw?.let { if (g > BIG_ONE) floorDiv(it, g) else it }
        if (canonLo != null && canonHi != null && canonLo > canonHi) {
            matrix.markInfeasible()
            return null
        }
        return key to IntegralEntry(slot, droppable, fromMatrix, canonLo, canonHi)
    }

    private fun reconcileIntegralBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        entries: MutableList<IntegralEntry>,
        scan: PresolveScan,
    ): Boolean {
        if (entries.isEmpty()) return true
        scan.charge(workWeight * entries.size)
        if (scan.poll()) return false

        val useWide = key.wideCoeffs != null || entries.any { it.lowerWide != null || it.upperWide != null }
        if (!useWide) {
            return reconcileLongIntegralBucket(matrix, key, entries, scan)
        }
        return reconcileWideIntegralBucket(matrix, key, entries, scan)
    }

    private fun reconcileLongIntegralBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        entries: MutableList<IntegralEntry>,
        scan: PresolveScan,
    ): Boolean {
        var hasLo = false
        var bestLo = Long.MIN_VALUE
        var hasHi = false
        var bestHi = Long.MAX_VALUE
        var offerHasLo = false
        var offerLo = Long.MIN_VALUE
        var offerHasHi = false
        var offerHi = Long.MAX_VALUE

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
                            ?: return reconcileWideIntegralBucket(matrix, key, entries, scan)
                        bestLo = next
                        progressed = true
                    }
                    if (hasHi && pt == bestHi) {
                        val next = subExactOrNull(bestHi, 1L)
                            ?: return reconcileWideIntegralBucket(matrix, key, entries, scan)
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
            val seen = HashSet<Long>()
            dropRows(matrix, entries, scan) { e ->
                val pt = e.lowerLong
                val implied = (hasLo && pt < bestLo) || (hasHi && pt > bestHi)
                e.excluded && (!seen.add(pt) || implied) && e.droppable
            }
        }

        return foldIntervals(
            matrix, entries, scan,
            stated = offerHasLo == hasLo && offerHasHi == hasHi && offerLo == bestLo && offerHi == bestHi,
            matches = { e ->
                e.hasLower == hasLo && (!hasLo || e.lowerLong == bestLo) &&
                    e.hasUpper == hasHi && (!hasHi || e.upperLong == bestHi)
            },
        ) { keep ->
            val lower = if (hasLo) bestLo else 0L
            val upper = if (hasHi) bestHi else 0L
            val mergedRow = MatrixRow.ofLong(
                refs = key.refs,
                coeffs = checkNotNull(key.longCoeffs),
                hasLower = hasLo,
                lower = lower,
                hasUpper = hasHi,
                upper = upper,
                activator = LinearRow.ALWAYS,
            )
            rewriteIntegral(matrix, key, entries, keep, mergedRow, scan) { slot ->
                IntegralEntry(slot, droppable = true, fromMatrixRow = true, hasLo, lower, hasHi, upper)
            }
        }
    }

    // A row standing for a non-linear factor is replaced by a new matrix row.
    private inline fun rewriteIntegral(
        matrix: PresolveMatrix,
        key: IntegralKey,
        entries: MutableList<IntegralEntry>,
        keep: IntegralEntry,
        row: MatrixRow,
        scan: PresolveScan,
        entryAt: (slot: Int) -> IntegralEntry,
    ) {
        val slot = if (keep.fromMatrixRow) {
            if (replaceRow(matrix, entries, keep, row, scan)) keep.slot else -1
        } else {
            val wasImplied = matrix.isImplied(keep.slot)
            dropRow(matrix, entries, keep, scan)
            matrix.addRow(row = row, implied = wasImplied, origin = null, foldSingleVar = false, control = scan)
        }
        if (slot < 0) return
        val updated = entryAt(slot)
        entries.add(updated)
        indexedSlots.put(slot, SlotRecord.Bucketed(integralBuckets, key, updated))
    }

    private fun reconcileWideIntegralBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        entries: MutableList<IntegralEntry>,
        scan: PresolveScan,
    ): Boolean {
        var bestLo: BigInt? = null
        var bestHi: BigInt? = null
        var offerLo: BigInt? = null
        var offerHi: BigInt? = null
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

        val lower = bestLo
        val upper = bestHi
        if (lower != null && upper != null && lower > upper) {
            matrix.markInfeasible()
            return true
        }

        if (hasExcluded) {
            val seen = HashSet<BigInt>()
            dropRows(matrix, entries, scan) { e ->
                if (!e.excluded) return@dropRows false
                val pt = checkNotNull(e.lowerAsBig())
                val implied = (lower != null && pt < lower) || (upper != null && pt > upper)
                (!seen.add(pt) || implied) && e.droppable
            }
        }

        return foldIntervals(
            matrix, entries, scan,
            stated = offerLo == lower && offerHi == upper,
            matches = { it.lowerAsBig() == lower && it.upperAsBig() == upper },
        ) { keep ->
            val mergedRow = MatrixRow.ofWide(
                refs = key.refs,
                coeffs = Array(key.refs.size, key::coefficient),
                lower = lower,
                upper = upper,
                activator = LinearRow.ALWAYS,
            )
            rewriteIntegral(matrix, key, entries, keep, mergedRow, scan) { slot ->
                IntegralEntry(slot, droppable = true, fromMatrixRow = true, lower, upper)
            }
        }
    }

    // --- Exact-mode integral rows with Real variables (only when !columns.relaxesRows) ---

    private class ExactRealEntry(slot: Int, droppable: Boolean, val bounds: ExactBounds) : BucketEntry(slot, droppable)

    // An interval with exact ends, each of which may be strict or absent.
    private data class ExactBounds(
        val lower: BigFraction?,
        val lowerStrict: Boolean,
        val upper: BigFraction?,
        val upperStrict: Boolean,
    ) {
        val isEmpty: Boolean
            get() {
                val cmp = (lower ?: return false).compareTo(upper ?: return false)
                return cmp > 0 || (cmp == 0 && (lowerStrict || upperStrict))
            }

        fun intersect(other: ExactBounds): ExactBounds {
            val lowerCmp = if (lower == null) 1 else other.lower?.compareTo(lower) ?: -1
            val upperCmp = if (upper == null) -1 else other.upper?.compareTo(upper) ?: 1
            val takeLower = other.lower != null && (lowerCmp > 0 || (lowerCmp == 0 && other.lowerStrict))
            val takeUpper = other.upper != null && (upperCmp < 0 || (upperCmp == 0 && other.upperStrict))
            return ExactBounds(
                if (takeLower) other.lower else lower,
                if (takeLower) other.lowerStrict else lowerStrict,
                if (takeUpper) other.upper else upper,
                if (takeUpper) other.upperStrict else upperStrict,
            )
        }

        // The row with [coeffs] within these bounds, scaled to integers by the common denominator.
        fun toRow(refs: IntArray, coeffs: List<BigFraction>): MatrixRow {
            val den = (coeffs + listOfNotNull(lower, upper)).fold(BIG_ONE) { den, f -> den / den.gcd(f.den) * f.den }
            fun scaled(f: BigFraction): BigInt = f.num * (den / f.den)
            return MatrixRow.ofWide(
                refs = refs,
                coeffs = Array(coeffs.size) { scaled(coeffs[it]) },
                lower = lower?.let(::scaled),
                upper = upper?.let(::scaled),
                lowerStrict = lowerStrict,
                upperStrict = upperStrict,
                activator = LinearRow.ALWAYS,
            )
        }

        companion object {
            val All = ExactBounds(null, false, null, false)
        }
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
        val g = wideGcd(wide, scan)
        if (g.isZero()) return null
        val negate = wide.coeffs[0].signum() < 0
        val key = wideKey(wide, g)
        val effLo = (if (negate) wide.upper?.let { -it } else wide.lower)?.let { BigFraction.of(it, g) }
        val effHi = (if (negate) wide.lower?.let { -it } else wide.upper)?.let { BigFraction.of(it, g) }
        val effLoStrict = if (negate) wide.upperStrict else wide.lowerStrict
        val effHiStrict = if (negate) wide.lowerStrict else wide.upperStrict
        return key to ExactRealEntry(slot, droppable, ExactBounds(effLo, effLoStrict, effHi, effHiStrict))
    }

    private fun reconcileExactRealBucket(
        matrix: PresolveMatrix,
        key: IntegralKey,
        entries: MutableList<ExactRealEntry>,
        scan: PresolveScan,
    ): Boolean {
        if (entries.isEmpty()) return true
        scan.charge(workWeight * entries.size)
        if (scan.poll()) return false

        val best = entries.fold(ExactBounds.All) { bounds, e -> bounds.intersect(e.bounds) }
        if (best.isEmpty) {
            matrix.markInfeasible()
            return true
        }
        val offered = entries.fold(ExactBounds.All) { bounds, e ->
            if (e.droppable) bounds else bounds.intersect(e.bounds)
        }
        return foldIntervals(matrix, entries, scan, stated = offered == best, matches = { it.bounds == best }) { keep ->
            val coeffs = List(key.refs.size) { BigFraction.of(key.coefficient(it), BIG_ONE) }
            if (replaceRow(matrix, entries, keep, best.toRow(key.refs, coeffs), scan)) {
                val updated = ExactRealEntry(keep.slot, droppable = true, best)
                entries.add(updated)
                indexedSlots.put(keep.slot, SlotRecord.Bucketed(exactRealBuckets, key, updated))
            }
        }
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

        override fun equals(other: Any?): Boolean = other is DoubleKey &&
            hash == other.hash &&
            refs.contentEquals(other.refs) &&
            normCoeffs.contentEquals(other.normCoeffs)
    }

    private class DoubleEntry(
        slot: Int,
        droppable: Boolean,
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
    ) : BucketEntry(slot, droppable)

    private fun canonicalizeDoubleRow(
        row: MatrixRow,
        slot: Int,
        droppable: Boolean,
        columns: MatrixColumns,
        scan: PresolveScan,
    ): Pair<DoubleKey, DoubleEntry>? {
        val n = row.size
        val source = row.inDoubles()
        val rawCoeffs = source.coeffs
        val rawLo = source.lower
        val rawHi = source.upper
        val lowerDiv = source.lowerDivisor
        val upperDiv = source.upperDivisor
        if (!lowerDiv.isFinite() || lowerDiv <= 0.0 || !upperDiv.isFinite() || upperDiv <= 0.0) return null
        var maxAbs = 0.0
        for (k in 0 until n) {
            scan.charge(workWeight)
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
        entries: MutableList<DoubleEntry>,
        scan: PresolveScan,
    ): Boolean {
        if (entries.size < 2) return true
        scan.charge(workWeight * entries.size)
        if (scan.poll()) return false

        return if (matrix.columns.relaxesRows) {
            reconcileDoubleBucketNumerical(matrix, key, entries, scan)
        } else {
            reconcileDoubleBucketExact(matrix, key, entries, scan)
        }
    }

    // Pure binary64 numerical parallel-row reconciliation: zero BigInt/BigFraction, preserves unscaled
    // MPS feasibility tolerance envelopes, and never falsely refutes bounds overlapping within slack.
    private fun reconcileDoubleBucketNumerical(
        matrix: PresolveMatrix,
        key: DoubleKey,
        entries: MutableList<DoubleEntry>,
        scan: PresolveScan,
    ): Boolean {
        val columns = matrix.columns
        val relTolZero = columns.relTolerance == 0.0

        // Step 1: Refute rows whose sides cross by more than their slack. Each side is a rounded binary64 quotient, so
        // a smaller crossing can come from scaling rows that agree in the source.
        var maxFeasLo = Double.NEGATIVE_INFINITY
        var maxFeasLoStrict = false
        var minFeasHi = Double.POSITIVE_INFINITY
        var minFeasHiStrict = false
        for (e in entries) {
            val eqSlack = columns.absTolerance * maxOf(1.0, 2.0 * e.absScale)
            if (e.hasLower) {
                val slack = if (e.lowerStrict) 0.0 else maxOf(e.lowerSlack, eqSlack)
                val eff = divDown(subDown(e.lower, slack), e.absScale)
                if (eff > maxFeasLo || (eff == maxFeasLo && e.lowerStrict && !maxFeasLoStrict)) {
                    maxFeasLo = eff
                    maxFeasLoStrict = e.lowerStrict
                }
            }
            if (e.hasUpper) {
                val slack = if (e.upperStrict) 0.0 else maxOf(e.upperSlack, eqSlack)
                val eff = divUp(addUp(e.upper, slack), e.absScale)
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

        // Step 2: Same-direction dominance across scales. A row reads its slack on its own scale, so the survivor must
        // be tighter with its slack too, or it would admit points the source check of the dropped row refuses. A
        // relative slack grows with the activity, which leaves no fixed band to compare across scales.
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

        for (idx in entries.indices.reversed()) {
            if (dropFlags[idx]) dropRow(matrix, entries, entries[idx], scan)
        }
        if (entries.size < 2) return !scan.stopped

        // Step 3: Fuse surviving droppable rows that share the exact same absScale. Rescaling a side into another row
        // would change the slack it is read with.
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
            // Sides crossing by less than Step 1 refutes form no interval; the rows stay apart for the LP to settle.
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

            val longRow = if (allSameLongRow) {
                tryMergeSameScaleLongRow(
                    key, survivor, group, hasLo, bestLo, bestLoStrict, hasHi, bestHi, bestHiStrict,
                )
            } else {
                null
            }
            val mergedRow = longRow ?: MatrixRow.ofDouble(
                refs = key.refs, coeffs = refOriented.copyOf(),
                lower = if (hasLo) bestLo else Double.NEGATIVE_INFINITY,
                upper = if (hasHi) bestHi else Double.POSITIVE_INFINITY,
                lowerStrict = bestLoStrict, upperStrict = bestHiStrict,
                activator = LinearRow.ALWAYS,
            )

            for (e in group) if (e !== survivor) dropRow(matrix, entries, e, scan)
            if (replaceRow(matrix, entries, survivor, mergedRow, scan)) {
                val updated = canonicalizeDoubleRow(mergedRow, survivor.slot, droppable = true, columns, scan)
                if (updated != null) {
                    entries.add(updated.second)
                    indexedSlots.put(survivor.slot, SlotRecord.Bucketed(doubleBuckets, key, updated.second))
                }
            }
        }
        return !scan.stopped
    }

    @Suppress("LongParameterList")
    private fun tryMergeSameScaleLongRow(
        key: DoubleKey,
        survivor: DoubleEntry,
        group: List<DoubleEntry>,
        hasLo: Boolean,
        bestLo: Double,
        bestLoStrict: Boolean,
        hasHi: Boolean,
        bestHi: Double,
        bestHiStrict: Boolean,
    ): MatrixRow? {
        val baseLong = survivor.originalRow as MatrixRow.LongRow
        val negBase = baseLong.coeffs[0] < 0L
        if (negBase && baseLong.coeffs.any { it == Long.MIN_VALUE }) return null
        val coeffsL = LongArray(baseLong.size) { k ->
            if (negBase) -baseLong.coeffs[k] else baseLong.coeffs[k]
        }
        var loLong = 0L
        var hiLong = 0L
        var loOk = !hasLo
        var hiOk = !hasHi
        for (e in group) {
            val lr = e.originalRow as MatrixRow.LongRow
            val negE = lr.coeffs[0] < 0L
            if (negE && lr.coeffs.any { it == Long.MIN_VALUE }) return null
            for (k in coeffsL.indices) {
                val oriented = if (negE) -lr.coeffs[k] else lr.coeffs[k]
                if (oriented != coeffsL[k]) return null
            }
            if (e.hasLower && e.lower == bestLo && e.lowerStrict == bestLoStrict) {
                if (negE && lr.upper == Long.MIN_VALUE) return null
                val raw = if (negE) -lr.upper else lr.lower
                if (!loOk || raw > loLong) {
                    loLong = raw
                    loOk = true
                }
            }
            if (e.hasUpper && e.upper == bestHi && e.upperStrict == bestHiStrict) {
                if (negE && lr.lower == Long.MIN_VALUE) return null
                val raw = if (negE) -lr.lower else lr.upper
                if (!hiOk || raw < hiLong) {
                    hiLong = raw
                    hiOk = true
                }
            }
        }
        val boundsOrdered = !hasLo || !hasHi ||
            loLong < hiLong || (loLong == hiLong && !bestLoStrict && !bestHiStrict)
        if (!loOk || !hiOk || !boundsOrdered) return null
        return MatrixRow.ofLong(
            refs = key.refs,
            coeffs = coeffsL,
            hasLower = hasLo,
            lower = loLong,
            hasUpper = hasHi,
            upper = hiLong,
            lowerStrict = bestLoStrict,
            upperStrict = bestHiStrict,
            activator = LinearRow.ALWAYS,
        )
    }

    // Equal sides resolve deterministically: a row that must stay wins, then the higher `rank`, then the smaller slot.
    private fun winsTie(a: DoubleEntry, b: DoubleEntry, rank: Int): Boolean = when {
        a.droppable != b.droppable -> b.droppable
        rank != 0 -> rank > 0
        else -> a.slot < b.slot
    }

    // Returns true if entry `a`'s upper side is at least as tight as `b`'s upper side in both nominal and slack bands.
    private fun dominatesUpperNumerical(a: DoubleEntry, b: DoubleEntry, relTolZero: Boolean): Boolean {
        if (a.absScale == b.absScale) {
            if (!relTolZero && !a.upperStrict && b.upperStrict) return false
            val tighter = a.upper < b.upper || (a.upper == b.upper && (a.upperStrict || !b.upperStrict))
            if (!tighter) return false
            val sameSlack = a.upperSlack == b.upperSlack
            val slackOk = when {
                a.upper == b.upper -> a.upperSlack < b.upperSlack || (sameSlack && (a.upperStrict || !b.upperStrict))
                sameSlack && relTolZero -> true
                else -> {
                    val aTolUp = addUp(a.upper, a.upperSlack)
                    val bTolDown = addDown(b.upper, b.upperSlack)
                    aTolUp < bTolDown || (aTolUp == bTolDown && (a.upperStrict || !b.upperStrict))
                }
            }
            if (!slackOk) return false
            if (a.upper == b.upper && sameSlack && a.upperStrict == b.upperStrict) {
                return winsTie(a, b, a.hasLower.compareTo(b.hasLower))
            }
            return true
        }
        if (!relTolZero) return false
        val aNomUp = divUp(a.upper, a.absScale)
        val bNomDown = divDown(b.upper, b.absScale)
        if (aNomUp > bNomDown) return false
        if (aNomUp == bNomDown && b.upperStrict && !a.upperStrict) return false
        val aTolUp = divUp(addUp(a.upper, a.upperSlack), a.absScale)
        val bTolDown = divDown(addDown(b.upper, b.upperSlack), b.absScale)
        if (aTolUp > bTolDown) return false
        if (aTolUp == bTolDown && b.upperStrict && !a.upperStrict) return false
        if (aNomUp == bNomDown && aTolUp == bTolDown && a.upperStrict == b.upperStrict) {
            return winsTie(a, b, a.absScale.compareTo(b.absScale))
        }
        return true
    }

    private fun dominatesLowerNumerical(a: DoubleEntry, b: DoubleEntry, relTolZero: Boolean): Boolean {
        if (a.absScale == b.absScale) {
            if (!relTolZero && !a.lowerStrict && b.lowerStrict) return false
            val tighter = a.lower > b.lower || (a.lower == b.lower && (a.lowerStrict || !b.lowerStrict))
            if (!tighter) return false
            val sameSlack = a.lowerSlack == b.lowerSlack
            val slackOk = when {
                a.lower == b.lower -> a.lowerSlack < b.lowerSlack || (sameSlack && (a.lowerStrict || !b.lowerStrict))
                sameSlack && relTolZero -> true
                else -> {
                    val aTolDown = subDown(a.lower, a.lowerSlack)
                    val bTolUp = subUp(b.lower, b.lowerSlack)
                    aTolDown > bTolUp || (aTolDown == bTolUp && (a.lowerStrict || !b.lowerStrict))
                }
            }
            if (!slackOk) return false
            if (a.lower == b.lower && sameSlack && a.lowerStrict == b.lowerStrict) {
                return winsTie(a, b, a.hasUpper.compareTo(b.hasUpper))
            }
            return true
        }
        if (!relTolZero) return false
        val aNomDown = divDown(a.lower, a.absScale)
        val bNomUp = divUp(b.lower, b.absScale)
        if (aNomDown < bNomUp) return false
        if (aNomDown == bNomUp && b.lowerStrict && !a.lowerStrict) return false
        val aTolDown = divDown(subDown(a.lower, a.lowerSlack), a.absScale)
        val bTolUp = divUp(subUp(b.lower, b.lowerSlack), b.absScale)
        if (aTolDown < bTolUp) return false
        if (aTolDown == bTolUp && b.lowerStrict && !a.lowerStrict) return false
        if (aNomDown == bNomUp && aTolDown == bTolUp && a.lowerStrict == b.lowerStrict) {
            return winsTie(a, b, a.absScale.compareTo(b.absScale))
        }
        return true
    }

    // Exact-mode DoubleRow reconciliation (!columns.relaxesRows): verifies exact proportionality via BigFraction,
    // intersects [lower, upper] exactly, refutes empty intersections, and merges proportional rows in place.
    private fun reconcileDoubleBucketExact(
        matrix: PresolveMatrix,
        key: DoubleKey,
        entries: MutableList<DoubleEntry>,
        scan: PresolveScan,
    ): Boolean {
        // Partition entries by exact normalized BigFraction direction (divided by leading oriented coeff c_0 > 0).
        val exactGroups = LinkedHashMap<List<BigFraction>, MutableList<Pair<DoubleEntry, BigFraction>>>()
        for (e in entries) {
            val c0 = BigFraction.ofDouble(e.orientedCoeffs[0]) ?: continue
            if (c0.signum() <= 0) continue
            val invC0 = c0.reciprocal()
            val ratios = List(e.orientedCoeffs.size) { k ->
                val ck = BigFraction.ofDouble(e.orientedCoeffs[k]) ?: return@reconcileDoubleBucketExact true
                ck * invC0
            }
            exactGroups.getOrPut(ratios) { ArrayList(2) }.add(e to c0)
        }

        for ((ratios, group) in exactGroups) {
            if (group.size < 2) continue
            val droppable = group.filter { (e, _) -> e.droppable }
            var best = ExactBounds.All
            var offered = ExactBounds.All
            for ((e, c0) in group) {
                val invC0 = c0.reciprocal()
                val bounds = ExactBounds(
                    if (e.hasLower) BigFraction.ofDouble(e.lower)?.let { it * invC0 } else null,
                    e.lowerStrict,
                    if (e.hasUpper) BigFraction.ofDouble(e.upper)?.let { it * invC0 } else null,
                    e.upperStrict,
                )
                best = best.intersect(bounds)
                if (!e.droppable) offered = offered.intersect(bounds)
            }
            if (best.isEmpty) {
                matrix.markInfeasible()
                return true
            }
            if (offered == best) {
                for ((e, _) in droppable) dropRow(matrix, entries, e, scan)
                continue
            }

            // Pick a droppable survivor; prefer one whose scale represents both bounds exactly as binary64.
            var keep = (droppable.minByOrNull { (e, _) -> e.slot } ?: continue).first
            var exactDoubleMerged: MatrixRow.DoubleRow? = null
            for ((e, c0) in droppable) {
                val loScaled = best.lower?.let { exactBinary64OrNull(it * c0) ?: continue }
                val hiScaled = best.upper?.let { exactBinary64OrNull(it * c0) ?: continue }
                keep = e
                exactDoubleMerged = MatrixRow.ofDouble(
                    refs = key.refs,
                    coeffs = e.orientedCoeffs.copyOf(),
                    lower = loScaled ?: Double.NEGATIVE_INFINITY,
                    upper = hiScaled ?: Double.POSITIVE_INFINITY,
                    lowerStrict = best.lowerStrict,
                    upperStrict = best.upperStrict,
                    activator = LinearRow.ALWAYS,
                )
                break
            }
            val mergedRow: MatrixRow = exactDoubleMerged ?: best.toRow(key.refs, ratios)

            for ((e, _) in droppable) if (e !== keep) dropRow(matrix, entries, e, scan)
            if (replaceRow(matrix, entries, keep, mergedRow, scan)) {
                when {
                    mergedRow is MatrixRow.DoubleRow -> {
                        val updated =
                            canonicalizeDoubleRow(mergedRow, keep.slot, droppable = true, matrix.columns, scan)
                        if (updated != null) {
                            entries.add(updated.second)
                            indexedSlots.put(keep.slot, SlotRecord.Bucketed(doubleBuckets, key, updated.second))
                        }
                    }
                    mergedRow.hasReals ->
                        canonicalizeExactRealRow(mergedRow, keep.slot, droppable = true, scan)
                            ?.let { indexedSlots.put(keep.slot, exactRealBuckets.add(it)) }
                    else -> {
                        val updated =
                            canonicalizeDiscreteIntegralRow(matrix, mergedRow, keep.slot, droppable = true, scan)
                        if (matrix.infeasible) return true
                        if (updated != null) indexedSlots.put(keep.slot, integralBuckets.add(updated))
                    }
                }
            }
        }
        return !scan.stopped
    }

    // --- Reified MatrixRow duplicate key ---

    private class ReifiedRowKey(private val row: MatrixRow) {
        private val hash: Int = run {
            var h = 31 * row.activator + row.refs.contentHashCode()
            h = 31 * h + row.lowerStrict.hashCode()
            h = 31 * h + row.upperStrict.hashCode()
            h = 31 * h + row.excluded.hashCode()
            when (row) {
                is MatrixRow.LongRow ->
                    31 * (31 * (31 * h + row.coeffs.contentHashCode()) + row.lower.hashCode()) + row.upper.hashCode()
                is MatrixRow.WideRow ->
                    31 * (31 * (31 * h + row.coeffs.contentHashCode()) + row.lower.hashCode()) + row.upper.hashCode()
                is MatrixRow.DoubleRow ->
                    31 * (31 * (31 * h + row.coeffs.contentHashCode()) + row.lower.hashCode()) + row.upper.hashCode()
            }
        }

        override fun hashCode(): Int = hash

        override fun equals(other: Any?): Boolean {
            if (other !is ReifiedRowKey || hash != other.hash) return false
            val a = row
            val b = other.row
            if (a.activator != b.activator || a.lowerStrict != b.lowerStrict || a.upperStrict != b.upperStrict ||
                a.excluded != b.excluded || a.lowerDivisor != b.lowerDivisor || a.upperDivisor != b.upperDivisor ||
                !a.refs.contentEquals(b.refs)
            ) return false
            return when (a) {
                is MatrixRow.LongRow ->
                    b is MatrixRow.LongRow && a.hasLower == b.hasLower && a.hasUpper == b.hasUpper &&
                        a.lower == b.lower && a.upper == b.upper && a.coeffs.contentEquals(b.coeffs)
                is MatrixRow.WideRow ->
                    b is MatrixRow.WideRow && a.lower == b.lower && a.upper == b.upper &&
                        a.coeffs.contentEquals(b.coeffs)
                is MatrixRow.DoubleRow ->
                    b is MatrixRow.DoubleRow && a.lower.toRawBits() == b.lower.toRawBits() &&
                        a.upper.toRawBits() == b.upper.toRawBits() && a.coeffs.contentEquals(b.coeffs)
            }
        }
    }

    companion object {
        private const val ABSENT_SLOT = -1
        private const val BOOL_VAR_MARK = 1L shl 40
        private const val REAL_VAR_MARK = 1L shl 41

        private fun addUp(a: Double, b: Double): Double {
            if (a == 0.0) return MatrixColumns.normalizeZero(b)
            if (b == 0.0) return MatrixColumns.normalizeZero(a)
            val s = MatrixColumns.normalizeZero(a + b)
            return when {
                s.isFinite() -> s.nextUp()
                s == Double.NEGATIVE_INFINITY && a.isFinite() && b.isFinite() -> -Double.MAX_VALUE
                else -> s
            }
        }

        private fun addDown(a: Double, b: Double): Double {
            if (a == 0.0) return MatrixColumns.normalizeZero(b)
            if (b == 0.0) return MatrixColumns.normalizeZero(a)
            val s = MatrixColumns.normalizeZero(a + b)
            return when {
                s.isFinite() -> s.nextDown()
                s == Double.POSITIVE_INFINITY && a.isFinite() && b.isFinite() -> Double.MAX_VALUE
                else -> s
            }
        }

        private fun subUp(a: Double, b: Double): Double = addUp(a, -b)

        private fun subDown(a: Double, b: Double): Double = addDown(a, -b)

        private fun divUp(num: Double, den: Double): Double {
            val q = MatrixColumns.normalizeZero(num / den)
            return if (isExactDoubleDivision(num, den, q)) q else q.nextUp()
        }

        private fun divDown(num: Double, den: Double): Double {
            val q = MatrixColumns.normalizeZero(num / den)
            return if (isExactDoubleDivision(num, den, q)) q else q.nextDown()
        }
    }
}
