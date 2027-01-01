package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.siftHeapDown
import com.eignex.util.collections.siftHeapUp
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal class AffineMatrixOptions(
    val objectiveIntVars: Set<Int> = emptySet(),
    val objective: LinearObjective? = null,
    val isFinite: Boolean = false,
    val capWide: Boolean = false,
)

internal object AffineSingletons {

    // Unified affine singleton elimination directly on PresolveMatrix, reading the shared occurrence index
    // and dirty cursors without constructing pass-private occurrence indexes.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        options: AffineMatrixOptions,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        val tuning = matrix.tuning
        val columns = matrix.columns
        if (matrix.numIntVars == 0) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }
        if (matrix.changeLog.unchangedSince(cursor, ints = true)) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        PresolveScan(control).use { scan ->
            if (scan.poll()) return MatrixPassResult.INTERRUPTED
            val activeObjective = options.objective ?: matrix.objective
            val objectiveRewrite = activeObjective?.let { AffineObjective(it, scan) }
            if (objectiveRewrite?.interrupted == true || scan.stopped) return MatrixPassResult.INTERRUPTED
            val objVars = IntHashSet().apply {
                if (objectiveRewrite == null) {
                    for (v in options.objectiveIntVars) add(v)
                    if (activeObjective != null) {
                        for (v in activeObjective.intCoefficientValues.indices) {
                            if (activeObjective.intCoefficientValues[v] != 0L) add(v)
                        }
                    }
                }
            }

            val state = MatrixAffineState(matrix)
            val defSlots = IntArrayList(0)
            for (slot in 0 until matrix.slotCount) {
                if (!matrix.isLive(slot)) continue
                scan.charge(1L)
                if (scan.poll()) return MatrixPassResult.INTERRUPTED
                val row = matrix.rowOrNull(slot) ?: continue
                if (isAffineDefinition(row, columns)) {
                    matrix.chargeRowRead(row, scan)
                    defSlots.add(slot)
                }
            }

            val eliminated = BooleanArray(matrix.numIntVars)
            val hasAnyHoles = if (options.isFinite) {
                (0 until matrix.numIntVars).any { columns.intDomainOrNull(it) != null }
            } else {
                false
            }
            val domainPivotable: ((Int, Int) -> Boolean)? = when {
                !options.isFinite -> { x: Int, _: Int ->
                    // Eliminating a binary column takes it from binary-column substitution, leaving a would-be
                    // pseudo-Boolean model hybrid, which costs it the lane.
                    columns.isIntClosed(x) && columns.intLower(x) <= columns.intUpper(x) &&
                        !columns.isIntBinary(x) && columns.intDomainOrNull(x) == null
                }
                hasAnyHoles -> { x: Int, partners: Int ->
                    partners == 1 || columns.intDomainOrNull(x) == null
                }
                else -> null
            }
            val pivotable: ((MatrixRow.LongRow, Int) -> Boolean)? =
                if (objectiveRewrite == null && domainPivotable == null) {
                    null
                } else {
                    { row, pivot ->
                        (objectiveRewrite?.permits(row, pivot) ?: true) &&
                            (domainPivotable?.invoke(Term.intVar(row.refs[pivot]), row.size - 1) ?: true)
                    }
                }

            val steps = ArrayList<RebuildStep>()
            val pivots = PivotScan(state, eliminated, objVars, options.capWide, pivotable, scan)
            val queue = PivotQueue(pivots, defSlots)
            while (!scan.poll() && !matrix.infeasible) {
                val cand = queue.next() ?: break
                if (domainBoundsOverflow(columns, cand)) {
                    objVars.add(cand.x)
                    queue.requeue(cand.defIdx)
                    continue
                }
                val replacement = objectiveRewrite?.let { checkNotNull(it.substitute(cand)) }
                val holed = options.isFinite && columns.intDomainOrNull(cand.x) != null
                val partnerDomain = if (holed) {
                    holedPivotPartner(columns, cand, scan, tuning.residueDomainSpanCap)
                } else {
                    null
                }
                if (scan.stopped) break
                if (holed && partnerDomain == null) {
                    objVars.add(cand.x)
                    queue.requeue(cand.defIdx)
                    continue
                }
                val foldCost = matrix.occurrences.intDegree(cand.x).toLong() * cand.termVars.size
                scan.charge(DEFAULT_PASS_WORK_WEIGHT * (1L + foldCost))
                if (cand.isAlias) state.alias(cand, scan) else state.fold(cand, scan)
                replacement?.invoke()
                if (partnerDomain != null && !matrix.infeasible) {
                    matrix.restrictIntDomain(cand.termVars[0], partnerDomain, scan)
                }
                eliminated[cand.x] = true
                steps.add(RebuildStep.AffineValue(cand.x, cand.constTerm, cand.termVars, cand.termCoeffs, 1L))
            }

            // Residue-class doubletons: finite mode only, because partner domain holes cannot be represented
            // in range-only declarations.
            objectiveRewrite?.protectRemaining(objVars)
            if (options.isFinite && !matrix.infeasible && !scan.poll()) {
                eliminateResidueDoubletons(matrix, state, defSlots, pivots, eliminated, steps, scan)
            }

            if (steps.isNotEmpty()) {
                matrix.pushRebuild(SourceRebuilds(steps.asReversed()))
                objectiveRewrite?.result()?.let { matrix.setObjective(it) }
            }
            val interrupted = scan.stopped
            if (!interrupted) {
                matrix.syncCursor(cursor)
            }
            return MatrixPassResult(
                changed = steps.isNotEmpty() || matrix.infeasible,
                infeasible = matrix.infeasible,
                interrupted = interrupted,
            )
        }
    }

    // What every search for a pivot reads. The caller adds to [eliminated] and [objectiveIntVars] between searches.
    private class PivotScan(
        val state: MatrixAffineState,
        val eliminated: BooleanArray,
        val objectiveIntVars: IntHashSet,
        val capWide: Boolean,
        private val pivotable: ((MatrixRow.LongRow, Int) -> Boolean)?,
        val scan: PresolveScan,
    ) {
        fun admits(row: MatrixRow.LongRow, index: Int): Boolean {
            val x = Term.intVar(row.refs[index])
            return !eliminated[x] && x !in objectiveIntVars && (pivotable == null || pivotable(row, index))
        }
    }

    // Cheapest fill-in first, by Markowitz count `(degree(x) - 1) * partners` (Markowitz, 1957).
    private class PivotQueue(
        private val pivots: PivotScan,
        private val defSlots: IntArrayList,
    ) {
        private val state = pivots.state
        private val matrix = state.matrix
        private val scan = pivots.scan
        private val entries = LongArrayList(defSlots.size)
        private var seeded = false
        private var promotionsQueued = 0

        fun next(): AffineCandidate? {
            if (!seeded) {
                for (k in 0 until defSlots.size) {
                    if (scan.poll()) return null
                    val id = defSlots[k]
                    val est = estimatedCost(id) ?: return null
                    push(est, id)
                }
                seeded = true
            }
            while (promotionsQueued < state.promoted.size) {
                if (scan.poll()) return null
                val id = state.promoted[promotionsQueued++]
                defSlots.add(id)
                val est = estimatedCost(id) ?: return null
                push(est, id)
            }
            while (entries.size > 0) {
                if (scan.poll()) return null
                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                val top = entries[0]
                val key = top ushr ID_BITS
                val id = popId()
                val cand = pivots.candidateInSlot(id)
                if (scan.stopped) return null
                if (cand == null) continue
                val cost = (matrix.occurrences.intDegree(cand.x) - 1).coerceAtLeast(0).toLong() * cand.termVars.size
                if (cost > key) {
                    push(cost, id)
                    continue
                }
                return cand
            }
            return null
        }

        fun requeue(slot: Int) {
            val est = estimatedCost(slot) ?: return
            push(est, slot)
        }

        private fun estimatedCost(id: Int): Long? {
            val row = state.readDefinition(id, scan) ?: return 0L
            var minDegree = Int.MAX_VALUE
            for (xi in 0 until row.size) {
                scan.charge(1L)
                if (scan.poll()) return null
                if (!pivots.admits(row, xi)) continue
                val degree = matrix.occurrences.intDegree(Term.intVar(row.refs[xi]))
                if (degree < minDegree) minDegree = degree
                val cx = row.coeffs[xi]
                if (cx == 1L || cx == -1L) return (degree - 1).coerceAtLeast(0).toLong() * (row.size - 1)
            }
            return if (minDegree == Int.MAX_VALUE) 0L else (minDegree - 1).coerceAtLeast(0).toLong() * (row.size - 1)
        }

        private fun push(cost: Long, id: Int) {
            entries.add((cost.coerceIn(0L, MAX_COST) shl ID_BITS) or id.toLong())
            siftHeapUp(entries.size - 1, { a, b -> entries[a] < entries[b] }, ::swap)
        }

        private fun popId(): Int {
            val top = entries[0]
            val last = entries.size - 1
            entries[0] = entries[last]
            entries.truncateTo(last)
            siftHeapDown(0, last, { a, b -> entries[a] < entries[b] }, ::swap)
            return (top and ID_MASK).toInt()
        }

        private fun swap(a: Int, b: Int) {
            val t = entries[a]
            entries[a] = entries[b]
            entries[b] = t
        }

        private companion object {
            const val ID_BITS = 32
            const val ID_MASK = 0xFFFFFFFFL
            const val MAX_COST = Int.MAX_VALUE.toLong()
        }
    }

    private val INT_RANGE = Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()

    private class ResidueCandidate(
        val defIdx: Int,
        val x: Int,
        val y: Int,
        val constTerm: Long,
        val coeffY: Long,
        val divisor: Long,
        val restrictedY: IntDomain,
    )

    private fun eliminateResidueDoubletons(
        matrix: PresolveMatrix,
        state: MatrixAffineState,
        defSlots: IntArrayList,
        pivots: PivotScan,
        eliminated: BooleanArray,
        steps: MutableList<RebuildStep>,
        scan: PresolveScan,
    ) {
        val columns = matrix.columns
        val queue = IntArrayDeque()
        val inQueue = Bits(matrix.slotCount)
        for (k in 0 until defSlots.size) {
            scan.charge(1L)
            if (scan.poll()) break
            val id = defSlots[k]
            if (matrix.isLive(id) && id < inQueue.size && !inQueue[id]) {
                inQueue.set(id)
                queue.addLast(id)
            }
        }
        while (queue.isNotEmpty() && !matrix.infeasible && !scan.poll()) {
            val di = queue.removeFirst()
            inQueue.clear(di)
            if (!matrix.isLive(di)) continue
            scan.charge(DEFAULT_PASS_WORK_WEIGHT)
            val r = pivots.residueCandidateInSlot(di)
            if (scan.stopped) break
            if (r == null) continue
            state.dropDefinition(r.defIdx, scan)
            matrix.restrictIntDomain(r.y, r.restrictedY, scan)
            eliminated[r.x] = true
            steps.add(RebuildStep.AffineValue(r.x, r.constTerm, intArrayOf(r.y), longArrayOf(r.coeffY), r.divisor))
            if (matrix.infeasible) continue
            matrix.occurrences.forEachIntSlot(r.y, matrix, scan) { slot ->
                if (slot < inQueue.size && !inQueue[slot] && isAffineDefinition(matrix.rowOrNull(slot), columns)) {
                    inQueue.set(slot)
                    queue.addLast(slot)
                }
                !scan.poll()
            }
        }
    }

    private fun PivotScan.residueCandidateInSlot(di: Int): ResidueCandidate? {
        val row = state.readDefinition(di, scan) ?: return null
        if (row.size != 2) return null
        val fBound = row.lower
        if (fBound == Long.MIN_VALUE || row.coeffs[0] == Long.MIN_VALUE || row.coeffs[1] == Long.MIN_VALUE) return null
        val matrix = state.matrix
        val columns = matrix.columns
        val residueSpanCap = matrix.tuning.residueDomainSpanCap
        for (xi in 0..1) {
            val x = Term.intVar(row.refs[xi])
            val y = Term.intVar(row.refs[1 - xi])
            val a = row.coeffs[xi]
            val b = row.coeffs[1 - xi]
            if (a == 0L || a == 1L || a == -1L || eliminated[x] || eliminated[y] || x == y) continue
            if (x in objectiveIntVars || y in objectiveIntVars) continue
            if (matrix.occurrences.intDegree(x) != 1) continue
            val domY = columns.closedIntDomainOrNull(y) ?: continue
            val domX = columns.closedIntDomainOrNull(x) ?: continue
            val span = domY.max - domY.min
            if (span < 0L || span > residueSpanCap) continue
            val restricted = restrictPartnerDomain(domY, domX, a, b, fBound, scan) ?: continue
            return ResidueCandidate(
                defIdx = di,
                x = x,
                y = y,
                constTerm = fBound,
                coeffY = -b,
                divisor = a,
                restrictedY = restricted,
            )
        }
        return null
    }

    private fun holedPivotPartner(
        columns: MatrixColumns,
        c: AffineCandidate,
        scan: PresolveScan,
        residueSpanCap: Long,
    ): IntDomain? {
        if (c.termVars.size != 1) return null
        val domY = columns.closedIntDomainOrNull(c.termVars[0]) ?: return null
        val domX = columns.closedIntDomainOrNull(c.x) ?: return null
        val span = domY.max - domY.min
        if (span < 0L || span > residueSpanCap) return null
        return restrictPartnerDomain(domY, domX, 1L, -c.termCoeffs[0], c.constTerm, scan)
    }

    private fun restrictPartnerDomain(
        domY: IntDomain,
        domX: IntDomain,
        a: Long,
        b: Long,
        c: Long,
        scan: PresolveScan,
    ): IntDomain? {
        val valid = LongArrayList()
        for (y in domY.min..domY.max) {
            scan.charge(1L)
            if (scan.poll()) return null
            if (y !in domY) continue
            val num = try {
                subExact(c, mulExact(b, y))
            } catch (_: CheckedLongOverflowException) {
                // A wide numerator can still yield a representable quotient. Keep
                // the defining equality instead of treating this value as impossible.
                return null
            }
            if (num % a != 0L) continue
            val x = num / a
            if (x in domX) valid.add(y)
        }
        if (valid.isEmpty()) return null
        var d = domY.withMinAtLeast(valid[0]).withMaxAtMost(valid.last())
        val keep = LongHashSet()
        valid.forEach { keep.add(it) }
        for (y in valid[0]..valid.last()) {
            scan.charge(1L)
            if (scan.poll()) return null
            if (y !in keep && y in d) d = d.excludeValue(y)
        }
        return d
    }

    internal class AffineCandidate(
        val defIdx: Int,
        val x: Int,
        val constTerm: Long,
        val termVars: IntArray,
        val termCoeffs: LongArray,
        val isAlias: Boolean,
    )

    private fun PivotScan.candidateInSlot(di: Int): AffineCandidate? {
        val matrix = state.matrix
        val tuning = matrix.tuning
        val row = state.readDefinition(di, scan) ?: return null
        scan.charge(DEFAULT_PASS_WORK_WEIGHT * row.size)
        for (xi in 0 until row.size) {
            if (scan.poll()) return null
            val x = Term.intVar(row.refs[xi])
            val cx = row.coeffs[xi]
            if (cx == Long.MIN_VALUE || !admits(row, xi)) continue
            val isUnit = cx == 1L || cx == -1L
            if (!isUnit && !dividesAllPartnersAndBound(row, xi)) continue
            if (!isUnit && matrix.occurrences.intDegree(x) != 1) continue
            val termVars = IntArray(row.size - 1)
            val termCoeffs = LongArray(row.size - 1)
            var w = 0
            var invalidPartner = false
            for (j in 0 until row.size) {
                if (j == xi) continue
                val y = Term.intVar(row.refs[j])
                val cy = row.coeffs[j]
                if (eliminated[y] || cy == Long.MIN_VALUE) {
                    invalidPartner = true
                    break
                }
                termVars[w] = y
                termCoeffs[w] = -cy / cx
                w++
            }
            if (invalidPartner) continue
            val constTerm = row.lower / cx
            val isAlias = termVars.size == 1 && termCoeffs[0] == 1L && constTerm == 0L
            if (isAlias && (
                    state.aliasOverflowsLong(di, x, termVars[0], scan) ||
                        !state.aliasPreservesTolerance(di, x, termVars[0], scan)
                    )
            ) {
                continue
            }
            if (!isAlias) {
                if (state.anyOtherLinearAtAbsorbCap(di, x)) continue
                val deg = matrix.occurrences.intDegree(x)
                if (capWide && (deg - 1).toLong() * termVars.size > tuning.affineWideFillIn) continue
                if (state.foldOverflowsLong(di, x, termVars, termCoeffs, constTerm, scan) ||
                    !state.foldPreservesTolerance(di, x, termVars, termCoeffs, scan)
                ) {
                    continue
                }
            }
            val singlePartnerSubstitutable = !isAlias && termVars.size == 1 &&
                termCoeffs[0] in INT_RANGE && constTerm in INT_RANGE &&
                state.otherOccurrencesAffineSubstitutable(
                    di, x, termCoeffs[0].toInt(), constTerm.toInt(), termVars[0], scan,
                )
            if (isAlias || state.otherOccurrencesAllLinear(di, x, scan) || singlePartnerSubstitutable) {
                return AffineCandidate(di, x, constTerm, termVars, termCoeffs, isAlias)
            }
        }
        return null
    }

    private fun dividesAllPartnersAndBound(row: MatrixRow.LongRow, xi: Int): Boolean {
        val cx = row.coeffs[xi]
        if (cx == 0L) return false
        if (row.lower % cx != 0L) return false
        for (j in 0 until row.size) if (j != xi && row.coeffs[j] % cx != 0L) return false
        return true
    }

    private fun domainBoundsOverflow(columns: MatrixColumns, c: AffineCandidate): Boolean = try {
        if (columns.hasIntUpper(c.x)) subExact(columns.intUpper(c.x), c.constTerm)
        if (columns.hasIntLower(c.x)) subExact(columns.intLower(c.x), c.constTerm)
        false
    } catch (_: CheckedLongOverflowException) {
        true
    }
}
