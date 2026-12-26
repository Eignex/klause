package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.SparseRegular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.presolve.DEFAULT_PASS_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class StructuralReductionResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
    val clippedDeclarations: Boolean = false,
)

internal object StructuralReduction {

    // Applies Factor.structuralReduce directly on PresolveMatrix. After round 1, visits only dirty
    // slots and non-Clause slots incident to changed integer columns (zero visits on unchanged rounds).
    // Handles both non-linear factor slots and MatrixRow slots whose origin may structurally reduce
    // (Cardinality, PseudoBoolean, or custom Factors).
    fun reduceOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        isFinite: Boolean,
        control: ExecutionControl = ExecutionControl.Never,
    ): StructuralReductionResult {
        if (matrix.infeasible) {
            return StructuralReductionResult(changed = false, infeasible = true, interrupted = false)
        }
        if (matrix.numBoolVars == 0 && matrix.numIntVars == 0 && matrix.liveNonLinearCount == 0) {
            matrix.syncCursor(cursor)
            return StructuralReductionResult(changed = false, infeasible = false, interrupted = false)
        }
        if (matrix.changeLog.unchangedSince(cursor, ints = true)) {
            return StructuralReductionResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) {
            return StructuralReductionResult(changed = false, infeasible = false, interrupted = true)
        }

        val savedCursor = cursor.copy()
        return PresolveScan(control).use { scan ->
            if (scan.poll()) {
                return@use StructuralReductionResult(changed = false, infeasible = false, interrupted = true)
            }
            val initialSlotCount = matrix.slotCount
            val candidateSlots: IntArray?
            if (!cursor.hasVisitedSlots) {
                candidateSlots = null
            } else {
                val seen = IntHashSet()
                val collected = IntArrayList()
                val dirtySlots = matrix.drainChangedSlots(cursor, scan)
                for (slot in dirtySlots) {
                    if (seen.add(slot)) collected.add(slot)
                }
                val dirtyInts = matrix.drainChangedIntCols(cursor, scan)
                for (v in dirtyInts) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return@use StructuralReductionResult(changed = false, infeasible = false, interrupted = true)
                    }
                    matrix.occurrences.forEachIntSlot(v, matrix, scan) { slot ->
                        if (matrix.factorOrNull(slot) !is Clause && seen.add(slot)) {
                            collected.add(slot)
                        }
                        true
                    }
                }
                if (collected.isEmpty()) {
                    matrix.syncCursor(cursor)
                    return@use StructuralReductionResult(changed = false, infeasible = false, interrupted = false)
                }
                candidateSlots = collected.toIntArray().also { it.sort() }
            }

            val workWeight = DEFAULT_PASS_WORK_WEIGHT
            var domains: Array<IntDomain>? = null
            var clippedDeclarations = false
            var changed = false
            var interrupted = false

            fun ensureDomains(): Array<IntDomain>? {
                domains?.let { return it }
                val n = matrix.numIntVars
                val arr = Array(n) { v ->
                    if (!visit(scan, workWeight)) {
                        interrupted = true
                        return null
                    }
                    val dom = matrix.columns.closedIntDomainOrNull(v)
                    if (dom == null && matrix.columns.isIntClosed(v)) {
                        matrix.markInfeasible()
                        return null
                    }
                    if (!isFinite && dom != null && !clippedDeclarations) {
                        val declared = matrix.source.intDomainOrNull(v)
                        if (declared != null && dom !== declared) clippedDeclarations = true
                    }
                    dom ?: OPEN_PLACEHOLDER
                }
                domains = arr
                return arr
            }

            val total = candidateSlots?.size ?: initialSlotCount
            slotLoop@ for (idx in 0 until total) {
                val slot = candidateSlots?.get(idx) ?: idx
                if (!matrix.isLive(slot)) continue
                val target: Factor
                if (matrix.isNonLinear(slot)) {
                    val f = matrix.factorOrNull(slot) ?: continue
                    if (!visit(scan, workWeight)) {
                        interrupted = true
                        break@slotLoop
                    }
                    if (f is Clause) continue
                    target = f
                } else {
                    val origin = matrix.originOrNull(slot)
                    if (origin == null || isPlainLinearOrigin(origin)) continue
                    if (!visit(scan, workWeight)) {
                        interrupted = true
                        break@slotLoop
                    }
                    target = origin
                }
                if (target is Reified) {
                    when (ReifiedGlobalExpansion.expandOnMatrix(matrix, slot, target, scan)) {
                        ExpansionOutcome.EXPANDED -> changed = true
                        ExpansionOutcome.SKIPPED -> Unit
                        ExpansionOutcome.INTERRUPTED -> {
                            interrupted = true
                            break@slotLoop
                        }
                    }
                    continue
                }
                if (target is BinPacking || target is ConflictTable || target is SparseRegular) {
                    when (CompactFactorExpansion.expandOnMatrix(matrix, slot, target, scan)) {
                        ExpansionOutcome.EXPANDED -> {
                            changed = true
                            if (matrix.infeasible) {
                                matrix.syncCursor(cursor)
                                return@use StructuralReductionResult(
                                    changed = true,
                                    infeasible = true,
                                    interrupted = false,
                                )
                            }
                        }
                        ExpansionOutcome.SKIPPED -> Unit
                        ExpansionOutcome.INTERRUPTED -> {
                            interrupted = true
                            break@slotLoop
                        }
                    }
                    continue
                }
                var allClosed = true
                for (v in target.intVars) {
                    if (!visit(scan, workWeight)) {
                        interrupted = true
                        break@slotLoop
                    }
                    if (!matrix.columns.isIntClosed(v)) allClosed = false
                }
                for (v in target.boolVars) {
                    if (!visit(scan, workWeight)) {
                        interrupted = true
                        break@slotLoop
                    }
                }
                if (!allClosed) continue
                val doms = ensureDomains()
                if (matrix.infeasible) {
                    matrix.syncCursor(cursor)
                    return@use StructuralReductionResult(changed = true, infeasible = true, interrupted = false)
                }
                if (doms == null || interrupted) {
                    interrupted = true
                    break@slotLoop
                }
                val rawReduction = when (target) {
                    is Table -> target.structuralReduce(doms, scan)
                    is Mdd -> target.structuralReduce(doms, scan)
                    else -> target.structuralReduce(doms)
                }
                if (scan.poll()) {
                    interrupted = true
                    break@slotLoop
                }
                val reduction = rawReduction as? FactorReduction.Rewrite ?: continue
                if (!completeRewrite(reduction, scan, workWeight)) {
                    interrupted = true
                    break@slotLoop
                }
                if (target is PseudoBoolean &&
                    matrix.isRow(slot) &&
                    reduction.replacement.size == 1 &&
                    reduction.replacement[0] is Cardinality &&
                    reduction.tightenedBounds.isEmpty()
                ) {
                    val card = reduction.replacement[0] as Cardinality
                    matrix.replaceRow(
                        slot = slot,
                        newRow = PresolveMatrixCodec.rowFromCardinality(card),
                        foldSingleVar = false,
                        control = scan,
                        origin = card,
                    )
                } else {
                    val wasImplied = matrix.isImplied(slot)
                    matrix.tombstone(slot, scan)
                    for (rep in reduction.replacement) {
                        PresolveMatrixCodec.ingestFactor(
                            matrix = matrix,
                            factor = rep,
                            isImplied = wasImplied,
                            scan = scan,
                            foldSingleVar = false,
                            markAsModified = true,
                        )
                    }
                    for ((v, range) in reduction.tightenedBounds) {
                        val lo = range.first.toLong()
                        val hi = range.last.toLong()
                        if (lo > hi) {
                            matrix.markInfeasible()
                            matrix.syncCursor(cursor)
                            return@use StructuralReductionResult(changed = true, infeasible = true, interrupted = false)
                        }
                        matrix.tightenIntLower(v, lo, scan)
                        matrix.tightenIntUpper(v, hi, scan)
                        if (matrix.infeasible) {
                            matrix.syncCursor(cursor)
                            return@use StructuralReductionResult(changed = true, infeasible = true, interrupted = false)
                        }
                        doms[v] = matrix.columns.closedIntDomainOrNull(v) ?: OPEN_PLACEHOLDER
                    }
                }
                changed = true
            }

            if (interrupted) {
                cursor.restoreFrom(savedCursor)
            } else {
                matrix.syncCursor(cursor)
            }
            StructuralReductionResult(
                changed = changed,
                infeasible = matrix.infeasible,
                interrupted = interrupted,
                clippedDeclarations = clippedDeclarations,
            )
        }
    }

    private fun isPlainLinearOrigin(factor: Factor): Boolean =
        factor is Linear ||
            factor is ReifiedPseudoBoolean || factor is ReifiedCardinality || factor is ExactSearchRow

    private val OPEN_PLACEHOLDER = IntDomain(0, 0)

    private fun completeRewrite(
        reduction: FactorReduction.Rewrite,
        cancellation: PresolveScan,
        workWeight: Long,
    ): Boolean {
        for (factor in reduction.replacement) {
            if (!visit(cancellation, workWeight)) return false
            for (v in factor.intVars) if (!visit(cancellation, workWeight)) return false
            for (v in factor.boolVars) if (!visit(cancellation, workWeight)) return false
        }
        for (bound in reduction.tightenedBounds) if (!visit(cancellation, workWeight)) return false
        return !cancellation()
    }

    private fun visit(cancellation: PresolveScan, workWeight: Long): Boolean {
        if (cancellation.poll()) return false
        cancellation.charge(workWeight)
        return !cancellation.poll()
    }
}
