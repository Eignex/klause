package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.RealLinearInterval
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.arithmetic.ReifiedRealLinear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.retainsStructure
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.pipeline.ExactSearchRow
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
        preserveStructure: Boolean = false,
        control: ExecutionControl = ExecutionControl.Never,
    ): StructuralReductionResult {
        if (matrix.infeasible) {
            return StructuralReductionResult(changed = false, infeasible = true, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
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

            var domains: Array<IntDomain>? = null
            var clippedDeclarations = false
            var changed = false
            var interrupted = false

            fun ensureDomains(): Array<IntDomain>? {
                domains?.let { return it }
                val n = matrix.numIntVars
                val arr = Array(n) { v ->
                    if (!visit(scan)) {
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
                    if (!visit(scan)) {
                        interrupted = true
                        break@slotLoop
                    }
                    if (f is Clause) continue
                    target = f
                } else {
                    val origin = matrix.originOrNull(slot)
                    if (origin == null || isPlainLinearOrigin(origin)) continue
                    if (!visit(scan)) {
                        interrupted = true
                        break@slotLoop
                    }
                    target = origin
                }
                if (preserveStructure && target.retainsStructure(matrix.source, scan)) continue
                var allClosed = true
                for (v in target.intVars) {
                    if (!visit(scan)) {
                        interrupted = true
                        break@slotLoop
                    }
                    if (!matrix.columns.isIntClosed(v)) allClosed = false
                }
                for (v in target.boolVars) {
                    if (!visit(scan)) {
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
                val reduction = target.structuralReduce(doms) as? FactorReduction.Rewrite ?: continue
                if (!completeRewrite(reduction, scan)) {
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
        factor is Linear || factor is ExactLinear || factor is ExactLinearInterval ||
            factor is RealLinearInterval || factor is ReifiedLinear || factor is ReifiedRealLinear ||
            factor is ReifiedPseudoBoolean || factor is ReifiedCardinality || factor is ExactSearchRow

    // `Factor.structuralReduce` is solution-set exact by contract, so the pass preserves the solution set.
    fun reduce(
        problem: BakedProblem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        preserveStructure: Boolean = false,
    ): PassDelta = PresolveScan(cancellation).use { scan ->
        val root = problem.rootIntDomainsInPlace
        var narrowed: Array<IntDomain>? = null
        val rewrites = reduceWithin(problem, ColumnRanges.of(root), root, scan, preserveStructure) { v, range ->
            val current = narrowed?.get(v) ?: root[v]
            val lo = range.first.toLong()
            val hi = range.last.toLong()
            if (lo > current.max || hi < current.min || lo > hi) return@reduceWithin false
            val aboveLower = current.withMinAtLeast(lo)
            if (hi < aboveLower.min) return@reduceWithin false
            val next = aboveLower.withMaxAtMost(hi)
            if (next !== current) (narrowed ?: root.copyOf().also { narrowed = it })[v] = next
            true
        }
        PassDelta(rewrites.droppedIndices, rewrites.addedFactors, narrowed, infeasible = rewrites.infeasible)
    }

    fun reduceSource(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        preserveStructure: Boolean = false,
    ): SourceDelta = PresolveScan(cancellation).use { scan ->
        if (scan()) return@use SourceDelta()
        val ranges = ColumnRanges.of(problem.declaredIntDomains)
        var clippedDeclarations = false
        val domains = Array(problem.numIntVars) { v ->
            if (!visit(scan)) return@use SourceDelta()
            val domain = ranges.domainOrNull(v)
            if (domain == null && ranges.isClosed(v)) return@use SourceDelta(infeasible = true)
            if (domain != null && !clippedDeclarations) {
                val declared = problem.intDomainOrNull(v)
                clippedDeclarations = declared != null && domain !== declared
            }
            domain ?: OPEN_PLACEHOLDER
        }
        var tightening: IntBounds.Tightening? = null
        val rewrites = reduceWithin(problem, ranges, domains, scan, preserveStructure) { v, range ->
            val target = tightening ?: problem.intBounds.tightening().also { tightening = it }
            target.atLeast(v, range.first.toLong())
            target.atMost(v, range.last.toLong())
            true
        }
        val proved = tightening?.build() ?: when {
            // A rewrite can consume a condition implied by the clipped value set. Retain the clipping
            // in the declarations handed to a finite bake.
            clippedDeclarations && !rewrites.isEmpty -> problem.intBounds
            else -> return@use rewrites
        }
        SourceDelta(rewrites.droppedIndices, rewrites.addedFactors, proved)
    }

    private fun interface TightenBounds {
        fun apply(column: Int, range: IntRange): Boolean
    }

    private fun reduceWithin(
        problem: Problem,
        ranges: ColumnRanges,
        domains: Array<IntDomain>,
        cancellation: PresolveScan,
        preserveStructure: Boolean,
        tighten: TightenBounds,
    ): SourceDelta {
        if (cancellation()) return SourceDelta()
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        factorLoop@ for ((i, f) in problem.factors.withIndex()) {
            if (!visit(cancellation)) break
            // Clause is final and inherits the unchanged hook.
            if (f is Clause || (preserveStructure && f.retainsStructure(problem, cancellation))) continue
            var allClosed = true
            for (v in f.intVars) {
                if (!visit(cancellation)) break@factorLoop
                if (!ranges.isClosed(v)) allClosed = false
            }
            for (v in f.boolVars) if (!visit(cancellation)) break@factorLoop
            // Passing an invented endpoint to the hook could make a factor appear vacuous.
            if (!allClosed) continue
            val reduction = f.structuralReduce(domains) as? FactorReduction.Rewrite ?: continue
            if (!completeRewrite(reduction, cancellation)) break
            dropped.add(i)
            added.addAll(reduction.replacement)
            for ((v, range) in reduction.tightenedBounds) {
                if (!tighten.apply(v, range)) return SourceDelta(infeasible = true)
            }
        }
        return SourceDelta(dropped.toIntArray(), added)
    }

    private val OPEN_PLACEHOLDER = IntDomain(0, 0)

    private fun completeRewrite(reduction: FactorReduction.Rewrite, cancellation: PresolveScan): Boolean {
        for (factor in reduction.replacement) {
            if (!visit(cancellation)) return false
            for (v in factor.intVars) if (!visit(cancellation)) return false
            for (v in factor.boolVars) if (!visit(cancellation)) return false
        }
        for (bound in reduction.tightenedBounds) if (!visit(cancellation)) return false
        return !cancellation()
    }

    private fun visit(cancellation: PresolveScan): Boolean {
        if (cancellation.poll()) return false
        cancellation.charge(STRUCTURAL_WORK_WEIGHT)
        return !cancellation.poll()
    }

    // Every factor is charged; hook candidates also pay for their columns.
    private const val STRUCTURAL_WORK_WEIGHT = 10L
}
