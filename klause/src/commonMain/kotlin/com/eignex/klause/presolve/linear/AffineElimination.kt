package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.AffinePivotOrder
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SharedIntOccurrence
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.asSampleLift
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal class AffineMatrixOptions(
    val objectiveIntVars: Set<Int> = emptySet(),
    val objective: LinearObjective? = null,
    val isFinite: Boolean = false,
    val capWide: Boolean = false,
    val pivotOrder: AffinePivotOrder = AffinePivotOrder.MARKOWITZ,
    val preserveStructure: Boolean = false,
    val maxFactors: Int = AFFINE_DEFAULT_MAX_FACTORS,
)

internal class AffineMatrixResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

private const val AFFINE_DEFAULT_MAX_FACTORS = 1_000_000

internal object AffineSingletons {

    // Unified affine singleton elimination directly on PresolveMatrix, reading the shared occurrence index
    // and dirty cursors without constructing pass-private occurrence indexes.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        options: AffineMatrixOptions,
        control: ExecutionControl = ExecutionControl.Never,
    ): AffineMatrixResult {
        if (matrix.infeasible) return AffineMatrixResult(changed = false, infeasible = true, interrupted = false)
        val columns = matrix.columns
        // Positive feasibility tolerance relaxing integer rows invalidates exact equality substitution.
        if (matrix.numIntVars == 0 || columns.semantics.relaxesRows(0)) {
            matrix.syncCursor(cursor)
            return AffineMatrixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (matrix.liveSlotCount > options.maxFactors) {
            matrix.syncCursor(cursor)
            return AffineMatrixResult(changed = false, infeasible = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
            matrix.syncCursor(cursor)
            return AffineMatrixResult(changed = false, infeasible = false, interrupted = false)
        }

        PresolveScan(control).use { scan ->
            if (scan.poll()) return AffineMatrixResult(changed = false, infeasible = false, interrupted = true)
            val activeObjective = options.objective ?: matrix.objective
            val objectiveRewrite = activeObjective?.takeUnless { columns.semantics.relaxesFeasibility }
                ?.let { AffineObjective(it, scan) }
            if (objectiveRewrite?.interrupted == true || scan.stopped) {
                return AffineMatrixResult(changed = false, infeasible = false, interrupted = true)
            }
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
            if (options.preserveStructure) {
                val protected = protectedStructureColumnsOnMatrix(matrix, scan)
                    ?: return AffineMatrixResult(changed = false, infeasible = false, interrupted = true)
                protected.forEach { objVars.add(it) }
            }

            val state = MatrixAffineState.build(matrix, options.pivotOrder == AffinePivotOrder.REWRITE_COST, scan)
                ?: return AffineMatrixResult(changed = false, infeasible = false, interrupted = true)

            val eliminated = BooleanArray(matrix.numIntVars)
            val hasAnyHoles = if (options.isFinite) {
                (0 until matrix.numIntVars).any { columns.intDomainOrNull(it) != null }
            } else {
                false
            }
            val domainPivotable: ((Int, Int) -> Boolean)? = when {
                !options.isFinite -> { x: Int, _: Int ->
                    columns.isIntClosed(x) && columns.intLower(x) <= columns.intUpper(x) &&
                        !(columns.intLower(x) == 0L && columns.intUpper(x) == 1L) &&
                        columns.intDomainOrNull(x) == null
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

            val subs = ArrayList<AffineSub>()
            val order = AffinePivotOrders.new(
                options.pivotOrder, state, eliminated, objVars, options.capWide, pivotable, scan,
            )
            var fillIn = 0L
            while (!scan.poll() && !matrix.infeasible) {
                val cand = order.next() ?: break
                if (domainBoundsOverflow(columns, cand)) {
                    objVars.add(cand.x)
                    order.onRejected(cand.defIdx)
                    continue
                }
                val replacement = objectiveRewrite?.let { checkNotNull(it.substitute(cand)) }
                val holed = options.isFinite && columns.intDomainOrNull(cand.x) != null
                val partnerDomain = if (holed) holedPivotPartner(columns, cand, scan) else null
                if (scan.stopped) break
                if (holed && partnerDomain == null) {
                    objVars.add(cand.x)
                    order.onRejected(cand.defIdx)
                    continue
                }
                val foldCost = state.degreeOf(cand.x).toLong() * cand.termVars.size
                scan.charge(AFFINE_WORK_WEIGHT * (1L + foldCost))
                fillIn += foldCost
                val minTouched = if (cand.isAlias) state.alias(cand, scan) else state.fold(cand, scan)
                order.onFolded(minTouched)
                replacement?.invoke()
                if (partnerDomain != null && !matrix.infeasible) {
                    matrix.restrictIntDomain(cand.termVars[0], partnerDomain, scan)
                }
                eliminated[cand.x] = true
                subs.add(AffineSub(cand.x, cand.constTerm, cand.termVars, cand.termCoeffs))
                if (fillIn > AFFINE_FILL_IN_BUDGET) break
            }

            // Residue-class doubletons: finite mode only, because partner domain holes cannot be represented
            // in range-only declarations.
            objectiveRewrite?.protectRemaining(objVars)
            while (options.isFinite && !matrix.infeasible && !scan.poll()) {
                val r = findResidueCandidate(state, eliminated, objVars, scan) ?: break
                state.dropDefinition(r.defIdx, scan)
                matrix.restrictIntDomain(r.y, r.restrictedY, scan)
                eliminated[r.x] = true
                subs.add(AffineSub(r.x, r.constTerm, intArrayOf(r.y), longArrayOf(r.coeffY), divisor = r.divisor))
            }

            if (subs.isNotEmpty()) {
                matrix.pushRebuild(subs.asRebuilds())
                objectiveRewrite?.result()?.let { matrix.setObjective(it) }
            }
            val interrupted = scan.stopped
            if (!interrupted) {
                matrix.syncCursor(cursor)
            }
            return AffineMatrixResult(
                changed = subs.isNotEmpty() || matrix.infeasible,
                infeasible = matrix.infeasible,
                interrupted = interrupted,
            )
        }
    }

    // Standalone finite entry point delegating to the PresolveMatrix implementation.
    @Suppress("UnusedParameter")
    fun eliminateAffineSingletons(
        problem: BakedProblem,
        objectiveIntVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        sharedIntOcc: SharedIntOccurrence? = null,
        capWide: Boolean = false,
        incrementalTouchedVars: IntArray? = null,
        maxFactors: Int = AFFINE_DEFAULT_MAX_FACTORS,
        pivotOrder: AffinePivotOrder = AffinePivotOrder.MARKOWITZ,
        objective: LinearObjective? = null,
        preserveStructure: Boolean = false,
    ): PassDelta {
        if (problem.numIntVars == 0 || problem.factors.size > maxFactors) return PassDelta()
        if (problem.semantics.relaxesRows(0)) return PassDelta()
        val matrix = PresolveMatrixCodec.loadFinite(
            problem, objective = objective, control = cancellation, foldSingleVar = false,
        ) ?: return PassDelta()
        val result = eliminateOnMatrix(
            matrix,
            matrix.newCursor(),
            AffineMatrixOptions(
                objectiveIntVars = objectiveIntVars,
                objective = objective,
                isFinite = true,
                capWide = capWide,
                pivotOrder = pivotOrder,
                preserveStructure = preserveStructure,
                maxFactors = maxFactors,
            ),
            cancellation,
        )
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return extractStandaloneFiniteDelta(problem, matrix, objective)
    }

    // Standalone source entry point delegating to the PresolveMatrix implementation.
    fun eliminateSourceAffineSingletons(
        problem: Problem,
        objectiveIntVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        maxFactors: Int = AFFINE_DEFAULT_MAX_FACTORS,
        pivotOrder: AffinePivotOrder = AffinePivotOrder.MARKOWITZ,
        objective: LinearObjective? = null,
        preserveStructure: Boolean = false,
    ): SourceDelta {
        if (problem.numIntVars == 0 || problem.factors.size > maxFactors) return SourceDelta()
        if (problem.semantics.relaxesRows(0)) return SourceDelta()
        val matrix = PresolveMatrixCodec.load(
            problem, objective = objective, control = cancellation, foldSingleVar = false,
        ) ?: return SourceDelta()
        val result = eliminateOnMatrix(
            matrix,
            matrix.newCursor(),
            AffineMatrixOptions(
                objectiveIntVars = objectiveIntVars,
                objective = objective,
                isFinite = false,
                capWide = false,
                pivotOrder = pivotOrder,
                preserveStructure = preserveStructure,
                maxFactors = maxFactors,
            ),
            cancellation,
        )
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return extractStandaloneSourceDelta(problem, matrix, objective)
    }

    private fun extractStandaloneFiniteDelta(
        problem: BakedProblem,
        matrix: PresolveMatrix,
        initialObjective: LinearObjective?,
    ): PassDelta {
        val origCount = problem.factors.size
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
                continue
            }
            val factor = matrix.factorOrNull(slot)
            if (factor != null) {
                if (factor !== problem.factors[slot]) {
                    dropped.add(slot)
                    added.add(factor)
                }
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin === problem.factors[slot]) continue
            val row = checkNotNull(matrix.rowOrNull(slot))
            dropped.add(slot)
            added.addAll(PresolveMatrixCodec.materializeRow(row))
        }
        for (slot in origCount until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            matrix.factorOrNull(slot)?.let {
                added.add(it)
                continue
            }
            matrix.rowOrNull(slot)?.let { added.addAll(PresolveMatrixCodec.materializeRow(it)) }
        }
        val curDomains = problem.rootIntDomainsInPlace
        var domains: Array<IntDomain>? = null
        for (v in curDomains.indices) {
            val next = matrix.columns.closedIntDomainOrNull(v) ?: continue
            val prev = curDomains[v]
            if (next.min != prev.min || next.max != prev.max || next.holeCount != prev.holeCount ||
                (next.holeCount > 0L && next != prev)
            ) {
                (domains ?: curDomains.copyOf().also { domains = it })[v] = next
            }
        }
        val rebuild = matrix.composedRebuilds()
        return PassDelta(
            droppedIndices = dropped.toIntArray(),
            addedFactors = added,
            domains = domains,
            reconstruct = rebuild.asSampleLift(),
        ).also {
            it.rebuild = rebuild
            if (matrix.objective !== initialObjective) it.objective = matrix.objective
        }
    }

    private fun extractStandaloneSourceDelta(
        problem: Problem,
        matrix: PresolveMatrix,
        initialObjective: LinearObjective?,
    ): SourceDelta {
        val origCount = problem.factors.size
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
                continue
            }
            val factor = matrix.factorOrNull(slot)
            if (factor != null) {
                if (factor !== problem.factors[slot]) {
                    dropped.add(slot)
                    added.add(factor)
                }
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin === problem.factors[slot]) continue
            val row = checkNotNull(matrix.rowOrNull(slot))
            dropped.add(slot)
            added.addAll(PresolveMatrixCodec.materializeRow(row))
        }
        for (slot in origCount until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            matrix.factorOrNull(slot)?.let {
                added.add(it)
                continue
            }
            matrix.rowOrNull(slot)?.let { added.addAll(PresolveMatrixCodec.materializeRow(it)) }
        }
        val curBounds = problem.intBounds
        var tightening: IntBounds.Tightening? = null
        for (v in 0 until matrix.numIntVars) {
            if (matrix.columns.hasIntLower(v)) {
                val lo = matrix.columns.intLower(v)
                if (!curBounds.hasLower(v) || lo > curBounds.lower(v)) {
                    (tightening ?: curBounds.tightening().also { tightening = it }).atLeast(v, lo)
                }
            }
            if (matrix.columns.hasIntUpper(v)) {
                val hi = matrix.columns.intUpper(v)
                if (!curBounds.hasUpper(v) || hi < curBounds.upper(v)) {
                    (tightening ?: curBounds.tightening().also { tightening = it }).atMost(v, hi)
                }
            }
        }
        val rebuild = matrix.composedRebuilds()
        return SourceDelta(
            droppedIndices = dropped.toIntArray(),
            addedFactors = added,
            bounds = tightening?.build(),
            rebuild = rebuild,
        ).also {
            if (matrix.objective !== initialObjective) it.objective = matrix.objective
        }
    }

    internal interface PivotOrder {
        fun next(): AffineCandidate?
        fun onFolded(minRewrittenId: Int)
        fun onRejected(definitionId: Int)
    }

    private val INT_RANGE = Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()
    private const val RESIDUE_DOMAIN_SPAN_CAP = 1024
    private const val WIDE_FILL_IN = 64
    internal const val FOLD_ABSORB_CAP = 16
    private const val AFFINE_FILL_IN_BUDGET = 300_000L
    private const val AFFINE_SCAN_ABORT = 200_000

    private class ResidueCandidate(
        val defIdx: Int,
        val x: Int,
        val y: Int,
        val constTerm: Long,
        val coeffY: Long,
        val divisor: Long,
        val restrictedY: IntDomain,
    )

    private fun findResidueCandidate(
        state: MatrixAffineState,
        eliminated: BooleanArray,
        objectiveIntVars: IntHashSet,
        scan: PresolveScan,
    ): ResidueCandidate? {
        var di = state.nextEqId(0)
        while (di < state.size) {
            if (scan.poll()) return null
            scan.charge(AFFINE_WORK_WEIGHT)
            residueCandidateInSlot(state, di, eliminated, objectiveIntVars, scan)?.let { return it }
            if (scan.stopped) return null
            di = state.nextEqId(di + 1)
        }
        return null
    }

    private fun residueCandidateInSlot(
        state: MatrixAffineState,
        di: Int,
        eliminated: BooleanArray,
        objectiveIntVars: IntHashSet,
        scan: PresolveScan,
    ): ResidueCandidate? {
        val row = state.readDefinition(di, scan) ?: return null
        if (row.size != 2) return null
        val fBound = row.lower
        if (fBound == Long.MIN_VALUE || row.coeffs[0] == Long.MIN_VALUE || row.coeffs[1] == Long.MIN_VALUE) return null
        val columns = state.matrix.columns
        for (xi in 0..1) {
            val x = Term.intVar(row.refs[xi])
            val y = Term.intVar(row.refs[1 - xi])
            val a = row.coeffs[xi]
            val b = row.coeffs[1 - xi]
            if (a == 0L || a == 1L || a == -1L || eliminated[x] || eliminated[y] || x == y) continue
            if (x in objectiveIntVars || y in objectiveIntVars) continue
            if (!state.isContained(x)) continue
            val domY = columns.closedIntDomainOrNull(y) ?: continue
            val domX = columns.closedIntDomainOrNull(x) ?: continue
            val span = domY.max - domY.min
            if (span < 0L || span > RESIDUE_DOMAIN_SPAN_CAP) continue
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

    private fun holedPivotPartner(columns: MatrixColumns, c: AffineCandidate, scan: PresolveScan): IntDomain? {
        if (c.termVars.size != 1) return null
        val domY = columns.closedIntDomainOrNull(c.termVars[0]) ?: return null
        val domX = columns.closedIntDomainOrNull(c.x) ?: return null
        val span = domY.max - domY.min
        if (span < 0L || span > RESIDUE_DOMAIN_SPAN_CAP) return null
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

    internal fun findAffineCandidate(
        state: MatrixAffineState,
        start: Int,
        eliminated: BooleanArray,
        objectiveIntVars: IntHashSet,
        capWide: Boolean,
        pivotable: ((MatrixRow.LongRow, Int) -> Boolean)?,
        scan: PresolveScan,
    ): AffineCandidate? {
        val limit = minOf(state.size.toLong(), start.toLong() + AFFINE_SCAN_ABORT).toInt()
        var di = state.nextEqId(start)
        while (di < limit) {
            if (scan.poll()) return null
            scan.charge(AFFINE_WORK_WEIGHT)
            candidateInSlot(state, di, eliminated, objectiveIntVars, capWide, pivotable, scan)?.let { return it }
            if (scan.stopped) return null
            di = state.nextEqId(di + 1)
        }
        return null
    }

    internal fun candidateInSlot(
        state: MatrixAffineState,
        di: Int,
        eliminated: BooleanArray,
        objectiveIntVars: IntHashSet,
        capWide: Boolean,
        pivotable: ((MatrixRow.LongRow, Int) -> Boolean)?,
        scan: PresolveScan,
        minimizeRewrite: Boolean = false,
    ): AffineCandidate? {
        val row = state.readDefinition(di, scan) ?: return null
        val fallback = if (minimizeRewrite) {
            scan.charge(AFFINE_WORK_WEIGHT)
            candidateInSlot(state, di, eliminated, objectiveIntVars, capWide, pivotable, scan) ?: return null
        } else {
            null
        }
        scan.charge(AFFINE_WORK_WEIGHT * row.size)
        var preferred = 0
        if (minimizeRewrite) {
            var smallestWeight = Long.MAX_VALUE
            for (index in 0 until row.size) {
                scan.charge(AFFINE_WORK_WEIGHT)
                if (scan.poll()) return null
                val variable = Term.intVar(row.refs[index])
                if (eliminated[variable] || variable in objectiveIntVars ||
                    (row.coeffs[index] != 1L && row.coeffs[index] != -1L)
                ) {
                    continue
                }
                if (pivotable != null && !pivotable(row, index)) continue
                val weight = state.rewriteWeight(di, variable, scan)
                if (scan.stopped) return null
                if (weight < smallestWeight) {
                    smallestWeight = weight
                    preferred = index
                }
                if (weight == 0L) break
            }
            if (Term.intVar(row.refs[preferred]) == fallback?.x) return fallback
        }
        for (position in 0 until row.size) {
            if (position > 0 && fallback != null) return fallback
            val xi = when {
                position == 0 -> preferred
                position <= preferred -> position - 1
                else -> position
            }
            if (scan.poll()) return null
            val x = Term.intVar(row.refs[xi])
            val cx = row.coeffs[xi]
            if (eliminated[x] || x in objectiveIntVars || cx == Long.MIN_VALUE) continue
            if (pivotable != null && !pivotable(row, xi)) continue
            val isUnit = cx == 1L || cx == -1L
            if (!isUnit && !dividesAllPartnersAndBound(row, xi)) continue
            if (!isUnit && !state.isContained(x)) continue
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
            if (isAlias && state.aliasOverflowsLong(di, x, termVars[0], scan)) continue
            if (!isAlias) {
                if (state.anyOtherLinearAtAbsorbCap(di, x)) continue
                if (capWide && (state.degreeOf(x) - 1).toLong() * termVars.size > WIDE_FILL_IN) continue
                if (state.foldOverflowsLong(di, x, termVars, termCoeffs, constTerm, scan)) continue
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

internal class AffineSub(
    val x: Int,
    val constTerm: Long,
    val termVars: IntArray,
    val termCoeffs: LongArray,
    val divisor: Long = 1,
)

// Latest first: an eliminated x may read a partner eliminated later, never one eliminated earlier.
internal fun List<AffineSub>.asRebuilds(): SourceRebuilds = SourceRebuilds(
    asReversed().map { RebuildStep.AffineValue(it.x, it.constTerm, it.termVars, it.termCoeffs, it.divisor) },
)

// Work units per scanned factor, tested term or folded fill-in entry, relative to one simplex operation.
internal const val AFFINE_WORK_WEIGHT = 10L
