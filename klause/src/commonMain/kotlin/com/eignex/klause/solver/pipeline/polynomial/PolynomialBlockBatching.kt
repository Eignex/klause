package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.execution.DirectBoolWitness
import com.eignex.klause.solver.plan.GroupCoordinates
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList

// Above POLYNOMIAL_BLOCK_COMPACTION_MIN_GROUPS remaining components, tiny finite blocks merge into one batch per
// discrete kind (pure-Boolean and bounded-integer), matching the finite and open-linear compaction threshold so
// thousands of small disconnected clause or discrete blocks do not each open a native SAT session.
internal const val POLYNOMIAL_BLOCK_COMPACTION_MIN_GROUPS: Int = 8

// Maximum factor count for a remaining pure-Boolean component to merge into the finite Boolean batch once
// compaction activates. Small disconnected clause blocks solve together in one CDCL session while larger finite
// Boolean subproblems remain separate so an easy refutation is not blocked by a hard component.
internal const val POLYNOMIAL_TINY_BOOL_MAX_FACTORS: Int = 32

// Maximum factor count for a remaining bounded-integer component to merge into the finite integer batch once
// compaction activates, matching the finite and open-linear tiny-block cap so harder CP blocks stay apart.
internal const val POLYNOMIAL_TINY_INT_MAX_FACTORS: Int = 4

// Maximum total component count for which direct-resolved blocks emit individual outcome entries in telemetry;
// above this cap, direct-resolved blocks emit one batch outcome string to avoid bloating stats on large models.
internal const val POLYNOMIAL_MAX_INDIVIDUAL_OUTCOMES: Int = 64

internal class PreparedPolynomialGroups(
    val groups: List<GroupCoordinates>,
    val batchedCount: Int,
    val directWitness: DirectBoolWitness?,
    val directCount: Int,
    val refuted: Boolean,
    val stopped: Boolean,
)

private sealed class DirectClauseOutcome {
    class Uniform(val value: Boolean) : DirectClauseOutcome()
    class SingleLiteral(val variable: Int, val value: Boolean) : DirectClauseOutcome()
    data object Refuted : DirectClauseOutcome()
    data object Unresolved : DirectClauseOutcome()
    data object Stopped : DirectClauseOutcome()
}

// Resolves trivial pure-clause components directly without projecting or opening a solver, and coalesces remaining
// tiny finite components by discrete kind when many components remain.
internal fun preparePolynomialGroups(
    model: Problem,
    selection: PreparedFactorProjections,
    groups: List<GroupCoordinates>,
    allowRefutation: Boolean,
    stop: ExecutionControl,
): PreparedPolynomialGroups {
    var directFactors: IntArrayList? = null
    var directBools: IntArrayList? = null
    var directByVar: BooleanArray? = null
    var directCount = 0
    val remaining = ArrayList<GroupCoordinates>()
    ScanMeter(stop).use { scan ->
        fun recordDirect(group: GroupCoordinates, valueOf: (Int) -> Boolean): Boolean {
            val factors = directFactors ?: IntArrayList().also { directFactors = it }
            val bools = directBools ?: IntArrayList().also { directBools = it }
            val values = directByVar ?: BooleanArray(model.numBoolVars).also { directByVar = it }
            if (!scan.visit(group.factors.size.toLong() + group.bools.size)) return false
            for (fi in group.factors) factors.add(fi)
            for (id in group.bools) {
                bools.add(id)
                values[id] = valueOf(id)
            }
            directCount++
            return true
        }
        for (group in groups) {
            when (val outcome = tryResolveClauseGroup(model, selection, group, allowRefutation, scan)) {
                is DirectClauseOutcome.Uniform -> {
                    if (!recordDirect(group) { outcome.value }) return stoppedGroups(directCount)
                }

                is DirectClauseOutcome.SingleLiteral -> {
                    val targetVar = outcome.variable
                    val targetVal = outcome.value
                    if (!recordDirect(group) { id -> if (id == targetVar) targetVal else false }) {
                        return stoppedGroups(directCount)
                    }
                }

                DirectClauseOutcome.Refuted -> return PreparedPolynomialGroups(
                    emptyList(), 0, null, directCount, refuted = true, stopped = false,
                )

                DirectClauseOutcome.Stopped -> return stoppedGroups(directCount)
                DirectClauseOutcome.Unresolved -> remaining.add(group)
            }
        }
        val (compacted, batchedCount) = compactFiniteGroups(model, selection, remaining, scan)
            ?: return stoppedGroups(directCount)
        if (!scan.check()) return stoppedGroups(directCount)
        val witness = if (directCount > 0) {
            val boolIds = requireNotNull(directBools).toIntArray()
            val valuesByVar = requireNotNull(directByVar)
            DirectBoolWitness(
                requireNotNull(directFactors).toIntArray(),
                boolIds,
                BooleanArray(boolIds.size) { valuesByVar[boolIds[it]] },
            )
        } else {
            null
        }
        return PreparedPolynomialGroups(
            compacted, batchedCount, witness, directCount, refuted = false, stopped = false,
        )
    }
}

private fun stoppedGroups(directCount: Int) = PreparedPolynomialGroups(
    emptyList(), 0, null, directCount, refuted = false, stopped = true,
)

private fun tryResolveClauseGroup(
    model: Problem,
    selection: PreparedFactorProjections,
    group: GroupCoordinates,
    allowRefutation: Boolean,
    scan: ScanMeter,
): DirectClauseOutcome {
    if (group.reals.isNotEmpty() || group.ints.isNotEmpty()) return DirectClauseOutcome.Unresolved
    val factors = group.factors
    if (factors.size == 1) {
        val fi = factors[0]
        val factor = model.factors[fi]
        if (factor !is Clause || !selection.usesBuiltInPropagation(fi)) return DirectClauseOutcome.Unresolved
        if (!scan.visit(1L + factor.literals.size)) return DirectClauseOutcome.Stopped
        if (factor.tautological) return DirectClauseOutcome.Uniform(false)
        val lit = factor.literals[0]
        return DirectClauseOutcome.SingleLiteral(Lit.variable(lit), Lit.isPositive(lit))
    }
    var allFalseHolds = true
    var allTrueHolds = true
    val singleVar = group.bools.size == 1
    for (fi in factors) {
        val factor = model.factors[fi]
        if (factor !is Clause || !selection.usesBuiltInPropagation(fi)) return DirectClauseOutcome.Unresolved
        val lits = factor.literals
        if (!scan.visit(1L + lits.size)) return DirectClauseOutcome.Stopped
        if (factor.tautological) continue
        if (allFalseHolds || allTrueHolds) {
            var hasPos = false
            var hasNeg = false
            for (lit in lits) {
                if (Lit.isPositive(lit)) hasPos = true else hasNeg = true
                if (hasPos && hasNeg) break
            }
            if (!hasNeg) allFalseHolds = false
            if (!hasPos) allTrueHolds = false
            if (!allFalseHolds && !allTrueHolds && !singleVar) return DirectClauseOutcome.Unresolved
        }
    }
    return when {
        allFalseHolds -> DirectClauseOutcome.Uniform(false)
        allTrueHolds -> DirectClauseOutcome.Uniform(true)
        singleVar && allowRefutation -> DirectClauseOutcome.Refuted
        else -> DirectClauseOutcome.Unresolved
    }
}

// Batches remaining tiny finite groups per discrete kind (pure-Boolean separately from bounded-integer so pure SAT
// clauses are not pulled into integer-linear routing), placing any merged batch ahead of individual blocks.
private fun compactFiniteGroups(
    model: Problem,
    selection: PreparedFactorProjections,
    remaining: List<GroupCoordinates>,
    scan: ScanMeter,
): Pair<List<GroupCoordinates>, Int>? {
    if (remaining.size <= POLYNOMIAL_BLOCK_COMPACTION_MIN_GROUPS) return remaining to 0
    val tinyBools = ArrayList<GroupCoordinates>()
    val tinyInts = ArrayList<GroupCoordinates>()
    val other = ArrayList<GroupCoordinates>()
    for (group in remaining) {
        if (!scan.visit(1)) return null
        when {
            group.reals.isEmpty() &&
                group.ints.isEmpty() &&
                group.factors.size <= POLYNOMIAL_TINY_BOOL_MAX_FACTORS &&
                supportsFinitePropagation(selection, group) -> tinyBools.add(group)

            group.reals.isEmpty() &&
                group.ints.isNotEmpty() &&
                group.factors.size <= POLYNOMIAL_TINY_INT_MAX_FACTORS &&
                hasBoundedInts(model, group) &&
                supportsFinitePropagation(selection, group) -> tinyInts.add(group)

            else -> other.add(group)
        }
    }
    if (tinyBools.size <= 1 && tinyInts.size <= 1) return remaining to 0
    val compacted = ArrayList<GroupCoordinates>(other.size + 2)
    var batchedCount = 0
    if (tinyBools.size > 1) {
        val merged = mergeGroupCoordinates(tinyBools, scan) ?: return null
        compacted.add(merged)
        batchedCount++
    } else {
        other.addAll(tinyBools)
    }
    if (tinyInts.size > 1) {
        val merged = mergeGroupCoordinates(tinyInts, scan) ?: return null
        compacted.add(merged)
        batchedCount++
    } else {
        other.addAll(tinyInts)
    }
    compacted.addAll(other)
    return compacted to batchedCount
}

private fun supportsFinitePropagation(
    selection: PreparedFactorProjections,
    group: GroupCoordinates,
): Boolean {
    for (fi in group.factors) {
        if (selection.capabilities(fi).propagation == PropagationCapability.UNSUPPORTED) return false
    }
    return true
}

private fun hasBoundedInts(model: Problem, group: GroupCoordinates): Boolean {
    val bounds = model.intBounds
    for (id in group.ints) {
        if (!bounds.hasLower(id) || !bounds.hasUpper(id)) return false
    }
    return true
}

private fun mergeGroupCoordinates(groups: List<GroupCoordinates>, scan: ScanMeter): GroupCoordinates? {
    val factors = IntArrayList()
    val bools = IntArrayList()
    val ints = IntArrayList()
    val reals = IntArrayList()
    for (group in groups) {
        val width = group.factors.size.toLong() + group.bools.size + group.ints.size + group.reals.size
        if (!scan.visit(width)) return null
        for (f in group.factors) factors.add(f)
        for (b in group.bools) bools.add(b)
        for (x in group.ints) ints.add(x)
        for (r in group.reals) reals.add(r)
    }
    return GroupCoordinates(factors.toIntArray(), bools.toIntArray(), ints.toIntArray(), reals.toIntArray())
}
