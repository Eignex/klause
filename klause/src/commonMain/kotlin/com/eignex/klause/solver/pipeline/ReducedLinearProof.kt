package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceIntegerRowAssumption
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.util.numbers.BigFraction

internal data class CompactProofBound(val coordinate: SourceCoordinate, val endpoint: BigFraction, val upper: Boolean) {
    val side: Long get() = (coordinate.id.toLong() shl 3) + (coordinate.kind.ordinal shl 1) + (if (upper) 1 else 0)

    fun holds(condition: SourceCondition): Boolean {
        val current = condition.boundValue(coordinate, upper) ?: return false
        return if (upper) current <= endpoint else current >= endpoint
    }
}

@ConsistentCopyVisibility
internal data class CompactRefutationScope private constructor(
    val first: CompactProofBound, val second: CompactProofBound,
) {
    fun holds(condition: SourceCondition): Boolean = first.holds(condition) && second.holds(condition)

    fun restrictionCount(opening: SourceCondition): Long = opening.coordinateRestrictionCount +
        (if (opening.boundValue(first.coordinate, first.upper) == null) 1L else 0L) +
        (if (opening.boundValue(second.coordinate, second.upper) == null) 1L else 0L)

    fun condition(opening: SourceCondition): SourceCondition = opening
        .bound(first.coordinate, first.endpoint, first.upper)
        .bound(second.coordinate, second.endpoint, second.upper)

    companion object {
        fun of(left: CompactProofBound, right: CompactProofBound): CompactRefutationScope =
            if (left.side < right.side) CompactRefutationScope(left, right) else CompactRefutationScope(right, left)
    }
}

internal class ReducedLinearProof(
    val evidence: SourceEvidence?,
    val affineDerivation: SourceDerivation,
    private var deferred: Set<String>?,
    val compactScope: CompactRefutationScope? = null,
    private val compactDerivation: LinearPinnedRefutation? = null,
) {
    internal class CapturedPremises(val rows: Map<String, SourcePremise>, val work: Long)

    private var captured: CapturedPremises? = null

    fun materialize(source: SourceProofContext, pay: (Long, Long) -> Boolean): SourceEvidence? {
        evidence?.let { return it }
        val scope = source.scope
        val shape = 2L + scope.condition.coordinateRestrictionCount
        if (!pay(shape, 160L + 64L * shape)) return null
        val condition = checkNotNull(compactScope).condition(scope.condition)
        return SourceEvidence(scope.copy(condition = condition), SourceClaim.Refutation,
            checkNotNull(compactDerivation))
    }

    fun capture(source: SourceProofContext, pay: (Long, Long) -> Boolean): CapturedPremises? {
        captured?.let { return it }
        val rows = linkedMapOf<String, SourcePremise>()
        var work = 0L
        for (id in checkNotNull(deferred)) {
            val premise = source.premise(id) ?: return null
            val size = premise.captureWork()
            if (!pay(size, 192L + 32L * size)) return null
            rows[id] = premise
            work += size
        }
        return CapturedPremises(rows, work).also {
            captured = it
            deferred = null
        }
    }
}

private fun SourcePremise.captureWork(): Long = 1L + inequality.supportSize + guardCount + integerPinCount

internal fun reduceLinearProofScope(
    source: SourceProofContext, evidence: SourceEvidence, compactRefutations: Boolean, pay: (Long, Long) -> Boolean,
): ReducedLinearProof? {
    val scope = evidence.scope
    val root = source.scope
    val compact = compactRefutations && evidence.claim == SourceClaim.Refutation
    if (scope.revision != root.revision || scope.objective != root.objective ||
        !pay(scope.condition.coordinateRestrictionCount + root.condition.coordinateRestrictionCount + 1L,
            128L + if (compact) 128L else 96L * scope.condition.coordinateRestrictionCount) ||
        !scope.condition.implies(root.condition)) return null
    val proof = when (val derivation = evidence.derivation) {
        is LinearPinnedRefutation -> derivation.conflict.takeIf { evidence.claim == SourceClaim.Refutation }
        is LinearPinnedObjective -> derivation.bound.takeIf { evidence.claim is SourceClaim.Bound }
        else -> null
    } ?: return null
    val lower = if (compact) mutableMapOf() else root.condition.lower.toMutableMap()
    val upper = if (compact) mutableMapOf() else root.condition.upper.toMutableMap()
    val rows = linkedSetOf<SourceInequality>()
    val deferred = linkedSetOf<String>()
    val implicitPins = linkedSetOf<SourceCoordinate>()
    var excessiveCompactBounds = false
    fun retainSide(coordinate: SourceCoordinate, isUpper: Boolean): Boolean {
        val value = scope.condition.boundValue(coordinate, isUpper) ?: return false
        val sides = if (isUpper) upper else lower
        if (compact && value == root.condition.boundValue(coordinate, isUpper)) return true
        if (compact && coordinate !in sides && lower.size + upper.size == 2) {
            excessiveCompactBounds = true
            return false
        }
        sides[coordinate] = value
        return true
    }
    fun retainPremise(id: String): Boolean {
        if (id in deferred) return true
        if (!pay(1L, 64L)) return false
        deferred += id
        return true
    }
    var visited = 0
    fun visit(term: SourceDerivation, depth: Int): Boolean {
        if (depth >= 32 || visited++ >= 128 || !pay(1L, 0L)) return false
        return when (term) {
            is SourceDerivation.Premise -> {
                val premise = source.premise(term.id) ?: return false
                if (!retainPremise(term.id)) return false
                val pins = premise.integerPins
                if (pins.isNotEmpty() && !pay(2L * pins.size, 96L * pins.size)) return false
                for ((coordinate, pinned) in pins) {
                    retainSide(coordinate, false)
                    retainSide(coordinate, true)
                    if (excessiveCompactBounds) return false
                    val lowerSide = lower[coordinate] ?: root.condition.boundValue(coordinate, false)
                    val upperSide = upper[coordinate] ?: root.condition.boundValue(coordinate, true)
                    if (lowerSide == null || upperSide == null || lowerSide < pinned || upperSide > pinned) {
                        implicitPins += coordinate
                    }
                }
                true
            }
            is SourceDerivation.Assumption -> retainSide(term.coordinate, term.upper)
            is SourceDerivation.Combination -> term.terms.all { visit(it.derivation, depth + 1) }
            is SourceDerivation.IntegerRounding -> visit(term.inequality, depth + 1)
            is SourceDerivation.MixedIntegerRounding ->
                visit(term.inequality, depth + 1) && term.bounds.all { visit(it, depth + 1) }
            is SourceIntegerRowAssumption -> {
                if (!pay(term.row.supportSize.toLong() + 1L, 64L) ||
                    term.row !in scope.condition.integerRows) return false
                rows += term.row
                true
            }
            else -> false
        }
    }
    if (!visit(proof, 0)) return null
    val compactScope = if (compact) {
        compactScope(root.condition, scope.condition, lower, upper, rows) ?: return null
    } else null
    val condition = if (!compact) {
        var reduced = root.condition.copy(bools = scope.condition.bools, lower = lower, upper = upper)
        for (row in rows) reduced = reduced.integerBound(row)
        if (reduced == scope.condition) return null
        reduced
    } else null
    if (implicitPins.isNotEmpty() && !source.allPremises { id, premise ->
            if (!pay(1L, 0L)) false
            else if (premise.integerPinCount == 0 && premise.inequality.supportSize == 1 &&
                premise.inequality.coefficients.keys.single() in implicitPins) retainPremise(id)
            else true
        }) return null
    return if (condition != null) ReducedLinearProof(evidence.copy(scope = scope.copy(condition = condition)),
        proof, deferred)
    else ReducedLinearProof(null, proof, deferred, compactScope, evidence.derivation as LinearPinnedRefutation)
}

private fun compactScope(
    root: SourceCondition, current: SourceCondition, lower: Map<SourceCoordinate, BigFraction>,
    upper: Map<SourceCoordinate, BigFraction>, rows: Set<SourceInequality>,
): CompactRefutationScope? {
    if (lower.size + upper.size != 2 || !root.sameBooleanPins(current)) return null
    if (rows.isNotEmpty() && !root.integerRows.containsAll(rows)) return null
    // At least one producer restriction must be absent from the reduced scope to permit cross-region reuse.
    if (root.impliesBooleanAndRows(current)) {
        var strongerProducer = false
        current.forEachNumericBound { coordinate, endpoint, isUpper ->
            val retained = (if (isUpper) upper else lower)[coordinate] ?: root.boundValue(coordinate, isUpper)
            if (retained != endpoint) strongerProducer = true
        }
        if (!strongerProducer) return null
    }
    val bounds = lower.map { (coordinate, value) -> CompactProofBound(coordinate, value, false) } +
        upper.map { (coordinate, value) -> CompactProofBound(coordinate, value, true) }
    return CompactRefutationScope.of(bounds[0], bounds[1])
}
