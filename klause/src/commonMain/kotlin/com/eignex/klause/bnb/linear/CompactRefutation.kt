package com.eignex.klause.bnb.linear

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.util.numbers.BigFraction

internal class CompactRefutation(
    val bounds: Bounds,
    val derivation: LinearPinnedRefutation,
) {
    data class Side(val coordinate: SourceCoordinate, val endpoint: BigFraction, val upper: Boolean) {
        val key: Long get() = key(coordinate, upper)

        fun holds(condition: SourceCondition): Boolean {
            val current = condition.boundValue(coordinate, upper) ?: return false
            return if (upper) current <= endpoint else current >= endpoint
        }

        companion object {
            fun key(coordinate: SourceCoordinate, upper: Boolean): Long =
                (coordinate.id.toLong() shl 3) + (coordinate.kind.ordinal shl 1) + (if (upper) 1 else 0)
        }
    }

    @ConsistentCopyVisibility
    data class Bounds private constructor(val first: Side, val second: Side) {
        fun holds(condition: SourceCondition): Boolean = first.holds(condition) && second.holds(condition)

        fun condition(opening: SourceCondition): SourceCondition = opening
            .bound(first.coordinate, first.endpoint, first.upper)
            .bound(second.coordinate, second.endpoint, second.upper)

        companion object {
            fun ordered(left: Side, right: Side): Bounds =
                if (left.key < right.key) Bounds(left, right) else Bounds(right, left)
        }
    }
}

internal fun compactRefutation(
    source: SourceProofContext,
    evidence: SourceEvidence,
    pay: (Long, Long) -> Boolean,
    maxDepth: Int = BnbTuning.DEFAULT.compactRefutationMaxDepth,
    maxVisited: Int = BnbTuning.DEFAULT.compactRefutationMaxVisited,
): CompactRefutation? {
    val root = source.scope.condition
    val condition = evidence.scope.condition
    val derivation = evidence.derivation as? LinearPinnedRefutation ?: return null
    if (source.hasBooleanCoordinates || evidence.claim != SourceClaim.Refutation ||
        source.scope.revision != evidence.scope.revision ||
        source.scope.objective != evidence.scope.objective ||
        condition.coordinateRestrictionCount <= root.coordinateRestrictionCount ||
        !pay(1L + root.coordinateRestrictionCount + condition.coordinateRestrictionCount, 256L) ||
        !condition.implies(root) || !root.sameBooleanPins(condition)
    ) return null

    val scan = RefutationDependencies(source, condition, pay, maxDepth, maxVisited)
    if (!scan.visit(derivation.conflict, 0)) return null
    val bounds = scan.bounds ?: return null
    // A producer scope identical to the retained scope offers no weaker region to import.
    var reduced = false
    condition.forEachNumericBound { coordinate, endpoint, upper ->
        val retained = when (CompactRefutation.Side.key(coordinate, upper)) {
            bounds.first.key -> bounds.first.endpoint
            bounds.second.key -> bounds.second.endpoint
            else -> root.boundValue(coordinate, upper)
        }
        if (retained != endpoint) reduced = true
    }
    return if (reduced) CompactRefutation(bounds, derivation) else null
}

private class RefutationDependencies(
    private val source: SourceProofContext,
    private val condition: SourceCondition,
    private val pay: (Long, Long) -> Boolean,
    private val maxDepth: Int,
    private val maxVisited: Int,
) {
    private val root = source.scope.condition
    private var first: CompactRefutation.Side? = null
    private var second: CompactRefutation.Side? = null
    private var visited = 0
    val bounds: CompactRefutation.Bounds? get() {
        val left = first ?: return null
        val right = second ?: return null
        return CompactRefutation.Bounds.ordered(left, right)
    }

    private fun retainSide(coordinate: SourceCoordinate, upper: Boolean): Boolean {
        val endpoint = condition.boundValue(coordinate, upper) ?: return false
        if (endpoint == root.boundValue(coordinate, upper)) return true
        val key = CompactRefutation.Side.key(coordinate, upper)
        if (key == first?.key || key == second?.key) return true
        when {
            first == null -> first = CompactRefutation.Side(coordinate, endpoint, upper)
            second == null -> second = CompactRefutation.Side(coordinate, endpoint, upper)
            else -> return false
        }
        return true
    }

    fun visit(term: SourceDerivation, depth: Int): Boolean {
        if (depth >= maxDepth || visited++ >= maxVisited || !pay(1L, 0L)) return false
        return when (term) {
            is SourceDerivation.Premise -> source.premise(term.id)?.let {
                it.guardCount == 0 && it.integerPinCount == 0
            } == true
            is SourceDerivation.Assumption -> retainSide(term.coordinate, term.upper)
            is SourceDerivation.Combination -> term.terms.all { visit(it.derivation, depth + 1) }
            is SourceDerivation.IntegerRounding -> visit(term.inequality, depth + 1)
            is SourceDerivation.MixedIntegerRounding ->
                visit(term.inequality, depth + 1) && term.bounds.all { visit(it, depth + 1) }
            else -> false
        }
    }
}
