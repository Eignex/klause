package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceIntegerRowAssumption
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.util.numbers.BigFraction

internal class CompactRefutation(
    val bounds: Bounds,
    val derivation: LinearPinnedRefutation,
    val premiseIds: Set<String>,
    val usesIntegerPins: Boolean,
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
    source: SourceProofContext, evidence: SourceEvidence, pay: (Long, Long) -> Boolean,
): CompactRefutation? {
    val root = source.scope.condition
    val condition = evidence.scope.condition
    val derivation = evidence.derivation as? LinearPinnedRefutation ?: return null
    if (evidence.claim != SourceClaim.Refutation || source.scope.revision != evidence.scope.revision ||
        source.scope.objective != evidence.scope.objective ||
        condition.coordinateRestrictionCount <= root.coordinateRestrictionCount ||
        !pay(1L + root.coordinateRestrictionCount + condition.coordinateRestrictionCount, 256L) ||
        !condition.implies(root) || !root.sameBooleanPins(condition)
    ) return null

    val scan = RefutationDependencies(source, condition, pay)
    if (!scan.visit(derivation.conflict, 0)) return null
    val bounds = scan.bounds ?: return null
    if (root.impliesBooleanAndRows(condition)) {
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
        if (!reduced) return null
    }
    if (!scan.captureImplicitPins()) return null
    return CompactRefutation(bounds, derivation, scan.premises, scan.usesIntegerPins)
}

private class RefutationDependencies(
    private val source: SourceProofContext,
    private val condition: SourceCondition,
    private val pay: (Long, Long) -> Boolean,
) {
    private val root = source.scope.condition
    private var first: CompactRefutation.Side? = null
    private var second: CompactRefutation.Side? = null
    private var visited = 0
    private var tooManySides = false
    private val implicitPins = linkedSetOf<SourceCoordinate>()
    val premises = linkedSetOf<String>()
    var usesIntegerPins = false
        private set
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
            else -> {
                tooManySides = true
                return false
            }
        }
        return true
    }

    private fun retainPremise(id: String): Boolean {
        if (id in premises) return true
        if (!pay(1L, 64L)) return false
        premises += id
        return true
    }

    private fun visitPremise(id: String): Boolean {
        val premise = source.premise(id) ?: return false
        if (!retainPremise(id)) return false
        if (premise.integerPinCount == 0) return true
        usesIntegerPins = true
        val pins = premise.integerPins
        if (!pay(2L * pins.size, 96L * pins.size)) return false
        for ((coordinate, pinned) in pins) {
            retainSide(coordinate, false)
            retainSide(coordinate, true)
            if (tooManySides) return false
            val lower = condition.boundValue(coordinate, false) ?: root.boundValue(coordinate, false)
            val upper = condition.boundValue(coordinate, true) ?: root.boundValue(coordinate, true)
            if (lower == null || upper == null || lower < pinned || upper > pinned) implicitPins += coordinate
        }
        return true
    }

    fun visit(term: SourceDerivation, depth: Int): Boolean {
        if (depth >= 32 || visited++ >= 128 || !pay(1L, 0L)) return false
        return when (term) {
            is SourceDerivation.Premise -> visitPremise(term.id)
            is SourceDerivation.Assumption -> retainSide(term.coordinate, term.upper)
            is SourceDerivation.Combination -> term.terms.all { visit(it.derivation, depth + 1) }
            is SourceDerivation.IntegerRounding -> visit(term.inequality, depth + 1)
            is SourceDerivation.MixedIntegerRounding ->
                visit(term.inequality, depth + 1) && term.bounds.all { visit(it, depth + 1) }
            is SourceIntegerRowAssumption -> pay(term.row.supportSize.toLong() + 1L, 64L) &&
                root.hasIntegerRow(term.row)
            else -> false
        }
    }

    fun captureImplicitPins(): Boolean = implicitPins.isEmpty() || source.allPremises { id, premise ->
        if (!pay(1L, 0L)) false
        else if (premise.integerPinCount == 0 && premise.inequality.supportSize == 1 &&
            premise.inequality.coefficients.keys.single() in implicitPins) retainPremise(id)
        else true
    }
}
