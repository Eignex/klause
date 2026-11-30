package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceIntegerRowAssumption
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext

internal class ReducedLinearProof(
    val evidence: SourceEvidence,
    private var captured: CapturedPremises?,
    private var deferred: Set<String>?,
    private var implicitPins: Set<SourceCoordinate>,
) {
    internal class CapturedPremises(val rows: Map<String, SourcePremise>, val work: Long)

    val needsImplicitPins: Boolean get() = implicitPins.isNotEmpty()

    fun capture(source: SourceProofContext, pay: (Long, Long) -> Boolean): CapturedPremises? {
        val cited = captured
        if (cited != null && implicitPins.isEmpty()) return cited
        val rows = linkedMapOf<String, SourcePremise>()
        var work = cited?.work ?: 0L
        if (cited != null) {
            val size = cited.rows.size.toLong()
            if (!pay(size, 64L * size)) return null
            rows.putAll(cited.rows)
        }
        fun captureRow(id: String, premise: SourcePremise): Boolean {
            if (id in rows) return true
            val size = premise.captureWork()
            if (!pay(size, 192L + 32L * size)) return false
            rows[id] = premise
            work += size
            return true
        }
        for (id in deferred.orEmpty()) {
            if (!captureRow(id, source.premise(id) ?: return null)) return null
        }
        if (implicitPins.isNotEmpty() && !source.allPremises { id, premise ->
                if (!pay(1L, 0L)) false
                else if (premise.integerPinCount == 0 && premise.inequality.supportSize == 1 &&
                    premise.inequality.coefficients.keys.single() in implicitPins) captureRow(id, premise)
                else true
            }) return null
        return CapturedPremises(rows, work).also {
            captured = it
            deferred = null
            implicitPins = emptySet()
        }
    }
}

private fun SourcePremise.captureWork(): Long = 1L + inequality.supportSize + guardCount + integerPinCount

internal fun reduceLinearProofScope(
    source: SourceProofContext, evidence: SourceEvidence, pay: (Long, Long) -> Boolean,
): ReducedLinearProof? {
    val scope = evidence.scope
    val root = source.scope
    if (scope.revision != root.revision || scope.objective != root.objective ||
        !pay(scope.condition.coordinateRestrictionCount + root.condition.coordinateRestrictionCount + 1L,
            128L + 96L * scope.condition.coordinateRestrictionCount) ||
        !scope.condition.implies(root.condition)) return null
    val proof = when (val derivation = evidence.derivation) {
        is LinearPinnedRefutation -> derivation.conflict.takeIf { evidence.claim == SourceClaim.Refutation }
        is LinearPinnedObjective -> derivation.bound.takeIf { evidence.claim is SourceClaim.Bound }
        else -> null
    } ?: return null
    val lower = root.condition.lower.toMutableMap()
    val upper = root.condition.upper.toMutableMap()
    val rows = linkedSetOf<SourceInequality>()
    val cutoff = evidence.claim is SourceClaim.Bound
    val premises = if (cutoff) null else linkedMapOf<String, SourcePremise>()
    val deferred = if (cutoff) linkedSetOf<String>() else null
    val implicitPins = linkedSetOf<SourceCoordinate>()
    var premiseWork = 0L
    fun retainSide(coordinate: SourceCoordinate, isUpper: Boolean): Boolean {
        val value = scope.condition.boundValue(coordinate, isUpper) ?: return false
        val sides = if (isUpper) upper else lower
        sides[coordinate] = value
        return true
    }
    fun retainPremise(id: String, premise: SourcePremise): Boolean {
        if (deferred != null) {
            if (id in deferred) return true
            if (!pay(1L, 64L)) return false
            deferred += id
            return true
        }
        val captured = checkNotNull(premises)
        if (id in captured) return true
        val size = premise.captureWork()
        if (!pay(size, 192L + 32L * size)) return false
        captured[id] = premise
        premiseWork += size
        return true
    }
    var visited = 0
    fun visit(term: SourceDerivation, depth: Int): Boolean {
        if (depth >= 32 || visited++ >= 128 || !pay(1L, 0L)) return false
        return when (term) {
            is SourceDerivation.Premise -> {
                val premise = source.premise(term.id) ?: return false
                if (!retainPremise(term.id, premise)) return false
                val pins = premise.integerPins
                if (pins.isNotEmpty() && !pay(2L * pins.size, 96L * pins.size)) return false
                for ((coordinate, pinned) in pins) {
                    retainSide(coordinate, false)
                    retainSide(coordinate, true)
                    val lowerSide = lower[coordinate]
                    val upperSide = upper[coordinate]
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
    var condition = root.condition.copy(bools = scope.condition.bools, lower = lower, upper = upper)
    for (row in rows) condition = condition.integerBound(row)
    if (condition == scope.condition) return null
    val captured = premises?.let { ReducedLinearProof.CapturedPremises(it, premiseWork) }
    return ReducedLinearProof(
        evidence.copy(scope = scope.copy(condition = condition)), captured, deferred, implicitPins,
    )
}
