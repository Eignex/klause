package com.eignex.klause.lp.optimization

import com.eignex.klause.evidence.SourceBoundImport
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceInequality
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRefutationImport
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class LinearAuthorityCapturedCut(
    val id: Int,
    val owner: Int,
    val inequality: SourceInequality,
    val derivation: SourceDerivation,
    val installed: Boolean,
    val ownerActive: Boolean,
    val checked: Boolean,
    val violation: BigFraction?,
    val owners: Set<Int> = setOf(owner),
    val family: CutFamily? = null,
    val mixed: Boolean = false,
)

internal data class LinearAuthorityCapturedQuery(
    val id: Int,
    val context: SourceProofContext,
    val numeric: SourceProofContext,
    val coordinates: List<SourceCoordinate>,
    val cited: List<Pair<SourceInequality, SourceDerivation>>,
    val inactive: Set<Int>,
    val point: Map<SourceCoordinate, BigFraction>?,
    val cuts: List<LinearAuthorityCapturedCut>,
    val eligibility: Map<String, Long>,
    val bound: SourceEvidence?,
    val refutation: SourceEvidence?,
    val state: String,
    val parent: SourceScope? = null,
    val siblingBound: SourceEvidence? = null,
    val incumbent: BigFraction? = null,
    val parentQuery: Int? = null,
    val boundDisposition: String = "unknown",
    val generationScope: SourceScope? = null,
)

// Source values and derivations are immutable; numerical owners, queries and their buffers never escape.
// The archive is a bounded inspection prefix: once a record or allowance fills it, later queries are only counted.
internal class LinearAuthorityCapture(
    private val maximumRecords: Int,
    private val maximumEntries: Long,
    private val maximumBytes: Long,
    private val stop: ExecutionControl,
) {
    init {
        require(maximumRecords >= 0 && maximumEntries >= 0 && maximumBytes >= 0)
    }
    private val retained = ArrayList<LinearAuthorityCapturedQuery>()
    val records: List<LinearAuthorityCapturedQuery> get() = retained.toList()
    var entries: Long = 0L
        private set
    var bytes: Long = 0L
        private set
    private var limitReached = false
    private var archiveClosed = false
    val limited: Boolean get() = limitReached || attempted > retained.size
    val accepting: Boolean get() = retained.size < maximumRecords && entries < maximumEntries &&
        bytes < maximumBytes && !stop()
    var attempted: Long = 0L
        private set
    private var recordedAttempt = 0L
    private var inProgress = false
    private var archive = true

    // Drops an attempt whose query never completed, so its partial point spends no later query's allowance.
    fun discard() {
        inProgress = false
    }

    private fun begin() {
        if (inProgress) return
        inProgress = true
        archive = retained.size < maximumRecords && !archiveClosed
    }

    private fun spend(count: Long, allocation: Long): Boolean {
        if (stop()) {
            limitReached = true
            archive = false
            return false
        }
        if (archive && (count > maximumEntries - entries || allocation > maximumBytes - bytes)) {
            limitReached = true
            archiveClosed = true
            archive = false
        }
        if (!archive) return false
        entries += count
        bytes += allocation
        return true
    }

    private fun scalar(value: BigFraction): Boolean = spend(1L,
        64L + (value.numeratorBitLength().toLong() + value.denominatorBitLength() + 7L) / 8L)

    private fun row(value: SourceInequality): Boolean = spend(1L + value.supportSize, 96L + value.supportSize * 48L) &&
        scalar(value.rhs) &&
        value.coefficients.all { (_, coefficient) -> spend(1L, 48L) && scalar(coefficient) }

    fun point(coordinates: List<SourceCoordinate>, values: List<BigFraction>): Map<SourceCoordinate, BigFraction>? {
        begin()
        if (!archive) return null
        if (values.size != coordinates.size || !spend(values.size.toLong(), values.size * 48L) ||
            !values.all(::scalar)) {
            // An archived record omits a point it cannot afford.
            archive = true
            archiveClosed = false
            return null
        }
        return coordinates.indices.associate { coordinates[it] to values[it] }
    }

    private fun proofScope(condition: SourceCondition): Boolean {
        val booleans = condition.bools.size
        return spend(1L + booleans, 128L + booleans * 48L) &&
            (condition.lower.values + condition.upper.values).all(::scalar) && condition.integerRows.all(::row)
    }

    private fun proof(value: SourceDerivation, depth: Int = 0): Boolean {
        if (depth >= 64 || !spend(1L, 64L)) return false
        return when (value) {
            is SourceDerivation.Premise -> spend(0L, value.id.length * 2L)
            is SourceDerivation.Assumption -> true
            is SourceDerivation.Combination -> value.terms.all {
                scalar(it.weight) && proof(it.derivation, depth + 1)
            }
            is SourceDerivation.IntegerRounding -> proof(value.inequality, depth + 1)
            is SourceDerivation.MixedIntegerRounding -> proof(value.inequality, depth + 1) &&
                value.bounds.all { proof(it, depth + 1) }
            is SourceDerivation.BooleanSplit -> proof(value.whenFalse, depth + 1) && proof(value.whenTrue, depth + 1)
            is SourceDerivation.Import -> {
                val claim = value.evidence.claim as? SourceClaim.Consequence ?: return false
                val condition = value.evidence.scope.condition
                spend(1L + condition.bools.size, 128L + condition.bools.size * 48L) &&
                    (condition.lower.values + condition.upper.values).all(::scalar) && row(claim.inequality) &&
                    proof(value.evidence.derivation, depth + 1)
            }
            is SourceBoundImport -> {
                val imported = value.evidence
                val bound = (imported.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational ?: return false
                proofScope(imported.scope.condition) && scalar(bound.value) &&
                    proof(imported.derivation, depth + 1)
            }
            is SourceRefutationImport -> {
                val imported = value.evidence
                imported.claim == SourceClaim.Refutation && imported.derivation !is SourceRefutationImport &&
                    proofScope(imported.scope.condition) && proof(imported.derivation, depth)
            }
            is LinearPinnedObjective -> proof(value.bound, depth + 1)
            is LinearPinnedRefutation -> proof(value.conflict, depth + 1)
            is LinearActiveRefutation -> proof(value.conflict, depth + 1)
            else -> false
        }
    }

    fun record(
        source: SourceProofContext,
        query: LinearAuthorityQuery?,
        template: LinearAuthorityTemplate?,
        point: Map<SourceCoordinate, BigFraction>?,
        result: LinearAuthorityResult,
        numericSource: SourceProofContext? = null,
    ) {
        if (result.paused) {
            inProgress = false
            return
        }
        begin()
        inProgress = false
        attempted++
        if (!spend(1L, 256L)) return
        val open = source.coordinates.any {
            it.kind == SourceCoordinate.Kind.Boolean && it.id !in source.scope.condition.bools
        }
        val numeric = numericSource ?: template?.numeric ?: source
        for ((id, premise) in source.premises) {
            if (!spend(1L, 96L + id.length * 2L) || !row(premise.inequality) ||
                !spend(premise.guards.size.toLong(), premise.guards.size * 48L) ||
                !premise.integerPins.values.all(::scalar)) return
        }
        if (numeric !== source) for (premise in numeric.premises.values) {
            if (!row(premise.inequality)) return
        }
        if (!spend(numeric.coordinates.size.toLong(), numeric.coordinates.size * 48L) ||
            !numeric.objective.values.all(::scalar) || !scalar(numeric.objectiveConstant)) return
        val condition = source.scope.condition
        if (!spend(condition.bools.size.toLong(), condition.bools.size * 48L) ||
            !(condition.lower.values + condition.upper.values).all(::scalar)) return
        val generationScope = template?.numeric?.scope
        if (generationScope != null) {
            if (!spend(1L, 128L)) return
            if (generationScope != source.scope) {
                val retained = generationScope.condition
                if (!spend(retained.bools.size.toLong(), retained.bools.size * 48L) ||
                    !(retained.lower.values + retained.upper.values).all(::scalar)) return
            }
        }
        // The point map was charged when it was captured.
        if (point != null && !point.values.all(::scalar)) return
        val cited = query?.cited.orEmpty()
        for ((inequality, derivation) in cited) {
            if (!row(inequality) || !proof(derivation)) return
        }
        val candidates = ArrayList<LinearAuthorityCapturedCut>()
        for ((id, cut) in template?.cuts?.rows.orEmpty().withIndex()) {
            val ownerActive = query != null && cut.owners.none { it in query.inactive }
            val extraOwners = (cut.owners.size - 1).toLong()
            if (!spend(1L + extraOwners, 144L + extraOwners * 32L)) return
            if (!row(cut.inequality) || !proof(cut.derivation)) return
            var violation: BigFraction? = null
            if (point != null && cut.inequality.coefficients.keys.all { it in point }) {
                violation = violation(point, cut.inequality) ?: return
            }
            candidates += LinearAuthorityCapturedCut(id, cut.owner, cut.inequality, cut.derivation,
                query != null && id in query.installedCuts, ownerActive,
                query != null && id in query.checkedCuts, violation, cut.owners, cut.family, cut.mixed)
        }
        val refutation = result.evidence?.takeIf { it.claim == SourceClaim.Refutation }
        for (evidence in listOfNotNull(result.bound, refutation)) {
            if (!proof(evidence.derivation)) return
        }
        retained += LinearAuthorityCapturedQuery((attempted - 1L).coerceAtMost(Int.MAX_VALUE.toLong()).toInt(),
            source, numeric.atScope(source.scope), query?.coordinates.orEmpty().toList(),
            cited.toList(), query?.inactive.orEmpty().toSet(), point?.toMap(), candidates.toList(),
            template?.cuts?.observations.orEmpty().toMap(), result.bound,
            refutation, when {
                refutation != null -> "checked-refutation"
                open && query != null -> "active-no-refutation"
                open -> "open-booleans"
                query == null -> "query-unavailable"
                point == null -> "point-unavailable"
                result.bound == null -> "bound-unavailable"
                else -> "completed"
            }, generationScope = generationScope)
        recordedAttempt = attempted
    }

    fun link(scope: SourceScope, parent: SourceScope?, sibling: SourceEvidence?, incumbent: BigFraction?) {
        val record = retained.lastOrNull()?.takeIf { recordedAttempt == attempted && it.context.scope == scope }
            ?: return
        // Linking extends the completed record's allowance.
        archive = true
        if (sibling != null && !proof(sibling.derivation)) return
        if (incumbent != null && !scalar(incumbent)) return
        val value = ((record.bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
        val disposition = when {
            value == null -> "bound-unavailable"
            incumbent == null -> "incumbent-absent"
            if (scope.objective?.sense == ObjectiveSense.MINIMIZE) value >= incumbent else value <= incumbent ->
                "incumbent-dominating"
            else -> "weak-bound"
        }
        retained[retained.lastIndex] = record.copy(parent = parent, siblingBound = sibling, incumbent = incumbent,
            parentQuery = retained.lastOrNull { it.context.scope == parent }?.id, boundDisposition = disposition)
    }

    // Null when an operand exceeds the exact arithmetic limits or the remaining allowance.
    private fun violation(values: Map<SourceCoordinate, BigFraction>, inequality: SourceInequality): BigFraction? {
        var activity = BigFraction.ZERO
        for ((coordinate, coefficient) in inequality.coefficients) {
            val value = values.getValue(coordinate)
            if (coefficient.numeratorBitLength() + value.numeratorBitLength() > 4096 ||
                coefficient.denominatorBitLength() + value.denominatorBitLength() > 4096) return null
            val product = coefficient * value
            if (!scalar(product) || !canAdd(activity, product)) return null
            activity += product
            if (!scalar(activity)) return null
        }
        if (!canAdd(activity, inequality.rhs)) return null
        return (activity - inequality.rhs).takeIf(::scalar)
    }

    private fun canAdd(left: BigFraction, right: BigFraction): Boolean =
        left.numeratorBitLength() + right.denominatorBitLength() < 4096 &&
            left.denominatorBitLength() + right.numeratorBitLength() < 4096 &&
            left.denominatorBitLength() + right.denominatorBitLength() < 4096
}
