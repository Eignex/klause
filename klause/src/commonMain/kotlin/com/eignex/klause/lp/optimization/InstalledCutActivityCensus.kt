package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.lp.sourceLpPoint
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutActivityCensus(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(72_000_000L, 128L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 72, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L,
        certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
            maxWork = 1_800_000L, maxAllocation = 24L * 1024 * 1024, maxAttempts = 1))
    private val source get() = query.context
    private val originalIndices = ArrayList<Int>()
    private val originalRows = ArrayList<ExactRationalInequality>()
    private var proofIndex = 0

    private fun count(stage: String) = observe(stage, 1L)

    fun inspect() {
        funding.grant(Long.MAX_VALUE)
        val started = Monotonic.markNow()
        try {
            inspectFunded()
        } finally {
            observe("Work", funding.spent)
            observe("ModeledAllocation", funding.allocated)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) count("Stopped")
        }
    }

    private fun inspectFunded() {
        if (source.coordinates.size != query.coordinates.size ||
            source.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) {
            count("Unsupported")
            return
        }
        for (id in query.cited.indices) {
            if (stop()) return
            if (id !in query.inactive && query.cited[id].second is SourceDerivation.Premise) {
                originalIndices += id
                originalRows += query.rows[id]
            }
        }
        if (originalRows.size != source.premiseCount) {
            count("IncompleteParent")
            return
        }
        val definitions = template.cuts?.rows ?: return
        val installed = definitions.indices.filter { id ->
            id in query.installedCuts && id in query.checkedCuts && definitions[id].family in SELECTED
        }
        observe("Installed", installed.size.toLong())
        observe("CheckedUninstalled", definitions.indices.count {
            it in query.checkedCuts && it !in query.installedCuts && definitions[it].family in SELECTED
        }.toLong())
        if (installed.isEmpty()) return
        val binaryColumns = query.coordinates.indices.filter { binary(query.coordinates[it]) }
        observe("DeclaredBinary", binaryColumns.size.toLong())
        for (id in installed) {
            if (stop()) return
            val cut = definitions[id]
            if (probe(id, cut, binaryColumns)) return
        }
    }

    private fun probe(id: Int, cut: LinearAuthorityCut, binaryColumns: List<Int>): Boolean {
        val costs = query.coordinates.map { cut.inequality.coefficient(it) ?: BigFraction.ZERO }
        val orient = costs.map { it.toDouble() }
        count("MaxQueries")
        val maxCosts = costs.map { it.negated() }
        val maximum = guide(originalRows, maxCosts, SourceCondition())
        val target = maximum?.point ?: cappedHighPoint(cut, maxCosts)
        if (target == null || target.size != costs.size) {
            count("MaxPointUnavailable")
            return false
        }
        val selected = target.indices.fold(BigFraction.ZERO) { value, column ->
            if (costs[column].isZero) value else value + costs[column] * target[column]
        }
        if (selected <= cut.inequality.rhs) {
            count("MaxPointDoesNotSeparate")
            return false
        }
        val candidatePins = binaryColumns.mapNotNull { column ->
            val value = target[column].toDouble()
            when {
                value <= 1e-8 -> Pin(column, upper = true)
                value >= 1.0 - 1e-8 -> Pin(column, upper = false)
                else -> null
            }
        }.toMutableList()
        observe("ExtremeCandidates", candidatePins.size.toLong())
        val pins = ArrayList<Pin>()
        var condition = SourceCondition()
        var rows: List<ExactRationalInequality> = originalRows
        while (!stop() && pins.size <= MAX_PINS) {
            count("MinQueries")
            val minimum = guide(rows, costs, condition) ?: break
            val baseWeights = minimum.coordinateConflictWeights ?: minimum.result.conflictWeights
            if (baseWeights != null) {
                if (checkCombination(condition, pins, baseWeights, null)) count("CheckedParentConflict")
                else count("ParentConflictProofDeclined")
                return false
            }
            val bound = minimum.result.result.bound?.value
            if (bound != null && (bound > cut.inequality.rhs || (bound == cut.inequality.rhs && cut.inequality.strict))) {
                val weights = minimum.result.boundWeights
                if (weights != null && checkCombination(condition, pins, weights, cut)) {
                    count("CheckedWithInstalledSupport")
                    if (verifyParent(id, cut, pins, rows)) return true
                } else count("SelectedProofDeclined")
                return false
            }
            if (bound != null) count("NonseparatingLowerBound")
            else count("NoCheckedLowerBound")
            if (pins.size == MAX_PINS) break
            val counter = minimum.point?.takeIf { it.size == target.size }?.map { it.toDouble() } ?: break
            val opposing = candidatePins.asSequence().filter { it.disagreement(counter) >= 1e-6 }
                .maxWithOrNull(compareBy<Pin> { orient[it.column] * (it.value - counter[it.column]) }
                    .thenBy { it.disagreement(counter) }.thenByDescending { it.column }) ?: break
            candidatePins.remove(opposing)
            pins += opposing
            condition = opposing.addTo(condition)
            rows = rows + opposing.row()
        }
        count("NoCheckedRefutation")
        return false
    }

    private fun cappedHighPoint(cut: LinearAuthorityCut, costs: List<BigFraction>): List<BigFraction>? {
        if (stop()) return null
        count("CappedMaxQueries")
        val row = cut.inequality.row(template.indices)
        val magnitude = if (row.rhs < BigFraction.ZERO) row.rhs.negated() else row.rhs
        val displacement = if (magnitude > BigFraction.ONE) magnitude else BigFraction.ONE
        val cap = ExactRationalInequality(row.columns, row.coefficients, row.rhs + displacement)
        return guide(originalRows + cap, costs, SourceCondition())?.point
    }

    private fun guide(
        rows: List<ExactRationalInequality>,
        costs: List<BigFraction>,
        condition: SourceCondition,
    ): LinearAuthorityLpGuidance? {
        budget.observe(preparation = 1L + rows.size + costs.size)
        funding.charge(0L, 256L + 8L * (rows.size + costs.size))
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = policy)
        try {
            val scope = source.scope.copy(condition = condition)
            repeat(6) {
                if (stop()) return null
                val guide = owner.advance(rows, costs, BigFraction.ZERO, scope, stop,
                    emptySet(), unconditionalRows = true) ?: return null
                if (!guide.paused) {
                    guide.termination?.let { count("Termination${it.name}") }
                    return guide
                }
            }
            count("QueryQuantumLimit")
            return null
        } finally {
            budget.closeOwner(owner)
        }
    }

    private fun checkCombination(
        condition: SourceCondition,
        pins: List<Pin>,
        weights: List<BigFraction>,
        cut: LinearAuthorityCut?,
    ): Boolean {
        if (weights.size != originalRows.size + pins.size) return false
        val terms = ArrayList<SourceDerivation.Combination.Term>()
        if (cut != null) {
            val installed = SourceEvidence(source.scope, SourceClaim.Consequence(cut.inequality), cut.derivation)
            terms += SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Import(installed))
        }
        for ((index, weight) in weights.withIndex()) {
            if (stop() || weight < BigFraction.ZERO) return false
            if (weight.isZero) continue
            val proof = if (index < originalRows.size) query.cited[originalIndices[index]].second
            else pins[index - originalRows.size].assumption()
            terms += SourceDerivation.Combination.Term(weight, proof)
        }
        val scope = source.scope.copy(condition = condition)
        val evidence = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Combination(terms))
        val checking = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            funding.charge(0L, 64L)
            false
        }
        return SourceEvidenceVerifier(source.atScope(scope)).verify(evidence, checking) ==
            SourceEvidenceCheck.Checked && !stop()
    }

    private fun verifyParent(
        id: Int,
        cut: LinearAuthorityCut,
        pins: List<Pin>,
        rows: List<ExactRationalInequality>,
    ): Boolean {
        val index = proofIndex++
        observe("Sample${index}CutId", id.toLong())
        for (pin in pins) {
            val side = if (pin.upper) "Upper" else "Lower"
            observe("Sample${index}${side}Int${query.coordinates[pin.column].id}", 1L)
        }
        val cutRow = cut.inequality.row(template.indices)
        val reverse = ExactRationalInequality(cutRow.columns, cutRow.coefficients.map { it.negated() },
            cutRow.rhs.negated(), strict = !cutRow.strict)
        val point = sourceLpPoint(rows + reverse, query.coordinates.size, budget, stop)
            ?: sourceLpPoint(rows, query.coordinates.size, budget, stop)
        budget.observe(refinement = 1L + rows.sumOf { 1L + it.columns.size } + cutRow.columns.size)
        if (point == null || stop() || !point.satisfiesSourceRows(rows, stop) ||
            point.satisfiesSourceRows(listOf(cutRow), stop) || stop()) {
            count("ParentPointUnavailable")
            return false
        }
        count("NovelRefutation")
        val restrictions = pins.joinToString(",") { "${query.coordinates[it.column].id}=${if (it.upper) 0 else 1}" }
        val coordinates = query.coordinates.indices.joinToString(",") {
            val coordinate = query.coordinates[it]
            "${coordinate.kind.name}/${coordinate.id}:${point[it]}"
        }
        println("FINITE_CUT_ACTIVITY sample=$index cut=$id family=${cut.family} pins=$restrictions point=$coordinates")
        return true
    }

    private fun binary(coordinate: SourceCoordinate): Boolean {
        if (coordinate.kind != SourceCoordinate.Kind.Integer) return false
        for (upper in listOf(false, true)) {
            val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
            val row = source.premise("int/${coordinate.id}/${if (upper) "upper" else "lower"}")?.inequality
                ?: return false
            if (row.strict || row.supportSize != 1 || row.coefficient(coordinate) != sign ||
                row.rhs != if (upper) BigFraction.ONE else BigFraction.ZERO) return false
        }
        return true
    }

    private inner class Pin(val column: Int, val upper: Boolean) {
        private val coordinate get() = query.coordinates[column]
        val value get() = if (upper) 0.0 else 1.0
        fun disagreement(point: List<Double>): Double = if (upper) point[column] else 1.0 - point[column]
        fun addTo(condition: SourceCondition) =
            condition.bound(coordinate, if (upper) BigFraction.ZERO else BigFraction.ONE, upper)
        fun assumption() = SourceDerivation.Assumption(coordinate, upper)
        fun row() = SourceInequality(mapOf(coordinate to if (upper) BigFraction.ONE else BigFraction.MINUS_ONE),
            if (upper) BigFraction.ZERO else BigFraction.MINUS_ONE).row(template.indices)
    }

    private companion object {
        const val MAX_PINS = 12
        val SELECTED = setOf(CutFamily.SOURCE_AGGREGATION, CutFamily.AGGREGATION_MIR)
    }
}
