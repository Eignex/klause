package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.reconstructRational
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
import com.eignex.util.numbers.bigIntOf
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutEndpointCensus(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(160_000_000L, 256L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 80, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L,
        certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
            maxWork = 4_000_000L, maxAllocation = 48L * 1024 * 1024, maxAttempts = 1))
    private val source get() = query.context
    private val originalProofs = ArrayList<SourceDerivation>()
    private val originalRows = ArrayList<ExactRationalInequality>()
    private val zeroObjective = List(query.coordinates.size) { BigFraction.ZERO }
    private var sample = 0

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
        if (source.coordinates != query.coordinates.toSet() ||
            source.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) {
            count("Unsupported")
            return
        }
        for ((id, cited) in query.cited.withIndex()) {
            if (stop()) return
            if (id !in query.inactive && cited.second is SourceDerivation.Premise) {
                originalProofs += cited.second
                originalRows += query.rows[id]
            }
        }
        if (originalRows.size != source.premiseCount) {
            count("IncompleteParent")
            return
        }
        val definitions = template.cuts?.rows ?: return
        val installed = definitions.mapIndexedNotNull { id, cut ->
            if (id in query.installedCuts && id in query.checkedCuts && cut.family in SELECTED) id to cut else null
        }
        observe("Installed", installed.size.toLong())
        if (installed.isEmpty()) return
        val binaryColumns = query.coordinates.indices.filter { binary(query.coordinates[it]) }
        observe("DeclaredBinary", binaryColumns.size.toLong())
        val cutRows = installed.map { it.second.inequality.row(template.indices) }
        val seen = HashSet<SourceCondition>()
        val endpoints = ArrayList<Pair<Int, List<Pin>>>()
        for ((id, cut) in installed) {
            if (stop()) return
            val endpoint = highPoint(cut) ?: continue
            val pins = binaryColumns.mapNotNull { column ->
                val value = endpoint[column].toDouble()
                when {
                    value <= 1e-8 -> Pin(column, upper = true)
                    value >= 1.0 - 1e-8 -> Pin(column, upper = false)
                    else -> null
                }
            }
            if (pins.isEmpty()) {
                count("NoEndpoints")
                continue
            }
            val condition = pins.fold(SourceCondition()) { scope, next -> next.addTo(scope) }
            if (!seen.add(condition)) {
                count("DuplicateCondition")
                continue
            }
            endpoints += id to pins
        }
        observe("DistinctEndpointSets", endpoints.size.toLong())
        val unions = ArrayList<Triple<Int, Int, List<Pin>>>()
        for ((leftIndex, left) in endpoints.withIndex()) {
            for (rightIndex in leftIndex + 1 until endpoints.size) {
                if (stop()) return
                val (rightId, rightPins) = endpoints[rightIndex]
                val (leftId, leftPins) = left
                budget.observe(preparation = 1L + leftPins.size + rightPins.size)
                funding.charge(0L, 64L + 64L * (leftPins.size + rightPins.size))
                val union = merge(leftPins, rightPins)
                if (union == null) {
                    count("IncompatibleUnions")
                    continue
                }
                if (union.size == maxOf(leftPins.size, rightPins.size)) {
                    count("UnchangedUnions")
                    continue
                }
                unions += Triple(leftId, rightId, union)
            }
        }
        unions.sortBy { it.third.size }
        for ((left, right, pins) in unions) {
            if (stop()) return
            val condition = pins.fold(SourceCondition()) { scope, next -> next.addTo(scope) }
            if (!seen.add(condition)) {
                count("DuplicateUnion")
                continue
            }
            val index = sample++
            if (index !in UNRESOLVED) continue
            if (inspectEndpoints(index, left, right, pins, condition, installed, cutRows)) return
        }
    }

    private fun merge(left: List<Pin>, right: List<Pin>): List<Pin>? {
        val byColumn = left.associateByTo(HashMap()) { it.column }
        for (pin in right) {
            if (stop()) return null
            val previous = byColumn[pin.column]
            if (previous != null && previous.upper != pin.upper) return null
            if (previous == null) byColumn[pin.column] = pin
        }
        return byColumn.values.sortedBy { it.column }
    }

    private fun highPoint(cut: LinearAuthorityCut): List<BigFraction>? {
        val costs = query.coordinates.map { cut.inequality.coefficient(it)?.negated() ?: BigFraction.ZERO }
        count("MaxQueries")
        var point = guide(originalRows, costs, SourceCondition())?.point
        if (point == null && !stop()) {
            val row = cut.inequality.row(template.indices)
            val magnitude = if (row.rhs < BigFraction.ZERO) row.rhs.negated() else row.rhs
            val displacement = if (magnitude > BigFraction.ONE) magnitude else BigFraction.ONE
            val cap = ExactRationalInequality(row.columns, row.coefficients, row.rhs + displacement)
            count("CappedMaxQueries")
            point = guide(originalRows + cap, costs, SourceCondition())?.point
        }
        if (point == null || point.size != costs.size) {
            count("MaxPointUnavailable")
            return null
        }
        if (point.satisfiesSourceRows(listOf(cut.inequality.row(template.indices)), stop) || stop()) {
            count("MaxPointDoesNotSeparate")
            return null
        }
        return point
    }

    private fun inspectEndpoints(
        index: Int,
        seedCut: Int,
        companionCut: Int,
        pins: List<Pin>,
        condition: SourceCondition,
        installed: List<Pair<Int, LinearAuthorityCut>>,
        cutRows: List<ExactRationalInequality>,
    ): Boolean {
        val pinRows = pins.map { it.row() }
        val base = originalRows + pinRows
        val strengthened = base + cutRows
        count("EndpointQueries")
        observe("Sample${index}SeedCutId", seedCut.toLong())
        observe("Sample${index}OtherCutId", companionCut.toLong())
        observe("Sample${index}Pins", pins.size.toLong())
        println("FINITE_CUT_ENDPOINTS sample=$index seedCut=$seedCut otherCut=$companionCut pins=${renderPins(pins)}")
        val guidance = guide(strengthened, zeroObjective, condition)
        guidance?.termination?.let { count("SelectedTermination${it.name}") }
        val weights = guidance?.coordinateConflictWeights ?: guidance?.result?.conflictWeights
        if (weights == null) {
            val point = guidance?.point
            val verdict = when {
                point != null && point.satisfiesSourceRows(strengthened, stop) && !stop() ->
                    "CheckedStrengthenedFeasible"
                reconstructedPoint(point, strengthened) -> {
                    count("ReconstructedFeasible")
                    "CheckedStrengthenedFeasible"
                }
                exactPoint(strengthened, pins, interior = true) != null -> {
                    count("InteriorFeasible")
                    "CheckedStrengthenedFeasible"
                }
                else -> "StrengthenedUnresolved"
            }
            count(verdict)
            observe("Sample$index$verdict", 1L)
            return false
        }
        val proof = combine(pins, installed, weights) ?: return false
        if (proof.support.isEmpty()) {
            count("CheckedParentConflict")
            observe("Sample${index}CheckedParentConflict", 1L)
            return false
        }
        count("CheckedWithInstalledSupport")
        observe("Sample${index}SupportingPins", proof.pins.size.toLong())
        observe("Sample${index}SupportingCuts", proof.support.size.toLong())
        val parent = exactPoint(base, pins) ?: if (proof.pins.size < pins.size && !stop()) {
            count("SupportingParentCheck")
            exactPoint(originalRows + proof.pins.map { it.row() }, proof.pins)
        } else null
        if (parent == null) {
            count("ParentPointUnavailable")
            return false
        }
        if (parent.satisfiesSourceRows(cutRows, stop) || stop()) {
            count("PointDoesNotSeparate")
            return false
        }
        count("NovelRefutation")
        val coordinates = query.coordinates.indices.joinToString(",") {
            val coordinate = query.coordinates[it]
            "${coordinate.kind.name}/${coordinate.id}:${parent[it]}"
        }
        val cutWeights = proof.support.joinToString(",") { "${it.first}:${it.second}" }
        val allWeights = weights.withIndex().filter { !it.value.isZero }.joinToString(",") { "${it.index}:${it.value}" }
        println("FINITE_CUT_ENDPOINT_PROOF sample=$index seedCut=$seedCut pins=${renderPins(proof.pins)} " +
            "cutWeights=$cutWeights rowWeights=$allWeights point=$coordinates")
        return true
    }

    private fun combine(
        pins: List<Pin>,
        installed: List<Pair<Int, LinearAuthorityCut>>,
        weights: List<BigFraction>,
    ): CheckedConflict? {
        val cutStart = originalRows.size + pins.size
        if (weights.size != cutStart + installed.size || weights.any { it < BigFraction.ZERO }) return null
        val support = ArrayList<Pair<Int, BigFraction>>()
        val used = ArrayList<Pin>()
        val terms = ArrayList<SourceDerivation.Combination.Term>()
        for ((index, weight) in weights.withIndex()) {
            if (stop()) return null
            if (weight.isZero) continue
            val proof = when {
                index < originalRows.size -> originalProofs[index]
                index < cutStart -> {
                    val pin = pins[index - originalRows.size]
                    used += pin
                    pin.assumption()
                }
                else -> {
                    val (id, cut) = installed[index - cutStart]
                    support += id to weight
                    SourceDerivation.Import(SourceEvidence(source.scope,
                        SourceClaim.Consequence(cut.inequality), cut.derivation))
                }
            }
            terms += SourceDerivation.Combination.Term(weight, proof)
        }
        val condition = used.fold(SourceCondition()) { scope, pin -> pin.addTo(scope) }
        val scope = source.scope.copy(condition = condition)
        val claim = SourceEvidence(scope, SourceClaim.Refutation, SourceDerivation.Combination(terms))
        val checking = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            funding.charge(0L, 64L)
            false
        }
        if (SourceEvidenceVerifier(source.atScope(scope)).verify(claim, checking) !=
            SourceEvidenceCheck.Checked || stop()) {
            count("ProofDeclined")
            return null
        }
        return CheckedConflict(support, used)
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
            repeat(10) {
                if (stop()) return null
                val guidance = owner.advance(rows, costs, BigFraction.ZERO, scope, stop,
                    emptySet(), unconditionalRows = true) ?: return null
                if (!guidance.paused) return guidance
            }
            count("QueryQuantumLimit")
            return null
        } finally {
            budget.closeOwner(owner)
        }
    }

    private fun reconstructedPoint(
        candidate: List<BigFraction>?,
        rows: List<ExactRationalInequality>,
    ): Boolean {
        if (candidate == null || candidate.size != query.coordinates.size) return false
        val reconstructed = candidate.map { value ->
            if (stop()) return false
            val rational = reconstructRational(value.toDouble(), onStep = { budget.observe(refinement = 1L) })
            rational?.let { BigFraction.of(bigIntOf(it.numerator), bigIntOf(it.denominator)) } ?: value
        }
        budget.observe(refinement = rows.sumOf { 1L + it.columns.size })
        return !stop() && reconstructed.satisfiesSourceRows(rows, stop) && !stop()
    }

    private fun exactPoint(
        rows: List<ExactRationalInequality>,
        pins: List<Pin>,
        interior: Boolean = false,
    ): List<BigFraction>? {
        if (stop()) return null
        val coordinates = query.coordinates.size
        val fixed = arrayOfNulls<BigFraction>(coordinates)
        for (pin in pins) fixed[pin.column] = pin.value
        var size = 0
        val columns = IntArray(coordinates) { column -> if (fixed[column] == null) size++ else -1 }
        val reduced = ArrayList<ExactRationalInequality>()
        for (row in rows) {
            val work = 1L + row.columns.size
            budget.observe(preparation = work)
            funding.charge(0, 64L + 32L * work)
            if (stop()) return null
            var rhs = row.rhs
            val ids = ArrayList<Int>()
            val coefficients = ArrayList<BigFraction>()
            for ((index, column) in row.columns.withIndex()) {
                val value = fixed[column]
                val coefficient = row.coefficients[index]
                if (value == null) {
                    ids += columns[column]
                    coefficients += coefficient
                } else rhs -= value * coefficient
            }
            if (ids.isNotEmpty()) reduced += ExactRationalInequality(ids.toIntArray(), coefficients, rhs, row.strict)
            else if (rhs < BigFraction.ZERO || (rhs.isZero && row.strict)) return null
        }
        val working = if (interior) marginRows(reduced) ?: return null else reduced
        val small = sourceLpPoint(working, size, budget, stop) ?: return null
        val point = List(coordinates) { fixed[it] ?: small[columns[it]] }
        budget.observe(refinement = coordinates + rows.sumOf { 1L + it.columns.size })
        return point.takeIf { !stop() && it.satisfiesSourceRows(rows, stop) && !stop() }
    }

    private fun marginRows(rows: List<ExactRationalInequality>): List<ExactRationalInequality>? {
        val keys = rows.map { row ->
            val lead = row.coefficients.firstOrNull { !it.isZero }
            if (row.strict || row.columns.size < 2 || lead == null) null else {
                val work = row.columns.size.toLong() + 1L
                budget.observe(preparation = work)
                funding.charge(0L, 128L + 64L * work)
                if (stop()) return null
                val inverse = if (lead < BigFraction.ZERO) lead.negated().reciprocal() else lead.reciprocal()
                MarginRow(row.columns.toList(), row.coefficients.map { it * inverse }, row.rhs * inverse)
            }
        }
        val exactRows = keys.filterNotNull().toHashSet()
        var strict = 0L
        val result = rows.mapIndexed { index, row ->
            if (stop()) return null
            val key = keys[index]
            if (key == null || key.opposite() in exactRows) row else {
                strict++
                ExactRationalInequality(row.columns, row.coefficients, row.rhs, strict = true)
            }
        }
        observe("InteriorStrictRows", strict)
        if (strict == 0L) return null
        count("InteriorQueries")
        return result
    }

    private data class MarginRow(
        val columns: List<Int>,
        val coefficients: List<BigFraction>,
        val rhs: BigFraction,
    ) {
        fun opposite() = MarginRow(columns, coefficients.map { it.negated() }, rhs.negated())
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

    private fun renderPins(pins: List<Pin>) =
        pins.joinToString(",") { "${query.coordinates[it.column].id}:${it.value}" }

    private data class CheckedConflict(val support: List<Pair<Int, BigFraction>>, val pins: List<Pin>)

    private inner class Pin(val column: Int, val upper: Boolean) {
        private val coordinate get() = query.coordinates[column]
        val value get() = if (upper) BigFraction.ZERO else BigFraction.ONE
        fun addTo(condition: SourceCondition) = condition.bound(coordinate, value, upper)
        fun assumption() = SourceDerivation.Assumption(coordinate, upper)
        fun row() = SourceInequality(mapOf(coordinate to if (upper) BigFraction.ONE else BigFraction.MINUS_ONE),
            if (upper) BigFraction.ZERO else BigFraction.MINUS_ONE).row(template.indices)
    }

    private companion object {
        val SELECTED = setOf(CutFamily.SOURCE_AGGREGATION, CutFamily.AGGREGATION_MIR)
        val UNRESOLVED = setOf(0, 1, 2, 4, 6, 9)
    }
}
