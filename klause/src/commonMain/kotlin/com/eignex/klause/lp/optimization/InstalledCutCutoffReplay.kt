package com.eignex.klause.lp.optimization

import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.bareissEchelon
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
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.time.TimeSource.Monotonic

internal typealias FrozenCutoffReceiver =
    (SourceProofContext, SourceEvidence, Double, (ExecutionControl) -> List<SourceEvidence>) -> Unit

internal class InstalledCutCutoffReplay(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
    private val onFrozenBound: FrozenCutoffReceiver? = null,
) {
    private data class FrozenContrast(val weights: Map<String, BigFraction>, val point: List<BigFraction>)
    private data class Observation(
        val cutoff: BigFraction, val condition: SourceCondition, val trace: String, val frozen: FrozenContrast?,
        val operand: Double,
    )
    private data class Side(
        val row: SourceInequality, val proof: SourceDerivation, val cut: Int? = null,
        val selected: Boolean = cut != null,
    )
    private data class Contrast(
        val checked: Boolean, val supported: List<Pair<Int, BigFraction>> = emptyList(),
        val derivation: SourceDerivation.Combination? = null, val point: List<BigFraction>? = null,
    )

    private val source = query.context
    private val funding = SourceLpFunding(160_000_000L, 192L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 512, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L,
        certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
            maxWork = 5_000_000L, maxAllocation = 48L * 1024 * 1024, maxAttempts = 1))

    fun inspect(
        scopes: List<String>, checkedWeights: List<BigFraction>? = null, verifyAtTarget: Boolean = false,
    ) {
        val started = Monotonic.markNow()
        funding.grant(Long.MAX_VALUE)
        try {
            val semantics = source.semantics
            if (semantics?.usesFeasibilityEnvelope != true ||
                semantics.effective.numericAuthority != NumericAuthority.BINARY64_LITERALS) {
                observe("AuthorityUnavailable", 1)
                return
            }
            if ((source.scope.condition != SourceCondition() && checkedWeights == null && !verifyAtTarget) ||
                !source.affineObjectiveAvailable ||
                source.coordinates != query.coordinates.toSet() ||
                source.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) {
                observe("UnsupportedScope", 1)
                return
            }
            val originals = query.cited.indices.mapNotNull { index ->
                val premise = query.cited[index].second as? SourceDerivation.Premise
                if (index < template.numeric.premiseCount && index !in query.inactive && premise != null) {
                    val row = source.premise(premise.id)?.inequality ?: return
                    Side(row, premise)
                } else null
            }
            if (originals.size != source.premiseCount) {
                observe("OriginalRowsUnavailable", 1)
                return
            }
            val activeCuts = template.cuts?.rows.orEmpty().withIndex().mapNotNull { (id, cut) ->
                if (id in query.installedCuts && id in query.checkedCuts) {
                    Side(cut.inequality, cut.derivation, id,
                        cut.family == CutFamily.SOURCE_AGGREGATION || cut.family == CutFamily.AGGREGATION_MIR)
                } else null
            }
            val installed = activeCuts.filter { it.selected }
            observe("Installed", installed.size.toLong())
            if (installed.isEmpty()) return
            val ids = installed.joinToString(",") { it.cut.toString() }
            println("FINITE_CUT_CUTOFF_MASK installed=$ids")
            val checkedRows = if (checkedWeights != null) {
                require(checkedWeights.size == query.cited.size)
                val byRow = activeCuts.associateBy { it.row to it.proof }
                query.cited.map { (row, proof) -> byRow[row to proof] ?: Side(row, proof) }
            } else null
            for (text in scopes) {
                if (stop()) break
                val observation = parse(text) ?: continue
                if (checkedWeights != null && observation.condition != source.scope.condition) {
                    observe("CapturedScopeMismatch", 1)
                    continue
                }
                if ((verifyAtTarget || observation.frozen != null) && !verifyInstalled(observation, installed)) {
                    observe("MaskUnavailableAtScope", 1)
                    continue
                }
                observe("Scopes", 1)
                println("FINITE_CUT_CUTOFF_SCOPE ${observation.trace} cutoff=${observation.cutoff}")
                probe(observation, originals, installed, checkedRows, checkedWeights)
            }
        } finally {
            observe("Work", funding.spent)
            observe("Allocation", funding.allocated)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("Stopped", 1)
        }
    }

    private fun verifyInstalled(observation: Observation, installed: List<Side>): Boolean {
        val target = source.scope.copy(condition = observation.condition)
        val verifier = SourceEvidenceVerifier(source.atScope(target))
        val token = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            false
        }
        return installed.all { cut ->
            verifier.verify(SourceEvidence(target, SourceClaim.Consequence(cut.row), cut.proof), token) ==
                SourceEvidenceCheck.Checked
        } && !stop()
    }

    private fun parse(text: String): Observation? {
        val fields = text.split(' ')
        if (fields.size !in 3..4 && fields.size != 6) return null
        val operand = Double.fromBits(fields[1].toLongOrNull() ?: return null)
        val operandValue = BigFraction.ofDouble(operand) ?: return null
        val value = fields.getOrNull(3)?.let { rational(it) ?: return null } ?: operandValue
        var condition = SourceCondition()
        if (fields[2] != "root") for (side in fields[2].split(',')) {
            val parts = side.split(':')
            if (parts.size != 3) return null
            val coordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, parts[0].toIntOrNull() ?: return null)
            if (coordinate !in template.indices) return null
            val endpoint = BigFraction.ofLong(parts[2].toLongOrNull() ?: return null)
            when (parts[1]) {
                "u" -> condition = condition.bound(coordinate, endpoint, upper = true)
                "l" -> condition = condition.bound(coordinate, endpoint, upper = false)
                "e" -> condition = condition.bound(coordinate, endpoint, upper = true)
                    .bound(coordinate, endpoint, upper = false)
                else -> return null
            }
        }
        if (condition.lower.any { (coordinate, lower) -> condition.upper[coordinate]?.let { it < lower } == true }) {
            return null
        }
        val frozen = if (fields.size == 6) parseFrozen(fields[4], fields[5]) ?: return null else null
        return Observation(value, condition, fields.take(4).joinToString(" "), frozen, operand)
    }

    private fun rational(value: String): BigFraction? {
        val parts = value.split('/')
        if (parts.size !in 1..2 || parts.any { !it.matches(Regex("-?[0-9]+")) }) return null
        val denominator = parseBigInt(parts.getOrElse(1) { "1" })
        if (denominator.signum() <= 0) return null
        return BigFraction.of(parseBigInt(parts[0]), denominator)
    }

    private fun parseFrozen(weights: String, point: String): FrozenContrast? {
        val weightEntries = linkedMapOf<String, BigFraction>()
        for (term in weights.split(',')) {
            val parts = term.split('*')
            if (parts.size != 2) return null
            val weight = rational(parts[0]) ?: return null
            if (weight <= BigFraction.ZERO || weightEntries.put(parts[1], weight) != null) return null
        }
        val pointEntries = linkedMapOf<String, BigFraction>()
        for (term in point.split(',')) {
            val parts = term.split(':')
            if (parts.size != 2) return null
            val value = rational(parts[1]) ?: return null
            if (pointEntries.put(parts[0], value) != null) return null
        }
        if (pointEntries.size != query.coordinates.size) return null
        val ordered = query.coordinates.map { pointEntries["${it.kind.name}/${it.id}"] ?: return null }
        return FrozenContrast(weightEntries, ordered)
    }

    private fun sideName(side: Side): String? {
        val cut = side.cut
        if (cut != null) return "cut/$cut"
        return when (val proof = side.proof) {
            is SourceDerivation.Premise -> proof.id
            is SourceDerivation.Assumption -> "branch/${proof.coordinate.id}/${proof.upper}"
            else -> null
        }
    }

    private fun probe(
        observation: Observation, originals: List<Side>, installed: List<Side>,
        checkedRows: List<Side>?, checkedWeights: List<BigFraction>?,
    ) {
        val condition = observation.condition
        val branches = branchSides(condition)
        val root = source.scope
        val scope = root.copy(revision = root.revision.copy(identity = "${root.revision.identity}/diagnostic/" +
            observation.cutoff), condition = condition)
        val cutoff = SourceInequality(query.coordinates.zip(query.costs).toMap(),
            observation.cutoff - query.constant, strict = true)
        val cutoffProof = SourceDerivation.Premise(CUTOFF)
        val context = SourceProofContext(scope, source.coordinates, source.premises + (CUTOFF to SourcePremise(cutoff)),
            source.objective, source.objectiveConstant, semantics = source.semantics)
        val parent = originals + branches
        val strengthened = parent + installed
        budget.observe(preparation = strengthened.size.toLong() + query.coordinates.size)
        funding.charge(0L, 128L * (strengthened.size + query.coordinates.size))
        observation.frozen?.let { frozen ->
            val byName = strengthened.indices.groupBy { sideName(strengthened[it]) }
            val weights = MutableList(strengthened.size) { BigFraction.ZERO }
            for ((name, weight) in frozen.weights) {
                val index = byName[name]?.singleOrNull()
                if (index == null) {
                    observe("FrozenRowsUnavailable", 1)
                    return
                }
                weights[index] = weight
            }
            val proof = checkContrast(strengthened, weights, cutoffProof, context, observation, "Selected") ?: return
            if (proof.supported.isEmpty() || stop()) return
            observe("CutSupportedConflict", 1)
            val rows = (parent.map { it.row } + cutoff).map { it.row(template.indices) }
            val supportedIds = proof.supported.mapTo(HashSet()) { it.first }
            val supportedRows = installed.filter { it.cut in supportedIds }.map { it.row.row(template.indices) }
            budget.observe(refinement = frozen.point.size + rows.sumOf { 1L + it.columns.size })
            if (frozen.point.satisfiesSourceRows(rows, stop) &&
                !frozen.point.satisfiesSourceRows(supportedRows, stop) && !stop()) {
                observe("FrozenParentChecked", 1)
                recordParent(observation, condition, frozen.point)
                onFrozenBound?.let { receive ->
                    val originalScope = source.scope.copy(condition = condition)
                    val derivation = checkNotNull(proof.derivation)
                    val weightedRows = SourceDerivation.Combination(derivation.terms.dropLast(1))
                    val bound = SourceEvidence(originalScope, SourceClaim.Bound(observation.cutoff * query.sign),
                        LinearPinnedObjective(weightedRows))
                    val target = source.atScope(originalScope)
                    if (SourceEvidenceVerifier(target).verify(bound, stop) == SourceEvidenceCheck.Checked && !stop()) {
                        observe("FrozenBoundChecked", 1)
                        receive(source, bound, observation.operand) { receiverStop ->
                            val family = template.cuts?.rows.orEmpty()
                            val projector = RootCutCoverProjection(query, receiverStop,
                                { work, _ -> receiverStop.charge(work) }, { _, _ -> })
                            proof.supported.mapNotNull { (id, _) ->
                                family.getOrNull(id)?.let(projector::project)
                            }
                        }
                    } else observe("FrozenBoundDeclined", 1)
                }
            } else observe("FrozenParentDeclined", 1)
            return
        }
        val selected = if (checkedRows != null && checkedWeights != null) {
            checkContrast(checkedRows, checkedWeights, cutoffProof, context, observation, "Selected") ?: return
        } else assess(strengthened, cutoff, cutoffProof, context, observation, "Selected")
        if (!selected.checked || stop()) return
        if (selected.supported.isEmpty()) {
            observe("CutFreeConflict", 1)
            return
        }
        observe("CutSupportedConflict", 1)
        val opposite = assess(parent, cutoff, cutoffProof, context, observation, "Original")
        if (opposite.checked) {
            observe("CutFreeConflict", 1)
            return
        }
        val point = recoverParent(parent, cutoff, installed, opposite.point, scope, "Full")
        if (point != null) {
            recordParent(observation, condition, point)
            return
        }
        val proof = selected.derivation ?: return
        val supporting = proof.terms.mapNotNull { it.derivation as? SourceDerivation.Assumption }
            .fold(SourceCondition()) { reduced, cited ->
                val endpoint = condition.boundValue(cited.coordinate, cited.upper) ?: return
                reduced.bound(cited.coordinate, endpoint, cited.upper)
            }
        val supportingContext = context.atScope(scope.copy(condition = supporting))
        if (supporting == condition || stop() || !checkProof(supportingContext, proof)) {
            observe("ParentPointUnavailable", 1)
            return
        }
        observe("SupportingRefutationChecked", 1)
        println("FINITE_CUT_CUTOFF_SUPPORT ${observation.trace} support=${render(supporting)}")
        val reducedParent = originals + branchSides(supporting)
        val guidance = assess(reducedParent, cutoff, cutoffProof, supportingContext, observation, "SupportingOriginal")
        if (guidance.checked) {
            observe("CutFreeConflict", 1)
            return
        }
        val reduced = recoverParent(reducedParent, cutoff, installed, guidance.point, supportingContext.scope, "Supporting")
        if (reduced == null) observe("ParentPointUnavailable", 1)
        else recordParent(observation, supporting, reduced)
    }

    private fun recoverParent(
        parent: List<Side>, cutoff: SourceInequality, installed: List<Side>, candidate: List<BigFraction>?,
        scope: SourceScope, label: String,
    ): List<BigFraction>? {
        if (stop()) return null
        val columns = query.coordinates.size
        val originalRows = parent.map { it.row.row(template.indices) }
        val rows = originalRows + cutoff.row(template.indices)
        val installedRows = installed.map { it.row.row(template.indices) }
        val equalities = exactOppositeRows(originalRows, stop) ?: return null
        val solveEqualities = exactEqualityProjection(equalities.toList(), columns, stop) ?: return null
        observe("EqualityRows", equalities.size.toLong())
        val verificationWork = columns + rows.sumOf { 1L + it.columns.size }
        fun accepts(proposed: List<BigFraction>): Boolean {
            budget.observe(refinement = verificationWork)
            return proposed.satisfiesSourceRows(rows, stop) &&
                !proposed.satisfiesSourceRows(installedRows, stop) && !stop()
        }
        fun recover(proposal: List<BigFraction>?, origin: String, repair: Boolean = false): List<BigFraction>? {
            if (proposal == null || proposal.size != columns || stop()) return null
            observe("${origin}${label}Parent", 1)
            val point = exactRationalPoint(proposal, stop, project = solveEqualities, verify = ::accepts)
                ?: if (repair) exactBoundaryPoint(proposal, originalRows, equalities, solveEqualities, stop, ::accepts)
                    ?.also { observe("Boundary${label}Parent", 1) }
                else null
            if (point != null && !stop()) {
                val violated = installedRows.indices.filter { !point.satisfiesSourceRows(listOf(installedRows[it]), stop) }
                if (stop()) return null
                val cutIds = violated.joinToString(",") { installed[it].cut.toString() }
                println("FINITE_CUT_CUTOFF_PARENT_ACCEPTED label=$label proposal=$origin violated=$cutIds")
            } else if (!stop()) {
                val projected = solveEqualities(proposal) ?: return null
                val violations = rows.indices.filter { !projected.satisfiesSourceRows(listOf(rows[it]), stop) }
                val rowIds = violations.take(8).joinToString(",") { index ->
                    when (val derivation = parent.getOrNull(index)?.proof) {
                        is SourceDerivation.Premise -> derivation.id
                        is SourceDerivation.Assumption -> "branch/${derivation.coordinate.id}/${derivation.upper}"
                        else -> CUTOFF
                    }
                }
                println("FINITE_CUT_CUTOFF_NATIVE_PARENT label=$label proposal=$origin " +
                    "violations=${violations.size} first=$rowIds " +
                    "objective=${objective(projected)} point=${renderPoint(proposal)}")
            }
            return point.takeUnless { stop() }
        }
        recover(candidate, "Raw")?.let { return it }
        if (candidate != null && candidate.size == columns) {
            recoverScaledParent(candidate, rows, ::accepts)?.let { exact ->
                observe("Scaled${label}ParentAccepted", 1)
                return exact
            }
        }
        for (includeInteger in listOf(false, true)) {
            if (stop()) return null
            var tightened = 0L
            val buffered = originalRows.mapIndexed { index, row ->
                val premise = parent[index].proof as? SourceDerivation.Premise
                val includesReal = row.columns.any { query.coordinates[it].kind == SourceCoordinate.Kind.Real }
                if (premise?.id?.startsWith("factor/") != true || row in equalities ||
                    (!includeInteger && !includesReal)) row else {
                    tightened++
                    ExactRationalInequality(row.columns, row.coefficients, row.rhs - PARENT_BUFFER, row.strict)
                }
            }
            observe(if (includeInteger) "AllBufferedRows" else "BufferedRows", tightened)
            val origin = if (includeInteger) "AllBuffered" else "Buffered"
            if (tightened > 0L) recover(bufferedParent(buffered, scope), origin, repair = true)?.let { return it }
        }
        return null
    }

    private fun recoverScaledParent(
        origin: List<BigFraction>,
        rows: List<ExactRationalInequality>,
        accepts: (List<BigFraction>) -> Boolean,
    ): List<BigFraction>? {
        // In the new coordinates y = gain * (x - origin), tiny source residuals stay visible to pricing.
        val radius = BigFraction.ofLong(16)
        for (gain in SCALES) {
            val narrowed = ArrayList<ExactRationalInequality>()
            for (row in rows) {
                if (stop()) return null
                budget.observe(refinement = 1L + row.columns.size)
                var activity = BigFraction.ZERO
                var width = BigFraction.ZERO
                for (index in row.columns.indices) {
                    val coefficient = row.coefficients[index]
                    activity += coefficient * origin[row.columns[index]]
                    width += if (coefficient.signum() < 0) coefficient.negated() else coefficient
                }
                val rhs = (row.rhs - activity) * gain
                val maximum = width * radius
                if (rhs > maximum || (rhs == maximum && !row.strict)) continue
                narrowed += ExactRationalInequality(row.columns, row.coefficients, rhs, row.strict)
            }
            for (column in origin.indices) {
                if (stop()) return null
                narrowed += ExactRationalInequality(intArrayOf(column), listOf(BigFraction.ONE), radius)
                narrowed += ExactRationalInequality(intArrayOf(column), listOf(BigFraction.MINUS_ONE), radius)
            }
            observe("ScaledParentRows", narrowed.size.toLong())
            observe("ScaledParentAttempts", 1)
            val offset = sourceLpPoint(narrowed, origin.size, budget, stop) ?: continue
            val inverse = gain.reciprocal()
            val restored = origin.indices.map { origin[it] + offset[it] * inverse }
            if (accepts(restored) && !stop()) return restored
            observe("ScaledParentRejected", 1)
        }
        return null
    }

    private fun bufferedParent(rows: List<ExactRationalInequality>, scope: SourceScope): List<BigFraction>? {
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = policy)
        try {
            repeat(20) {
                if (stop()) return null
                val guide = owner.advance(rows, query.costs, query.constant, scope, stop, emptySet(),
                    unconditionalRows = true) ?: return null
                guide.point?.let { return it }
                if (!guide.paused) {
                    guide.termination?.let { observe("BufferedTermination${it.name}", 1) }
                    return null
                }
            }
            observe("BufferedQuantumLimit", 1)
        } finally {
            budget.closeOwner(owner)
        }
        return null
    }

    private fun recordParent(observation: Observation, condition: SourceCondition, point: List<BigFraction>) {
        observe("NovelRefutation", 1)
        println("FINITE_CUT_CUTOFF_PARENT ${observation.trace} cutoff=${observation.cutoff} " +
            "support=${render(condition)} objective=${objective(point)} point=${renderPoint(point)}")
    }

    private fun objective(point: List<BigFraction>) =
        point.indices.fold(query.constant) { total, i -> total + query.costs[i] * point[i] }

    private fun renderPoint(point: List<BigFraction>) = query.coordinates.indices.joinToString(",") {
        val coordinate = query.coordinates[it]
        "${coordinate.kind.name}/${coordinate.id}:${point[it]}"
    }

    private fun branchSides(condition: SourceCondition) =
        (condition.lower.map { Triple(it.key, it.value, false) } +
            condition.upper.map { Triple(it.key, it.value, true) }).map { (coordinate, endpoint, upper) ->
            val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
            Side(SourceInequality(mapOf(coordinate to sign), endpoint * sign), SourceDerivation.Assumption(coordinate, upper))
        }

    private fun render(condition: SourceCondition) =
        (condition.lower.map { "${it.key.id}:l:${it.value}" } + condition.upper.map { "${it.key.id}:u:${it.value}" })
            .sorted().joinToString(",").ifEmpty { "root" }

    private fun assess(
        sides: List<Side>, cutoff: SourceInequality, cutoffProof: SourceDerivation,
        context: SourceProofContext, observation: Observation, arm: String,
    ): Contrast {
        val rows = sides.map { it.row.row(template.indices) }
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = policy)
        var latestPoint: List<BigFraction>? = null
        try {
            repeat(20) {
                if (stop()) return Contrast(false)
                val result = owner.advance(rows, query.costs, query.constant, context.scope, stop,
                    emptySet(), unconditionalRows = true) ?: return Contrast(false)
                latestPoint = result.point ?: latestPoint
                val bound = result.result.result.lowerBound
                val conflict = result.coordinateConflictWeights ?: result.result.conflictWeights
                val candidate = if (conflict != null) conflict else result.result.boundWeights
                if (candidate?.size == rows.size && (conflict != null || bound != null && bound >= observation.cutoff)) {
                    checkContrast(sides, candidate, cutoffProof.takeIf { conflict == null }, context, observation, arm)
                        ?.let { return it }
                }
                if (!result.paused) {
                    result.termination?.let { observe("${arm}Termination${it.name}", 1) }
                    if (bound != null) println("FINITE_CUT_CUTOFF_BOUND ${observation.trace} arm=$arm bound=$bound")
                    val point = result.point
                    if (point != null && point.satisfiesSourceRows(rows + cutoff.row(template.indices), stop) && !stop()) {
                        observe("${arm}Feasible", 1)
                        if (arm == "Selected") {
                            println("FINITE_CUT_CUTOFF_FEASIBLE ${observation.trace} objective=${objective(point)} " +
                                "point=${renderPoint(point)}")
                        }
                    }
                    return Contrast(false, point = latestPoint)
                }
            }
            observe("${arm}QuantumLimit", 1)
        } finally {
            budget.closeOwner(owner)
        }
        return Contrast(false, point = latestPoint)
    }

    private fun checkContrast(
        sides: List<Side>, weights: List<BigFraction>, cutoffProof: SourceDerivation?,
        context: SourceProofContext, observation: Observation, arm: String,
    ): Contrast? {
        val terms = weights.mapIndexedNotNull { index, weight ->
            if (weight.isZero) null else SourceDerivation.Combination.Term(weight, sides[index].proof)
        }.toMutableList()
        if (cutoffProof != null) terms += SourceDerivation.Combination.Term(BigFraction.ONE, cutoffProof)
        val proof = SourceDerivation.Combination(terms)
        if (!checkProof(context, proof)) {
            observe("${arm}CertificateDeclined", 1)
            return null
        }
        val advertised = weights.indices.mapNotNull { index ->
            sides[index].takeIf { it.selected }?.cut?.let { it to weights[index] }
                ?.takeIf { it.second > BigFraction.ZERO }
        }
        val names = weights.indices.filter { !weights[it].isZero }.joinToString(",") { index ->
            val name = sideName(sides[index]) ?: "derived/$index"
            "${weights[index]}*$name"
        }
        val cutWeights = advertised.joinToString(",") { "${it.first}:${it.second}" }
        println("FINITE_CUT_CUTOFF_CONFLICT ${observation.trace} arm=$arm usesCutoff=${cutoffProof != null} " +
            "cutWeights=$cutWeights proof=$names")
        return Contrast(true, advertised, proof)
    }

    private fun checkProof(context: SourceProofContext, proof: SourceDerivation): Boolean {
        val artifact = SourceEvidence(context.scope, SourceClaim.Refutation, proof)
        val checker = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            false
        }
        return SourceEvidenceVerifier(context).verify(artifact, checker) == SourceEvidenceCheck.Checked && !stop()
    }

    private companion object {
        const val CUTOFF = "diagnostic/strict-objective-cutoff"
        val PARENT_BUFFER = BigFraction.ofLong(20_000_000).reciprocal()
        val SCALES = listOf(100_000_000L, 10_000_000_000L, 1_000_000_000_000L).map(BigFraction::ofLong)
    }
}

internal fun exactRationalPoint(
    candidate: List<BigFraction>, cancellation: ExecutionControl,
    project: (List<BigFraction>) -> List<BigFraction>? = { it },
    verify: (List<BigFraction>) -> Boolean,
): List<BigFraction>? {
    if (cancellation()) return null
    if (verify(candidate) && !cancellation()) return candidate
    project(candidate)?.let { if (verify(it) && !cancellation()) return it }
    for (tolerance in listOf(1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4)) {
        val proposed = candidate.map { value ->
            if (cancellation()) return null
            val approximate = value.toDouble()
            if (BigFraction.ofDouble(approximate) != value) value else {
                reconstructRational(approximate, tolerance = tolerance)?.let {
                    BigFraction.of(bigIntOf(it.numerator), bigIntOf(it.denominator))
                } ?: value
            }
        }
        if (verify(proposed) && !cancellation()) return proposed
        project(proposed)?.let { if (verify(it) && !cancellation()) return it }
    }
    return null
}

internal fun exactEqualityProjection(
    equalities: List<ExactRationalInequality>, columns: Int, stop: ExecutionControl,
): ((List<BigFraction>) -> List<BigFraction>?)? {
    if (stop()) return null
    if (equalities.isEmpty()) return { it }
    val matrix = ArrayList<SparseIntRow>()
    val rhs = equalities.map { row ->
        if (stop()) return null
        val nonzero = row.coefficients.indices.reversed().filter { !row.coefficients[it].isZero }
        val values = nonzero.map { row.coefficients[it] }
        val scale = values.fold(row.rhs.den) { common, value -> (common / common.gcd(value.den)) * value.den }
        val indices = IntArray(nonzero.size) { columns - 1 - row.columns[nonzero[it]] }
        matrix += SparseIntRow(indices, Array(values.size) { values[it].num * (scale / values[it].den) })
        row.rhs.num * (scale / row.rhs.den)
    }
    // Lowering puts the auxiliary objective column last. Resolve it before moving original coordinates.
    val echelon = bareissEchelon(matrix, columns, rhs.toTypedArray(), stop)
    if (stop() || echelon.inconsistent) return null
    return projection@{ point ->
        if (point.size != columns) return@projection null
        val repaired = point.toMutableList()
        for (i in echelon.rows.indices.reversed()) {
            if (stop()) return@projection null
            val row = echelon.rows[i]
            var remainder = BigFraction.of(echelon.rhs[i], BIG_ONE)
            for (entry in 1 until row.index.size) {
                remainder -= BigFraction.of(row.value[entry], BIG_ONE) * repaired[columns - 1 - row.index[entry]]
            }
            repaired[columns - 1 - echelon.pivots[i]] = remainder * BigFraction.of(BIG_ONE, row.value[0])
        }
        repaired
    }
}

private data class EqualityKey(val terms: List<Pair<Int, BigFraction>>, val rhs: BigFraction) {
    fun opposite() = EqualityKey(terms.map { (column, value) -> column to value.negated() }, rhs.negated())
}

internal fun exactOppositeRows(
    rows: List<ExactRationalInequality>, stop: ExecutionControl,
): Set<ExactRationalInequality>? {
    val keys = rows.map { row ->
        if (stop()) return null
        val lead = row.coefficients.firstOrNull { !it.isZero }
        if (lead == null || row.strict) null else {
            val scale = (if (lead < BigFraction.ZERO) lead.negated() else lead).reciprocal()
            val terms = row.columns.indices.filter { !row.coefficients[it].isZero }
                .map { row.columns[it] to row.coefficients[it] * scale }
            EqualityKey(terms, row.rhs * scale)
        }
    }
    val present = keys.filterNotNull().toHashSet()
    return rows.indices.filter { keys[it]?.opposite() in present }.mapTo(linkedSetOf()) { rows[it] }
}

internal fun exactBoundaryPoint(
    proposal: List<BigFraction>, rows: List<ExactRationalInequality>, equalities: Set<ExactRationalInequality>,
    project: (List<BigFraction>) -> List<BigFraction>?, stop: ExecutionControl, verify: (List<BigFraction>) -> Boolean,
): List<BigFraction>? {
    val active = equalities.toMutableSet()
    var point = project(proposal) ?: return null
    repeat(8) {
        if (stop()) return null
        val previouslyActive = active.size
        for (row in rows) {
            if (stop()) return null
            if (!row.strict && !point.satisfiesSourceRows(listOf(row), stop)) active += row
        }
        if (active.size == previouslyActive) return null
        val adjust = exactEqualityProjection(active.toList(), proposal.size, stop) ?: return null
        point = adjust(proposal) ?: return null
        if (verify(point) && !stop()) return point
    }
    return null
}
