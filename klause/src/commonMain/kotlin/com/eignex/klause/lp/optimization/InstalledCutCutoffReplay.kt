package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.bareissEchelon
import com.eignex.klause.lp.satisfiesSourceRows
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

internal class InstalledCutCutoffReplay(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private data class Observation(val cutoff: BigFraction, val condition: SourceCondition, val trace: String)
    private data class Side(val row: SourceInequality, val proof: SourceDerivation, val cut: Int? = null)
    private data class Contrast(
        val checked: Boolean, val supported: List<Pair<Int, BigFraction>> = emptyList(),
        val derivation: SourceDerivation.Combination? = null, val point: List<BigFraction>? = null,
    )

    private val source = query.context
    private val funding = SourceLpFunding(160_000_000L, 192L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 64, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }
    private val policy = SparseSourceLpPolicy(quantum = 1_000_000L,
        certificate = ReconstructionLimits(maxCoordinates = Int.MAX_VALUE, maxEntries = Int.MAX_VALUE,
            maxWork = 5_000_000L, maxAllocation = 48L * 1024 * 1024, maxAttempts = 1))

    fun inspect(frozen: List<String>? = null) {
        val started = Monotonic.markNow()
        funding.grant(Long.MAX_VALUE)
        try {
            if (frozen == null && source.scope.revision.semantics != "absolute-tolerance-envelope-v1") return
            val scopes = frozen ?: replayScopes() ?: return
            if (source.scope.condition != SourceCondition() || !source.affineObjectiveAvailable ||
                source.coordinates != query.coordinates.toSet() ||
                source.premises.values.any { it.guards.isNotEmpty() || it.integerPins.isNotEmpty() }) return
            val originals = query.cited.indices.mapNotNull { index ->
                val premise = query.cited[index].second as? SourceDerivation.Premise
                if (index < template.numeric.premiseCount && index !in query.inactive && premise != null) {
                    val row = source.premise(premise.id)?.inequality ?: return
                    Side(row, premise)
                } else null
            }
            if (originals.size != source.premiseCount) return
            val installed = template.cuts?.rows.orEmpty().withIndex().mapNotNull { (id, cut) ->
                if (id in query.installedCuts && id in query.checkedCuts &&
                    (cut.family == CutFamily.SOURCE_AGGREGATION || cut.family == CutFamily.AGGREGATION_MIR)) {
                    Side(cut.inequality, cut.derivation, id)
                } else null
            }
            observe("Installed", installed.size.toLong())
            if (installed.isEmpty()) return
            println("FINITE_CUT_CUTOFF_MASK installed=${installed.joinToString(",") { it.cut.toString() }}")
            for (text in scopes) {
                if (stop()) break
                val observation = parse(text) ?: continue
                observe("Scopes", 1)
                println("FINITE_CUT_CUTOFF_SCOPE $text cutoff=${observation.cutoff}")
                probe(observation, originals, installed)
            }
        } finally {
            observe("Work", funding.spent)
            observe("Allocation", funding.allocated)
            observe("Nanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("Stopped", 1)
        }
    }

    private fun replayScopes(): List<String>? {
        val integers = query.coordinates.count { it.kind == SourceCoordinate.Kind.Integer }
        val reals = query.coordinates.size - integers
        return when (integers to reals) {
            100 to 81 -> RGN_THRESHOLDS
            else -> null
        }
    }

    private fun parse(text: String): Observation? {
        val fields = text.split(' ')
        if (fields.size !in 3..4) return null
        val operand = BigFraction.ofDouble(Double.fromBits(fields[1].toLongOrNull() ?: return null)) ?: return null
        val value = fields.getOrNull(3)?.let { exact ->
            val parts = exact.split('/')
            if (parts.size !in 1..2 || parts.any { !it.matches(Regex("-?[0-9]+")) }) return null
            val denominator = parseBigInt(parts.getOrElse(1) { "1" })
            if (denominator.signum() <= 0) return null
            BigFraction.of(parseBigInt(parts[0]), denominator)
        } ?: operand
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
        return Observation(value, condition, text)
    }

    private fun probe(observation: Observation, originals: List<Side>, installed: List<Side>) {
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
        val selected = assess(strengthened, cutoff, cutoffProof, context, observation, "Selected")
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
            sides[index].cut?.let { it to weights[index] }?.takeIf { it.second > BigFraction.ZERO }
        }
        val names = weights.indices.filter { !weights[it].isZero }.joinToString(",") { index ->
            val cut = sides[index].cut
            val proof = sides[index].proof
            val name = when {
                cut != null -> "cut/$cut"
                proof is SourceDerivation.Premise -> proof.id
                proof is SourceDerivation.Assumption -> "branch/${proof.coordinate.id}/${proof.upper}"
                else -> error("unknown citation in cutoff replay")
            }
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
        val RGN_THRESHOLDS = listOf(
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,41:u:0,42:u:0,66:u:0,67:u:0,70:l:1,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,95:u:0,96:u:0,97:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,40:l:1,41:u:0,42:u:0,45:u:0,48:u:0,66:u:0,70:u:0,73:u:0,90:u:0,91:u:0,92:u:0,94:u:0,95:u:0,96:l:1,97:u:0,98:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,40:l:1,41:u:0,42:u:0,45:u:0,48:u:0,66:u:0,70:u:0,73:u:0,90:u:0,91:u:0,92:u:0,93:l:1,94:u:0,95:u:0,96:u:0,97:u:0,98:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,46:u:0,47:l:1,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,72:u:0,90:u:0,91:u:0,92:l:1,93:u:0,94:u:0,96:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,46:u:0,47:l:1,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,72:u:0,90:u:0,91:u:0,93:u:0,94:l:1,96:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,41:u:0,42:u:0,45:u:0,48:u:0,66:u:0,67:l:1,70:u:0,73:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,95:u:0,96:u:0,97:u:0,98:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,46:u:0,47:l:1,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:u:0,72:u:0,90:u:0,91:u:0,93:l:1,96:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 17:u:0,47:u:0,56:u:0,58:u:0,59:u:0,60:u:0,61:u:0,62:u:0,63:u:0,64:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:u:0,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,92:u:0,93:l:1,94:u:0,96:u:0,97:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 46:u:0,47:u:0,49:u:0,55:u:0,56:u:0,57:u:0,59:u:0,60:u:0,61:u:0,62:u:0,63:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:u:0,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 46:u:0,47:u:0,49:u:0,55:u:0,56:u:0,57:u:0,59:u:0,60:u:0,62:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:u:0,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 17:u:0,47:u:0,56:u:0,59:u:0,60:u:0,61:u:0,62:u:0,63:u:0,64:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:u:0,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,92:u:0,93:l:1,94:u:0,96:u:0,97:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,23:u:0,40:u:0,41:u:0,47:u:0,59:l:1,60:u:0,62:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:u:0,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0,98:u:0,99:u:0 722966535856493/8796093022208",
            "4 4635737451378456922 0:u:0,15:l:1,34:u:0,35:u:0,37:u:0,38:u:0,40:u:0,41:u:0,43:u:0,44:u:0,45:l:1,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,15:l:1,34:u:0,35:u:0,37:u:0,38:u:0,40:u:0,41:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,15:l:1,34:u:0,37:u:0,38:u:0,40:u:0,41:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,15:l:1,34:u:0,37:u:0,38:u:0,40:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,15:l:1,34:u:0,38:u:0,40:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,15:l:1,38:u:0,40:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "3 4635737451378456921 0:u:0,15:l:1,40:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 3018517220793517/35184372088832",
            "4 4635737451378456922 0:u:0,15:l:1,40:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "3 4635737451378456921 0:u:0,15:l:1,40:u:0,43:u:0,44:u:0,46:u:0,49:u:0,73:l:1,74:u:0,99:l:1 3018517220793517/35184372088832",
            "4 4635737451378456922 0:u:0,15:l:1,40:u:0,43:u:0,44:u:0,46:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "3 4635737451378456921 0:u:0,15:l:1,40:u:0,43:u:0,44:u:0,49:u:0,73:l:1,74:u:0,99:l:1 3018517220793517/35184372088832",
            "4 4635737451378456922 0:u:0,15:l:1,40:u:0,43:u:0,44:u:0,49:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,41:u:0,42:u:0,66:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,46:u:0,65:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,41:u:0,42:u:0,67:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0,41:u:0,45:u:0,48:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,47:u:0,69:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,47:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 15:u:0,16:u:0,17:u:0,18:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0,41:u:0,48:u:0 722966535856493/8796093022208",
            "4 4635737451378456922 0:u:0,40:u:0,43:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,40:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635737451378456922 0:u:0,73:l:1,74:u:0,99:l:1 6037034441587035/70368744177664",
            "4 4635484149223721831 66:u:0,67:u:0,69:u:0,70:u:0,72:u:0,73:u:0,74:u:0 722966535856493/8796093022208",
            "4 4635484149223721831 66:u:0,69:u:0,70:u:0,72:u:0,73:u:0,74:u:0 722966535856493/8796093022208",
            "4 4635484149223721831 66:u:0,70:u:0,72:u:0,73:u:0,74:u:0 722966535856493/8796093022208",
            "4 4635484149223721831 66:u:0,70:u:0,73:u:0,74:u:0 722966535856493/8796093022208",
            "3 4635484149223721831 root 722966535856493/8796093022208",
            "2 4635484149223721830 15:u:0,18:l:1,19:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:u:0,47:u:0,49:u:0,65:l:1,67:u:0,69:u:0,90:u:0,91:u:0,92:u:0,94:u:0,95:l:1,96:u:0,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,42:u:0,44:u:0,47:u:0,49:l:1,65:u:0,69:u:0,72:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,95:u:0,96:u:0,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,19:u:0,20:u:0,22:u:0,23:u:0,40:u:0,41:u:0,42:u:0,43:l:1,44:u:0,45:u:0,46:u:0,47:u:0,48:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,18:l:1,19:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:u:0,47:u:0,49:u:0,67:l:1,90:u:0,91:u:0,92:u:0,93:l:1,94:u:0,96:u:0,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,18:l:1,19:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:u:0,47:u:0,49:u:0,67:l:1,72:u:0,90:u:0,91:u:0,92:u:0,94:l:1,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,19:u:0,22:u:0,23:l:1,40:u:0,41:u:0,42:u:0,43:l:1,44:u:0,45:u:0,46:u:0,47:u:0,48:u:0,65:u:0,67:u:0,69:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,19:u:0,22:u:0,23:l:1,40:u:0,41:u:0,42:u:0,43:l:1,44:u:0,45:u:0,46:u:0,47:u:0,48:u:0,65:u:0,67:u:0,69:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,19:u:0,22:u:0,23:l:1,40:u:0,41:u:0,42:u:0,43:l:1,44:u:0,45:u:0,46:u:0,47:u:0,48:u:0,65:u:0,69:u:0,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,18:l:1,19:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:u:0,47:u:0,49:u:0,65:u:0,67:u:0,69:u:0,90:u:0,91:u:0,92:u:0,94:u:0,95:l:1,96:u:0,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,18:l:1,19:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:u:0,47:u:0,49:u:0,67:l:1,90:u:0,91:u:0,92:u:0,93:u:0,94:u:0,96:u:0,97:u:0,98:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,18:l:1,19:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:u:0,47:u:0,49:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0,44:u:0,47:u:0,72:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,42:u:0,47:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,20:u:0,22:u:0,23:u:0,24:u:0,42:u:0,44:u:0,47:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,40:u:0,47:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0,44:u:0,47:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0,47:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0,44:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,16:u:0,17:u:0,18:u:0,19:u:0,21:u:0,22:u:0,23:u:0,24:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,17:u:0,18:u:0,19:u:0,20:u:0,21:u:0,22:u:0,23:u:0,24:u:0 5783732286851943/70368744177664",
        )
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
