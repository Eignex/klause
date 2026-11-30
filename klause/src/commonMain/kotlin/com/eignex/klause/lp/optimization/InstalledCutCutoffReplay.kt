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
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutCutoffReplay(
    private val query: LinearAuthorityQuery,
    private val template: LinearAuthorityTemplate,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private data class Observation(val cutoff: BigFraction, val condition: SourceCondition, val trace: String)
    private data class Side(val row: SourceInequality, val proof: SourceDerivation, val cut: Int? = null)
    private data class Contrast(val checked: Boolean, val supported: List<Pair<Int, BigFraction>> = emptyList())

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
            55 to 87 -> EGOUT_THRESHOLDS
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
        val branches = (condition.lower.map { Triple(it.key, it.value, false) } +
            condition.upper.map { Triple(it.key, it.value, true) }).map { (coordinate, endpoint, upper) ->
            val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
            Side(SourceInequality(mapOf(coordinate to sign), endpoint * sign),
                SourceDerivation.Assumption(coordinate, upper))
        }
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
        val parentRows = (parent.map { it.row } + cutoff).map { it.row(template.indices) }
        val point = compactPoint(parentRows, condition)
            ?: if (!stop()) sourceLpPoint(parentRows, query.coordinates.size, budget, stop) else null
        if (point == null || !point.satisfiesSourceRows(parentRows, stop) || stop()) {
            observe("ParentPointUnavailable", 1)
            return
        }
        if (point.satisfiesSourceRows(installed.map { it.row.row(template.indices) }, stop) || stop()) return
        observe("NovelRefutation", 1)
        val coordinates = query.coordinates.indices.joinToString(",") {
            val coordinate = query.coordinates[it]
            "${coordinate.kind.name}/${coordinate.id}:${point[it]}"
        }
        println("FINITE_CUT_CUTOFF_PARENT ${observation.trace} cutoff=${observation.cutoff} point=$coordinates")
    }

    private fun compactPoint(
        rows: List<ExactRationalInequality>, condition: SourceCondition,
    ): List<BigFraction>? {
        val fixed = HashMap<Int, BigFraction>()
        val lower = condition.lower
        val upper = condition.upper
        for (coordinate in lower.keys + upper.keys) {
            val sourceLower = source.premise("int/${coordinate.id}/lower")?.inequality
            val sourceUpper = source.premise("int/${coordinate.id}/upper")?.inequality
            val low = lower[coordinate] ?: sourceLower?.takeIf {
                it.supportSize == 1 && !it.strict && it.coefficient(coordinate) == BigFraction.MINUS_ONE
            }?.rhs?.negated()
            val high = upper[coordinate] ?: sourceUpper?.takeIf {
                it.supportSize == 1 && !it.strict && it.coefficient(coordinate) == BigFraction.ONE
            }?.rhs
            if (low != null && low == high) fixed[template.indices.getValue(coordinate)] = low
        }
        if (fixed.isEmpty()) return null
        val columns = query.coordinates.indices.filter { it !in fixed }
        val remap = IntArray(query.coordinates.size) { -1 }
        columns.forEachIndexed { index, original -> remap[original] = index }
        val compact = rows.mapNotNull { row ->
            if (stop()) return null
            val kept = ArrayList<Int>()
            val coefficients = ArrayList<BigFraction>()
            var rhs = row.rhs
            for ((index, column) in row.columns.withIndex()) {
                val value = fixed[column]
                if (value == null) {
                    kept += remap[column]
                    coefficients += row.coefficients[index]
                } else rhs -= row.coefficients[index] * value
            }
            if (kept.isEmpty()) {
                if (rhs < BigFraction.ZERO || rhs.isZero && row.strict) return null
                null
            } else ExactRationalInequality(kept.toIntArray(), coefficients, rhs, row.strict)
        }
        val point = if (columns.isEmpty()) emptyList() else sourceLpPoint(compact, columns.size, budget, stop)
            ?: return null
        return query.coordinates.indices.map { fixed[it] ?: point[remap[it]] }
    }

    private fun assess(
        sides: List<Side>, cutoff: SourceInequality, cutoffProof: SourceDerivation,
        context: SourceProofContext, observation: Observation, arm: String,
    ): Contrast {
        val rows = sides.map { it.row.row(template.indices) }
        val owner = LinearAuthorityLp(budget, retain = true, guidancePolicy = policy)
        try {
            repeat(20) {
                if (stop()) return Contrast(false)
                val result = owner.advance(rows, query.costs, query.constant, context.scope, stop,
                    emptySet(), unconditionalRows = true) ?: return Contrast(false)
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
                    return Contrast(false)
                }
            }
            observe("${arm}QuantumLimit", 1)
        } finally {
            budget.closeOwner(owner)
        }
        return Contrast(false)
    }

    private fun checkContrast(
        sides: List<Side>, weights: List<BigFraction>, cutoffProof: SourceDerivation?,
        context: SourceProofContext, observation: Observation, arm: String,
    ): Contrast? {
        val terms = weights.mapIndexedNotNull { index, weight ->
            if (weight.isZero) null else SourceDerivation.Combination.Term(weight, sides[index].proof)
        }.toMutableList()
        if (cutoffProof != null) terms += SourceDerivation.Combination.Term(BigFraction.ONE, cutoffProof)
        val artifact = SourceEvidence(context.scope, SourceClaim.Refutation, SourceDerivation.Combination(terms))
        val checker = stop or ExecutionControl {
            budget.observe(conflictCertification = 1L)
            false
        }
        if (SourceEvidenceVerifier(context).verify(artifact, checker) != SourceEvidenceCheck.Checked || stop()) {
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
        return Contrast(true, advertised)
    }

    private companion object {
        const val CUTOFF = "diagnostic/strict-objective-cutoff"
        val EGOUT_THRESHOLDS = listOf(
            "1 4648977937952711254 0:u:0,10:u:0,14:u:0,15:l:1,16:l:1,19:u:0,20:l:1,23:l:1,24:l:1,25:u:0,30:u:0,31:l:1,32:l:1,33:u:0,34:l:1,35:u:0,36:l:1,50:u:0,51:u:0,53:l:1,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 0:u:0,10:u:0,14:u:0,15:l:1,16:l:1,19:u:0,20:l:1,23:l:1,24:l:1,25:u:0,30:u:0,31:l:1,32:l:1,33:u:0,34:l:1,35:u:0,36:l:1,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 0:u:0,10:u:0,14:u:0,15:l:1,16:l:1,19:u:0,20:l:1,24:l:1,25:u:0,30:u:0,31:l:1,32:l:1,33:u:0,34:l:1,35:u:0,36:l:1,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 10:u:0,14:u:0,15:l:1,19:u:0,20:l:1,24:l:1,25:u:0,30:u:0,32:l:1,33:u:0,34:l:1,35:u:0,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 10:u:0,14:u:0,19:u:0,20:l:1,24:l:1,25:u:0,30:u:0,32:l:1,33:u:0,34:l:1,35:u:0,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 10:u:0,14:u:0,19:u:0,20:l:1,25:u:0,30:u:0,32:l:1,33:u:0,34:l:1,35:u:0,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 10:u:0,14:u:0,19:u:0,20:l:1,25:u:0,30:u:0,33:u:0,34:l:1,35:u:0,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
            "1 4648977937952711254 10:u:0,14:u:0,19:u:0,20:l:1,25:u:0,30:u:0,33:u:0,35:u:0,50:u:0,51:u:0,54:l:1,6:u:0 5766722133729879/8796093022208",
        )
        val RGN_THRESHOLDS = listOf(
            "1 4635484149223721829 0:u:0,15:l:1,16:u:0,18:u:0,24:u:0,42:u:0,48:l:1,67:u:0,69:l:1,70:u:0,73:u:0,74:u:0,99:l:1 2891866143425971/35184372088832",
            "1 4635484149223721829 15:u:0,16:u:0,17:u:0,19:u:0,20:u:0,22:u:0,23:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:l:1,47:u:0,48:u:0,49:u:0,91:u:0,92:u:0 2891866143425971/35184372088832",
            "1 4635484149223721829 15:u:0,16:u:0,17:u:0,19:u:0,20:u:0,22:u:0,23:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,46:l:1,47:u:0,48:u:0,49:u:0 2891866143425971/35184372088832",
            "2 4635484149223721830 15:u:0,24:u:0,31:u:0,34:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,70:l:1,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,93:u:0,95:u:0,96:u:0 5783732286851943/70368744177664",
            "1 4635484149223721829 0:u:0,15:u:0,16:u:0,18:u:0,19:l:1,21:u:0,24:u:0,42:u:0,48:l:1,65:u:0,67:u:0,68:u:0,69:u:0,70:u:0,73:u:0,74:u:0,99:l:1 2891866143425971/35184372088832",
            "2 4635484149223721830 0:u:0,15:u:0,16:l:1,18:u:0,19:u:0,21:u:0,22:u:0,40:u:0,43:u:0,49:u:0,73:l:1,97:l:1,98:u:0,99:u:0 5783732286851943/70368744177664",
            "1 4635484149223721829 0:u:0,15:u:0,16:u:0,18:u:0,21:u:0,24:u:0,42:u:0,48:l:1,65:u:0,67:u:0,68:u:0,69:u:0,70:u:0,73:u:0,74:u:0,99:l:1 2891866143425971/35184372088832",
            "2 4635484149223721830 15:u:0,24:u:0,31:u:0,34:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,71:u:0,72:u:0,73:u:0,74:l:1,90:u:0,91:u:0,93:u:0,95:u:0,96:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,24:u:0,31:u:0,34:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,71:u:0,72:u:0,73:u:0,74:u:0,90:u:0,91:u:0,93:u:0,95:u:0,96:u:0 5783732286851943/70368744177664",
            "1 4635484149223721829 15:u:0,16:u:0,17:u:0,19:u:0,20:u:0,22:u:0,23:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,45:u:0,47:u:0,48:u:0,49:u:0 2891866143425971/35184372088832",
            "2 4635484149223721830 0:u:0,15:u:0,16:u:0,18:u:0,19:u:0,21:u:0,22:u:0,40:u:0,41:u:0,43:u:0,49:u:0,73:l:1,97:l:1,98:u:0,99:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,24:u:0,34:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,71:u:0,72:u:0,90:u:0,91:u:0,93:u:0,95:u:0,96:u:0 5783732286851943/70368744177664",
            "1 4635484149223721829 0:u:0,16:u:0,18:u:0,24:u:0,42:u:0,48:l:1,67:u:0,69:l:1,70:u:0,73:u:0,74:u:0,99:l:1 2891866143425971/35184372088832",
            "2 4635484149223721830 15:u:0,24:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,71:u:0,72:u:0,90:u:0,91:u:0,93:u:0,95:u:0,96:u:0 5783732286851943/70368744177664",
            "2 4635484149223721830 15:u:0,24:u:0,40:u:0,41:u:0,42:u:0,43:u:0,44:u:0,46:u:0,47:u:0,48:u:0,49:u:0,65:u:0,66:u:0,67:u:0,68:u:0,69:u:0,71:u:0,72:u:0,90:u:0,91:u:0,93:u:0,96:u:0 5783732286851943/70368744177664",
            "1 4635484149223721829 0:u:0,24:u:0,42:u:0,48:l:1,67:u:0,69:l:1,70:u:0,73:u:0,74:u:0,99:l:1 2891866143425971/35184372088832",
        )
    }
}
