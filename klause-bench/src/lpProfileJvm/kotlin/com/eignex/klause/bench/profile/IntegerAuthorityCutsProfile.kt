package com.eignex.klause.bench.profile

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.opb.OpbDocument
import com.eignex.klause.formats.opb.OpbStatement
import com.eignex.klause.formats.opb.OpbTerm
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.LinearAuthorityInvocation
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.plus
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat

/** Measures point separation or frontier traversal over the same exact binary source. */
object IntegerAuthorityCutsProfile {
    /** Verify the planned OPB bytes and measure one use of the point-selection policy. */
    @JvmStatic
    fun main(args: Array<String>) {
        val bytes = Files.readAllBytes(Path.of(args[2]))
        val hash = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes))
        check(hash == args[3]) { "Profile read a different OPB source than planned" }
        val document = Opb.parse(bytes.decodeToString())
        val source = bindIntegerSource(document, hash)
        val aggregate = args[4].toBooleanStrict()
        val report = when (args[0]) {
            "root" -> root(source, aggregate)
            "search" -> {
                val seed = args[5].toLong()
                val limit = args[6].toLong()
                val supplied = args[7].toBooleanStrict()
                val selected = args[8].split(',').map(String::toInt)
                search(source, document, aggregate, seed, limit, supplied, selected)
            }
            else -> error("Unknown profile phase ${args[0]}")
        }
        Files.writeString(Path.of(args[1]), "$report\n")
    }

    private fun root(source: SourceProofContext, aggregate: Boolean): JsonObject {
        val started = System.nanoTime()
        val (root, stats) = LinearAuthority(SourceLpBudget(), retainLp = true, aggregateCuts = aggregate).use {
            it.advanceWithPointCuts(source, ExecutionControl.Never) to it.cutObservations()
        }
        val elapsed = System.nanoTime() - started
        val checkStarted = System.nanoTime()
        SourceEvidenceVerifier(source.withLinearAuthority()).requireChecked(root.bound)
        val checkNs = System.nanoTime() - checkStarted
        return buildJsonObject {
            put("rootNs", elapsed)
            put("rootEvidenceCheckNs", checkNs)
            put("rootBound", boundValue(root.bound)?.toString())
            put("rootBoundFamilies", root.cutBoundFamilies.joinToString(","))
            put("rootStats", buildJsonObject { for ((name, count) in stats) put(name, JsonPrimitive(count)) })
        }
    }

    private fun search(
        source: SourceProofContext, document: OpbDocument, aggregate: Boolean, seed: Long, limit: Long,
        supplied: Boolean, selected: List<Int>,
    ): JsonObject {
        val initial = LongArray(document.numDeclaredVars)
        for (id in selected) initial[id - 1] = 1L
        val sample = Sample(BooleanArray(0), initial)
        val optimum = BigFraction.ofLong(-selected.size.toLong())
        check(witnessValue(document, sample) == optimum)
        val nodes = NodeBudget(limit)
        val params = TheoryParams(nodeBudget = nodes, maxDecisions = limit, randomSeed = seed,
            sourcePointCuts = true, sourceAggregateCuts = aggregate, sourceLpWorkLimit = 100_000_000L)
        val started = System.nanoTime()
        val result = LinearAuthorityInvocation(source, params, external = { sample.takeIf { supplied } },
            boundOrdered = true, observeExternalIncumbents = true).use { it.run { _, _ -> } }
        val elapsed = System.nanoTime() - started

        val checkStarted = System.nanoTime()
        val checker = SourceEvidenceVerifier(source.withLinearAuthority())
        checker.requireChecked(result.bound)
        checker.requireChecked(result.terminal)
        val terminal = result.terminal?.claim
        if (terminal != null) {
            check(terminal is SourceClaim.Optimal && terminal.value == SourceValue.Rational(optimum))
            check(witnessValue(document, terminal.sample) == optimum)
        }
        val witness = result.incumbent
        if (witness != null) check(witnessValue(document, witness) == result.value)
        val checkNs = System.nanoTime() - checkStarted
        val stages = result.stats.smt.completeSearchStages.orEmpty()
        return buildJsonObject {
            put("seed", seed)
            put("nodeLimit", limit)
            put("nodeLimitReached", nodes.exhausted())
            put("aggregate", aggregate)
            put("suppliedIncumbent", supplied)
            put("sourceSha256", source.scope.revision.identity)
            put("searchNs", elapsed)
            put("checkNs", checkNs)
            put("searchBound", boundValue(result.bound)?.toString())
            put("computedObjective", result.value?.toString())
            put("expectedOptimum", optimum.toString())
            put("witnessChecked", witness != null)
            if (witness != null) {
                val trueIds = (0 until witness.numIntVars).filter { witness.exactIntValue(it) == BIG_ONE }
                put("witnessTrueVariables", JsonArray(trueIds.map { JsonPrimitive(it + 1) }))
            }
            put("optimumChecked", terminal is SourceClaim.Optimal)
            put("termination", result.reason.name)
            put("decisions", nodes.spent)
            put("fundedWork", stages.getValue("numericalFundedWork"))
            put("searchStats", buildJsonObject { for ((name, count) in stages) put(name, JsonPrimitive(count)) })
        }
    }

    private fun SourceEvidenceVerifier.requireChecked(evidence: SourceEvidence?) {
        if (evidence != null) check(verify(evidence) == SourceEvidenceCheck.Checked)
    }

    private data class Activity(val values: Map<SourceCoordinate, BigFraction>, val constant: BigFraction)

    private fun bindIntegerSource(document: OpbDocument, identity: String): SourceProofContext {
        val coordinates = List(document.numDeclaredVars) { SourceCoordinate(SourceCoordinate.Kind.Integer, it) }
        fun activity(terms: List<OpbTerm>): Activity {
            val values = LinkedHashMap<SourceCoordinate, BigFraction>()
            var constant = BigFraction.ZERO
            for (term in terms) {
                val literal = term.literals.single()
                val coordinate = coordinates[Lit.variable(literal)]
                var weight = BigFraction.of(term.coefficient, BIG_ONE)
                if (!Lit.isPositive(literal)) {
                    constant += weight
                    weight = weight.negated()
                }
                values[coordinate] = (values[coordinate] ?: BigFraction.ZERO) + weight
            }
            return Activity(values, constant)
        }

        val objective = activity(document.statements.filterIsInstance<OpbStatement.Objective>().single().terms)
        val premises = linkedMapOf<String, SourcePremise>()
        for ((index, statement) in document.statements.withIndex()) {
            if (statement is OpbStatement.Objective) continue
            check(statement is OpbStatement.Constraint && statement.softCost == null)
            val relation = statement.relation
            val activity = activity(relation.terms)
            val rhs = BigFraction.of(relation.bound, BIG_ONE) - activity.constant
            if (relation.op != PbOp.GE) {
                premises["row-$index-upper"] = SourcePremise(SourceInequality(activity.values, rhs))
            }
            if (relation.op != PbOp.LE) {
                premises["row-$index-lower"] = SourcePremise(
                    SourceInequality(activity.values.mapValues { it.value.negated() }, rhs.negated()))
            }
        }
        val box = SourceCondition(lower = coordinates.associateWith { BigFraction.ZERO },
            upper = coordinates.associateWith { BigFraction.ONE })
        val scope = SourceScope(SourceRevision(identity, "opb-binary-integer-v1"), box,
            SourceObjective("objective", ObjectiveSense.MINIMIZE))
        return SourceProofContext(scope, coordinates.toSet(), premises, objective.values, objective.constant)
    }

    private fun witnessValue(document: OpbDocument, sample: Sample): BigFraction {
        check(sample.numIntVars == document.numDeclaredVars)
        val values = BooleanArray(document.numDeclaredVars) {
            val value = sample.exactIntValue(it)
            check(value == BIG_ZERO || value == BIG_ONE)
            value == BIG_ONE
        }
        fun evaluate(terms: List<OpbTerm>): BigInt = terms.fold(BIG_ZERO) { value, term ->
            val satisfied = term.literals.all { values[Lit.variable(it)] == Lit.isPositive(it) }
            if (satisfied) value + term.coefficient else value
        }
        for (statement in document.statements.filterIsInstance<OpbStatement.Constraint>()) {
            val relation = statement.relation
            val activity = evaluate(relation.terms)
            check(when (relation.op) {
                PbOp.LE -> activity <= relation.bound
                PbOp.GE -> activity >= relation.bound
                PbOp.EQ -> activity == relation.bound
            })
        }
        val objective = document.statements.filterIsInstance<OpbStatement.Objective>().single()
        return BigFraction.of(evaluate(objective.terms), BIG_ONE)
    }

    private fun boundValue(evidence: SourceEvidence?): BigFraction? =
        ((evidence?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
}
