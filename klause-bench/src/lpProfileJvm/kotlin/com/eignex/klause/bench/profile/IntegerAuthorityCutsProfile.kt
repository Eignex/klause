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
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat
import kotlin.random.Random

/** Measures point separation and a complete frontier traversal over the same exact binary source. */
object IntegerAuthorityCutsProfile {
    /** Generate an OPB source and measure both uses of the existing point-selection policy. */
    @JvmStatic
    fun main(args: Array<String>) {
        val shape = args[0]
        val seed = args[1].toLong()
        val limit = args[2].toLong()
        val aggregate = args[3].toBooleanStrict()
        val primeIncumbent = args[4].toBooleanStrict()
        val output = Path.of(args[5])
        Files.createDirectories(output)
        val fixture = fixture(shape, seed)
        Files.writeString(output.resolve("source.opb"), fixture.text)
        val hash = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(fixture.text.toByteArray()))
        val document = Opb.parse(fixture.text)
        val source = bindIntegerSource(document, hash)
        val rootStarted = System.nanoTime()
        val (root, rootStats) = LinearAuthority(SourceLpBudget(), retainLp = true, aggregateCuts = aggregate).use {
            it.advanceWithPointCuts(source, ExecutionControl.Never) to it.cutObservations()
        }
        val rootNs = System.nanoTime() - rootStarted

        val nodes = NodeBudget(limit)
        val params = TheoryParams(nodeBudget = nodes, maxDecisions = limit, randomSeed = seed,
            sourcePointCuts = true, sourceAggregateCuts = aggregate, sourceLpWorkLimit = 100_000_000L)
        val searchStarted = System.nanoTime()
        val result = LinearAuthorityInvocation(source, params,
            external = { fixture.incumbent.takeIf { primeIncumbent } }, boundOrdered = true,
            observeExternalIncumbents = true).use { it.run { _, _ -> } }
        val searchNs = System.nanoTime() - searchStarted

        val checkStarted = System.nanoTime()
        val checkedContext = SourceEvidenceVerifier(source.withLinearAuthority())
        fun verify(evidence: SourceEvidence?) {
            if (evidence != null) check(checkedContext.verify(evidence) == SourceEvidenceCheck.Checked)
        }
        verify(root.bound)
        verify(result.bound)
        verify(result.terminal)
        val optimum = BigFraction.ofLong(-fixture.cardinality.toLong())
        val terminal = result.terminal?.claim
        if (terminal != null) {
            check(terminal is SourceClaim.Optimal && terminal.value == SourceValue.Rational(optimum))
            check(witnessValue(document, terminal.sample) == optimum)
        }
        val witness = result.incumbent
        if (witness != null) check(witnessValue(document, witness) == result.value)
        val checkNs = System.nanoTime() - checkStarted
        val stages = result.stats.smt?.completeSearchStages.orEmpty()
        val report = buildJsonObject {
            put("shape", shape)
            put("seed", seed)
            put("nodeLimit", limit)
            put("aggregate", aggregate)
            put("suppliedIncumbent", primeIncumbent)
            put("sourceSha256", hash)
            put("rootNs", rootNs)
            put("searchNs", searchNs)
            put("checkNs", checkNs)
            put("rootBound", boundValue(root.bound)?.toString())
            put("rootBoundFamilies", root.cutBoundFamilies.joinToString(","))
            put("searchBound", boundValue(result.bound)?.toString())
            put("computedObjective", result.value?.toString())
            put("expectedOptimum", optimum.toString())
            put("witnessChecked", witness != null)
            if (witness != null) {
                val selected = (0 until witness.numIntVars).filter { witness.exactIntValue(it) == BIG_ONE }
                put("witnessTrueVariables", JsonArray(selected.map { JsonPrimitive(it + 1) }))
            }
            put("optimumChecked", terminal is SourceClaim.Optimal)
            put("termination", result.reason.name)
            put("decisions", nodes.spent)
            put("fundedWork", stages.getValue("numericalFundedWork"))
            put("rootStats", buildJsonObject { for ((name, count) in rootStats) put(name, JsonPrimitive(count)) })
            put("searchStats", buildJsonObject { for ((name, count) in stages) put(name, JsonPrimitive(count)) })
        }
        Files.writeString(output.resolve("cuts.json"), "$report\n")
    }

    private class Fixture(val text: String, val incumbent: Sample, val cardinality: Int)

    private fun fixture(shape: String, seed: Long): Fixture {
        val size = shape.substringAfter('-').toInt().also { require(it in 3..31 && it % 2 == 1) }
        val edges = when (shape.substringBefore('-')) {
            "cycle" -> List(size) { it to (it + 1) % size }
            "matching" -> (0 until size).flatMap { a -> (a + 1 until size).map { b -> a to b } }
            else -> error("Unknown source shape $shape")
        }
        val matching = shape.startsWith("matching-")
        val permutation = edges.indices.shuffled(Random(seed))
        fun name(variable: Int) = "x${permutation[variable] + 1}"
        val text = buildString {
            appendLine("* #variable= ${edges.size} #constraint= $size")
            appendLine(edges.indices.joinToString(" ", prefix = "min: ", postfix = " ;") { "-1 ${name(it)}" })
            for (row in 0 until size) {
                val members = if (matching) edges.indices.filter { edges[it].let { (a, b) -> a == row || b == row } }
                else listOf(row, (row + 1) % size)
                appendLine(members.joinToString(" ", postfix = " <= 1 ;") { "+1 ${name(it)}" })
            }
        }
        val initial = LongArray(edges.size)
        for (index in 0 until size / 2) {
            val edge = if (matching) edges.indexOf(2 * index to (2 * index + 1)) else 2 * index
            initial[permutation[edge]] = 1L
        }
        return Fixture(text, Sample(BooleanArray(0), initial), size / 2)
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
