package com.eignex.klause.cli.mode

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.parseDimacsWitness
import com.eignex.klause.cli.output.parseOpbWitness
import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.cli.output.parseXcspWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.dimacsSemantics
import com.eignex.klause.formats.dimacs.wcnfSemantics
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.opb.opbSemantics
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.formats.xcsp3.xcsp3Semantics
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.source.DeferredSource
import com.eignex.util.io.CharSource

@InternalKlauseApi
sealed interface ParsedDiscrete {
    val sizeSummary: String

    @InternalKlauseApi
    class Deferred(
        val source: DeferredSource,
        override val sizeSummary: String,
        val renderBool: ((Int) -> Boolean) -> String,
    ) : ParsedDiscrete

    @InternalKlauseApi
    class Xcsp(
        val problem: Problem,
        val minimizedObjective: LinearObjective?,
        val maximize: Boolean,
        val definedVars: IntArray,
        val definitionHints: List<DefinitionHint>,
        override val sizeSummary: String,
        val renderInt: ((Int) -> String) -> String,
    ) : ParsedDiscrete
}

@InternalKlauseApi
class DiscreteFormat(
    val names: List<String>,
    val extensions: List<String>,
    val declared: SourceSemantics,
    val parse: (CharSource, SemanticOverrides, ProblemSettings) -> ParsedDiscrete,
    val protocol: (enumerate: Boolean) -> OutputProtocol,
    val witness: (String) -> ParsedWitness,
)

@InternalKlauseApi
fun renderDimacsModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(" ${if (boolValue(v)) v + 1 else -(v + 1)}")
    append(" 0")
}

@InternalKlauseApi
fun renderWcnfModel(numOriginalVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v ")
    for (v in 0 until numOriginalVars) append(if (boolValue(v)) '1' else '0')
}

@InternalKlauseApi
fun renderPbModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(if (boolValue(v)) " x${v + 1}" else " -x${v + 1}")
}

@InternalKlauseApi
fun renderInstantiation(names: Map<String, Int>, intValue: (Int) -> String): String =
    "v <instantiation> <list> ${names.keys.joinToString(" ")} </list> " +
        "<values> ${names.values.joinToString(" ", transform = intValue)} </values> </instantiation>"

@InternalKlauseApi
val DIMACS_FORMAT = DiscreteFormat(
    listOf("dimacs", "cnf", "sat"), listOf("cnf"), dimacsSemantics,
    parse = { src, ov, _ ->
        val d = Dimacs.parse(src, ov)
        ParsedDiscrete.Deferred(d, "bool=${d.numBoolVars} clauses=${d.clauses.size}") {
            renderDimacsModel(d.numBoolVars, it)
        }
    },
    protocol = { BufferedBestOutput(it) },
    witness = ::parseDimacsWitness,
)

@InternalKlauseApi
val WCNF_FORMAT = DiscreteFormat(
    listOf("wcnf", "maxsat"), listOf("wcnf"), wcnfSemantics,
    parse = { src, ov, _ ->
        val d = Dimacs.parseWcnf(src, ov)
        val summary = "vars=${d.numOriginalBoolVars} hard-clauses=${d.hardClauses.size} " +
            "soft-clauses=${d.softClauses.size}"
        ParsedDiscrete.Deferred(d, summary) {
            renderWcnfModel(d.numOriginalBoolVars, it)
        }
    },
    protocol = { CompetitionOutput(enumerate = it) },
    witness = ::parseWcnfWitness,
)

@InternalKlauseApi
val OPB_FORMAT = DiscreteFormat(
    listOf("opb", "pb", "wbo"), listOf("opb", "wbo"), opbSemantics,
    parse = { src, ov, _ ->
        val d = Opb.parse(src, ov)
        ParsedDiscrete.Deferred(d, "bool=${d.numDeclaredVars} statements=${d.statements.size}") {
            renderPbModel(d.numDeclaredVars, it)
        }
    },
    protocol = { CompetitionOutput(enumerate = it) },
    witness = ::parseOpbWitness,
)

@InternalKlauseApi
val XCSP3_FORMAT = DiscreteFormat(
    listOf("xcsp3", "xcsp"), listOf("xml", "xcsp", "xcsp3"), xcsp3Semantics,
    parse = { src, ov, settings ->
        val p = Xcsp3.parse(src, settings, semanticOverrides = ov)
        ParsedDiscrete.Xcsp(
            p.problem, p.objective?.toLinearObjective(), p.sense == ObjectiveSense.MAXIMIZE,
            p.definedVars, p.definitionHints,
            "bool=${p.problem.numBoolVars} int=${p.problem.numIntVars} factors=${p.problem.numFactors}",
        ) { renderInstantiation(p.intVarNames, it) }
    },
    protocol = { CompetitionOutput(streamFiniteWitness = false, enumerate = it) },
    witness = ::parseXcspWitness,
)

@InternalKlauseApi
val DISCRETE_FORMATS: List<DiscreteFormat> = listOf(DIMACS_FORMAT, WCNF_FORMAT, OPB_FORMAT, XCSP3_FORMAT)
