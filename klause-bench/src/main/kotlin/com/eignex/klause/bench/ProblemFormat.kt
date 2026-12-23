package com.eignex.klause.bench

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.compile.compile
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.WcnfDocument
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.portfolio.hasFiniteIntegerRanges
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.ProblemPipeline
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.sourceRoute
import com.eignex.klause.util.ExecutionControl
import java.io.File

// The objective is minimization-canonical: the XCSP3 and SMT-LIB parsers negate a maximized objective themselves, an
// MPS objective arrives in its source sense. The model is built on first read, so a format whose in-process model needs
// finite bounds still reports its sense for an instance only the subprocess route can solve.
internal class Ingested(
    private val model: Lazy<Problem>,
    val objective: LinearObjective? = null,
    val maximize: Boolean = false,
) {
    constructor(problem: Problem, objective: LinearObjective? = null) : this(lazyOf(problem), objective)

    // Throws when the in-process frontend cannot build the model.
    val problem: Problem get() = model.value
}

internal interface ProblemFormat {
    val format: Format
    val inProcess: Boolean
    fun ingest(file: File): Ingested = error("format $format has no in-process ingest; resolve it through its runner")
}

internal object DimacsFormat : ProblemFormat {
    override val format = Format.DIMACS
    override val inProcess = true
    override fun ingest(file: File): Ingested {
        val settings = KlauseConfig.current.problemSettings()
        return when (val prepared = Dimacs.parse(CorpusFiles.readText(file)).prepare(settings)) {
            is DeferredSourceOutcome.Ready -> Ingested(prepared.attachment.originalSource as Problem)
            is DeferredSourceOutcome.Refuted -> Ingested(refutedBenchProblem(prepared.semantics, settings))
            is DeferredSourceOutcome.Declined -> error("DIMACS preparation declined: ${prepared.reason}")
        }
    }
}

internal object WcnfFormat : ProblemFormat {
    override val format = Format.WCNF
    override val inProcess = true
    override fun ingest(file: File): Ingested {
        val settings = KlauseConfig.current.problemSettings()
        val doc = Dimacs.parseWcnf(CorpusFiles.readText(file))
        if (doc.triviallyUnsat) {
            return Ingested(refutedBenchProblem(doc.semantics, settings), LinearObjective(constant = doc.fixedCost))
        }
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(doc, settings), ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK),
        )
        if (invocation.route is SourceProblemRoute.Refuted) {
            return Ingested(refutedBenchProblem(doc.semantics, settings), LinearObjective(constant = doc.fixedCost))
        }
        val shape = invocation.finiteShape()
        shape.linearObjective?.let { return Ingested(shape.problem, it) }
        return relaxWcnfForBench(doc, settings)
    }
}

internal object OpbFormat : ProblemFormat {
    override val format = Format.OPB
    override val inProcess = true
    override fun ingest(file: File): Ingested {
        val settings = KlauseConfig.current.problemSettings()
        return when (val prepared = Opb.parse(CorpusFiles.readText(file)).prepare(settings)) {
            is DeferredSourceOutcome.Ready -> Ingested(
                prepared.attachment.originalSource as Problem, prepared.objective,
            )
            is DeferredSourceOutcome.Refuted -> Ingested(refutedBenchProblem(prepared.semantics, settings))
            is DeferredSourceOutcome.Declined -> error("OPB preparation declined: ${prepared.reason}")
        }
    }
}

internal fun refutedBenchProblem(semantics: EffectiveSourceSemantics, settings: ProblemSettings): Problem = Problem.of(
    1,
    0,
    emptyArray(),
    listOf(Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false)))),
    settings = settings,
    semantics = semantics,
)

private fun relaxWcnfForBench(doc: WcnfDocument, settings: ProblemSettings): Ingested {
    val factors = ArrayList<Factor>(doc.hardClauses.size + doc.softClauses.size * 2)
    doc.hardClauses.mapTo(factors, ::Clause)
    val softClauses = ArrayList<Pair<Long, IntArray>>(doc.softClauses.size)
    for (soft in doc.softClauses) {
        if (soft.weight == 0L || soft.literals.isEmpty()) continue
        val lits = soft.literals.copyOf()
        lits.sort()
        var size = 1
        var tautology = false
        for (i in 1 until lits.size) {
            val lit = lits[i]
            val prev = lits[size - 1]
            if (lit == prev) continue
            if (lit == Lit.negate(prev)) {
                tautology = true
                break
            }
            lits[size++] = lit
        }
        if (!tautology) softClauses.add(soft.weight to if (size == lits.size) lits else lits.copyOf(size))
    }
    val totalVars = doc.numOriginalBoolVars + softClauses.size
    val weights = LongArray(totalVars)
    var relax = doc.numOriginalBoolVars
    for ((weight, lits) in softClauses) {
        val guard = relax++
        val positiveGuard = Lit.make(guard, positive = true)
        val negativeGuard = Lit.make(guard, positive = false)
        factors.add(Clause(IntArray(lits.size + 1) { if (it < lits.size) lits[it] else positiveGuard }))
        for (lit in lits) factors.add(Clause(intArrayOf(Lit.negate(lit), negativeGuard)))
        weights[guard] = weight
    }
    val problem = Problem.of(
        totalVars, 0, emptyArray(), factors, settings = settings, semantics = doc.semantics,
    )
    return Ingested(problem, LinearObjective(boolWeights = weights, constant = doc.fixedCost))
}

internal object JsonSchemaFormat : ProblemFormat {
    override val format = Format.JSON_SCHEMA
    override val inProcess = true
    override fun ingest(file: File) = Ingested(JsonSchema.parse(CorpusFiles.readText(file)).compile().problem)
}

internal object MiniZincFormat : ProblemFormat {
    override val format = Format.MINIZINC
    override val inProcess = false
}

internal object Xcsp3Format : ProblemFormat {
    override val format = Format.XCSP3
    override val inProcess = true
    override fun ingest(file: File): Ingested {
        val parsed = Xcsp3.parse(CorpusFiles.readText(file))
        return Ingested(
            lazyOf(parsed.problem),
            parsed.objective?.toLinearObjective(),
            parsed.sense == ObjectiveSense.MAXIMIZE,
        )
    }
}

internal object SmtLibFormat : ProblemFormat {
    override val format = Format.SMTLIB
    override val inProcess = true
    override fun ingest(file: File): Ingested {
        val settings = KlauseConfig.current.problemSettings()
        val prepared = when (val outcome = SmtLib.parse(CorpusFiles.readText(file)).prepare(settings)) {
            is DeferredSourceOutcome.Ready -> outcome
            is DeferredSourceOutcome.Refuted -> return Ingested(refutedBenchProblem(outcome.semantics, settings))
            is DeferredSourceOutcome.Declined -> error("${file.name}: SMT-LIB preparation declined: ${outcome.reason}")
        }
        require(prepared.quadraticObjective == null) {
            "finite in-process benchmark requires an affine source objective"
        }
        val objective = prepared.objective
        val maximize = prepared.sense == ObjectiveSense.MAXIMIZE
        return Ingested(
            lazy {
                val source = prepared.attachment.originalSource as? Problem
                check(source?.hasFiniteIntegerRanges() == true) {
                    "${file.name}: in-process benchmarks require a finite factor source; use the CLI for open models"
                }
                val operation = if (objective != null || prepared.attachment.embeddedObjectiveSense != null) {
                    ExecutionOperation.OPTIMIZE
                } else ExecutionOperation.SATISFY
                val invocation = SourceSetup.prepare(SourceSetupRequest(
                    prepared.attachment, operation, FiniteEngine.BACKTRACK, objective, maximize,
                    boundCancellation = ExecutionControl { true },
                ))
                check(invocation.route is SourceProblemRoute.Finite) {
                    "${file.name}: in-process benchmarks require finite source bounds; use the CLI for open models"
                }
                invocation.finiteShape().problem.bake()
            },
            if (maximize) objective?.negated() else objective,
            maximize,
        )
    }
}

// An MPS `OBJSENSE MAX` negates every coefficient to reach the minimization-canonical objective.
internal object MpsFormat : ProblemFormat {
    override val format = Format.MPS
    override val inProcess = true
    override fun ingest(file: File): Ingested {
        val compiled = Mps.parse(CorpusFiles.readText(file)).toProblem()
        return Ingested(
            lazy { compiled.model.requireFiniteBenchModel(file) },
            compiled.objective?.toLinearObjective()?.let { if (compiled.maximize) it.negated() else it },
            compiled.maximize,
        )
    }
}

private fun Problem.requireFiniteBenchModel(file: File): Problem {
    check(sourceRoute() == ProblemPipeline.FINITE_CP) {
        "${file.name}: in-process benchmarks require finite integer bounds; use the CLI theory route for open models"
    }
    return bake()
}

internal object Formats {
    private val byFormat: Map<Format, ProblemFormat> = listOf(
        DimacsFormat,
        WcnfFormat,
        OpbFormat,
        JsonSchemaFormat,
        MiniZincFormat,
        Xcsp3Format,
        SmtLibFormat,
        MpsFormat,
    ).associateBy { it.format }

    operator fun get(format: Format): ProblemFormat =
        byFormat[format] ?: error("no ProblemFormat registered for $format")
}
