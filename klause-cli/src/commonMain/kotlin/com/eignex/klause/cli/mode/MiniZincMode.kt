package com.eignex.klause.cli.mode

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.preparedSourceSolvable
import com.eignex.klause.cli.driver.routeSource
import com.eignex.klause.cli.driver.sourceRequest
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.ArithmeticOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.arithmeticObjectiveText
import com.eignex.klause.cli.output.objectiveBoundFields
import com.eignex.klause.cli.output.parseFlatZincWitness
import com.eignex.klause.cli.output.softVerdictCause
import com.eignex.klause.cli.output.sourcePolicyFields
import com.eignex.klause.cli.output.sourcePolicyText
import com.eignex.klause.cli.output.unattainedStatus
import com.eignex.klause.cli.readInputText
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.cli.stats.caStatPairs
import com.eignex.klause.cli.stats.lpStatPairs
import com.eignex.klause.cli.stats.lsStatPairs
import com.eignex.klause.cli.stats.openTheoryStatPairs
import com.eignex.klause.cli.stats.portfolioStatPairs
import com.eignex.klause.cli.stats.presolveStatPairs
import com.eignex.klause.cli.stats.printStatPairs
import com.eignex.klause.cli.stats.searchStatPairs
import com.eignex.klause.cli.stats.timeStatPairs
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.flatzinc.FlatZincProgram
import com.eignex.klause.formats.flatzinc.OznApplier
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.flatZincSemantics
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.prepareSourceExecution
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.flatzinc.writeFlatZincSolution
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.util.io.useSource
import com.eignex.util.numbers.BigFraction
import com.eignex.util.process.flushStandardOutput

internal object MiniZincMode : CliMode {
    override val names = listOf("minizinc", "fzn", "flatzinc")
    override val extensions = listOf("fzn")
    override val commentPrefix: String = "%"
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        private var floatSource = false
        private var sourceSemantics: EffectiveSourceSemantics? = null

        override fun load(path: String, context: RunContext): Solvable {
            val config = context.config
            val mzn = context.options.miniZinc
            // Parsing only reads; the base bake runs as presolve step 0, bounded by the presolve deadline.
            val overrides = context.sourceOverrides(flatZincSemantics)
            val program = openInputText(path).useSource { source ->
                parseFlatZinc(
                    settings = config.problemSettings(),
                    source = source,
                    semanticOverrides = overrides,
                )
            }
            val applier = mzn.oznPath?.let { OznApplier(readInputText(it)) }
            context.clock.sourceRead()
            val original = program.sourceProgram
            sourceSemantics = original.semantics
            floatSource = original.floatVarsByName.isNotEmpty()
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed $path: bools=${original.problem.numBoolVars} ints=${original.problem.numIntVars} " +
                    "factors=${original.problem.numFactors}"
            }
            val render: (Sample) -> String = { sample ->
                val text = applier?.render(original, sample, mzn.outputObjective)
                    ?: writeFlatZincSolution(original, sample, mzn.outputObjective)
                if (mzn.completeAssignment) withCompleteAssignment(original, text) {
                    writeFlatZincSolution(original.copy(outputItems = null), sample, true)
                } else text
            }

            val objective = original.linearObjective()
            val maximize = original.solve is SolveDirective.Maximize
            val sourceObjective = if (maximize) objective?.negated() else objective
            val (invocation, lpStats) = context.routeSource(
                prepare = program::prepareSourceExecution,
            ) { stop ->
                context.sourceRequest(program.sourceAttachment(), stop, sourceObjective, maximize)
            }
            return preparedSourceSolvable(invocation, render, { assignment ->
                val text = applier?.render(original, assignment, mzn.outputObjective)
                    ?: writeFlatZincSolution(original, assignment, mzn.outputObjective)
                if (mzn.completeAssignment) withCompleteAssignment(original, text) {
                    writeFlatZincSolution(original.copy(outputItems = null), assignment, true)
                } else text
            }, lpStats)
        }

        private fun withCompleteAssignment(
            program: FlatZincProgram,
            rendered: String,
            renderPoint: () -> String,
        ): String {
            val count = program.boolVarsByName.size.toLong() + program.intVarsByName.size
            val decline = when {
                program.floatVarsByName.isNotEmpty() || program.setVarsByName.isNotEmpty() ->
                    "integer and Boolean coordinates required"
                count > 65_536 -> "coordinate limit"
                (program.boolVarsByName.keys.asSequence() + program.intVarsByName.keys.asSequence())
                    .sumOf { it.length.toLong() } > 4 * 1024 * 1024 -> "name limit"
                else -> null
            }
            val separator = "----------\n"
            fun unavailable(reason: String): String =
                rendered.removeSuffix(separator) + "% klause-assignment-unavailable: $reason\n" + separator

            if (decline != null) return unavailable(decline)
            val point = renderPoint()
            val pointEnd = if (point.endsWith(separator)) point.length - separator.length else point.length
            val prefix = "% klause-assignment: "
            var encodedSize = 100L
            forEachAssignmentLine(point, pointEnd) { start, end ->
                encodedSize += end - start + prefix.length.toLong() + 1
                if (encodedSize > 8 * 1024 * 1024) return unavailable("text limit")
            }
            val outputEnd = if (rendered.endsWith(separator)) rendered.length - separator.length else rendered.length
            return buildString((outputEnd + encodedSize).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()) {
                appendRange(rendered, 0, outputEnd)
                append("% klause-assignment-begin: flatzinc-integer-v1\n")
                forEachAssignmentLine(point, pointEnd) { start, end ->
                    append(prefix).appendRange(point, start, end).append('\n')
                }
                append("% klause-assignment-end\n")
                append(separator)
            }
        }

        private inline fun forEachAssignmentLine(text: String, end: Int, visit: (Int, Int) -> Unit) {
            var start = 0
            for (i in 0 until end) {
                if (text[i] != '\n' && text[i] != '\r') continue
                if (i > start) visit(start, i)
                start = i + 1
            }
            if (start < end) visit(start, end)
        }

        override fun output(context: RunContext): OutputProtocol =
            MiniZincOutput(sourceSemantics, floatSource, enumerate = context.options.enumerate)

        override fun parseWitness(rendered: String): ParsedWitness = parseFlatZincWitness(rendered)
    }
}

internal class MiniZincOutput(
    private val sourceSemantics: EffectiveSourceSemantics? = null,
    private val floatSource: Boolean = false,
    private val enumerate: Boolean = false,
) : ArithmeticOutput {
    private var context: VerdictContext = VerdictContext()
    private var optimize = false
    private val integerScopeChanged = sourceSemantics?.let {
        it.declared.undeclaredIntegers != it.effective.undeclaredIntegers
    } == true
    private val realScopeChanged = sourceSemantics?.let {
        it.declared.undeclaredReals != it.effective.undeclaredReals
    } == true
    private val declarationScopeChanged = integerScopeChanged || realScopeChanged

    // Every point of the declared ranges is then inside the caller's, so a refutation holds for both.
    private val declarationScopeCovered = sourceSemantics?.coversDeclaredRanges() == true

    override fun begin(optimize: Boolean, maximize: Boolean) {
        this.optimize = optimize
        if (integerScopeChanged) announceBounds("unbounded-int-")
        if (realScopeChanged) announceBounds("unbounded-real-")
    }

    private fun announceBounds(prefix: String) {
        val bounds = sourcePolicyFields(checkNotNull(sourceSemantics)).filter { (key) -> key.startsWith(prefix) }
        println("% klause-source-semantics: ${sourcePolicyText(bounds)}")
    }

    override fun onVerdictContext(context: VerdictContext) {
        this.context = context
    }

    override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
        // The rendered text already ends in the `----------` terminator.
        print(rendered)
    }

    override fun onExactSolution(rendered: String, objective: BigFraction) {
        print(rendered)
    }

    override fun onArithmeticIncumbent(rendered: String, objective: SourceValue): Boolean {
        print(rendered)
        flushStandardOutput()
        return true
    }

    override fun onQuadraticResult(rendered: String?, result: QuadraticOptimizationResult) {
        rendered?.let { onSolution(it, null) }
        if (result is QuadraticOptimizationResult.UnattainedLimit) {
            unattainedLimit(SourceValue.Algebraic(result.bound.value), result.sense, result.bound.strict)
        }
    }

    override fun onLinearResult(result: LinearOptimizationResult) {
        val claim = result.terminal?.claim as? SourceClaim.Limit ?: return
        val sense = result.scope.objective?.sense ?: return
        unattainedLimit(claim.value, sense, strict = true)
    }

    private fun unattainedLimit(value: SourceValue, sense: ObjectiveSense, strict: Boolean) {
        if (declarationScopeChanged) return
        println("% optimizationStatus=${sense.unattainedStatus}")
        objectiveBoundFields(sense, arithmeticObjectiveText(value), strict).forEach { println("% $it") }
    }

    override fun onComplete(verdict: Verdict) {
        val qualified = declarationScopeChanged && !(verdict == Verdict.UNSATISFIABLE && declarationScopeCovered)
        if (qualified) {
            val conclusion = when (verdict) {
                Verdict.OPTIMAL -> "optimal under "
                Verdict.UNBOUNDED -> "unbounded under "
                Verdict.UNSATISFIABLE -> "unsatisfiable under "
                Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.UNKNOWN -> ""
            }
            for ((changed, kind) in listOf(integerScopeChanged to "integer", realScopeChanged to "real")) {
                if (changed) println("% klause-source-claim: ${conclusion}caller $kind bounds; no default-source proof")
            }
        }
        when (flatZincSourceVerdict(verdict, qualified)) {
            // FlatZinc reserves `==========` for a complete search: a proved optimum or an exhausted enumeration.
            Verdict.SATISFIABLE -> if (enumerate && !optimize) println("==========")

            Verdict.OPTIMAL -> println("==========")

            // Incumbents or capped solutions already streamed; `==========` would falsely claim a complete search.
            Verdict.BEST_FOUND -> Unit

            Verdict.UNBOUNDED -> println("=====UNBOUNDED=====")

            Verdict.UNSATISFIABLE -> println("=====UNSATISFIABLE=====")

            // A `%` line is a comment to every FlatZinc consumer, so the cause leaves the protocol untouched.
            Verdict.UNKNOWN -> {
                println("=====UNKNOWN=====")
                val cause = when {
                    integerScopeChanged -> "caller integer bounds changed source scope"
                    realScopeChanged -> "caller real bounds changed source scope"
                    else -> context.softVerdictCause()
                }
                println("% $cause")
            }
        }
    }

    override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) {
        printStatPairs("%%%mzn-stat:", pairs)
    }

    // stats is EMPTY when the verdict reports no engine counters; time and solution count are always known.
    override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) {
        printStatPairs("%%%mzn-stat:", timeStatPairs(times))
        println("%%%mzn-stat: solutions=$solutions")
        if (floatSource) println("%%%mzn-stat: floatApproximation=false")
        // Presolve runs before any engine, so its summary is backend-independent.
        printStatPairs("%%%mzn-stat:", presolveStatPairs(stats))
        if (stats.run.backend.isNotEmpty()) {
            // A pure-LS solve has no complete-search counters, so its block stays empty rather than zeros.
            val complete =
                stats.search.nodes.sum > 0.0 || stats.search.propagations.sum > 0.0 || stats.run.backend == "backtrack"
            if (complete) {
                printStatPairs("%%%mzn-stat:", searchStatPairs(stats))
                printStatPairs("%%%mzn-stat:", caStatPairs(stats))
            }
            printStatPairs("%%%mzn-stat:", openTheoryStatPairs(stats, times.solveMs))
            printStatPairs("%%%mzn-stat:", lsStatPairs(stats, times.solveMs))
        }
        printStatPairs("%%%mzn-stat:", lpStatPairs(stats))
        printStatPairs("%%%mzn-stat:", portfolioStatPairs(stats))
        println("%%%mzn-stat-end")
    }
}

private fun EffectiveSourceSemantics.coversDeclaredRanges(): Boolean {
    fun <T : Comparable<T>> covers(lower: T?, upper: T?, declaredLower: T?, declaredUpper: T?): Boolean =
        (lower == null || (declaredLower != null && lower <= declaredLower)) &&
            (upper == null || (declaredUpper != null && upper >= declaredUpper))
    val integers = declared.undeclaredIntegers
    val reals = declared.undeclaredReals
    return covers(
        effective.undeclaredIntegers?.lower, effective.undeclaredIntegers?.upper, integers?.lower, integers?.upper,
    ) && covers(effective.undeclaredReals?.lower, effective.undeclaredReals?.upper, reals?.lower, reals?.upper)
}

internal fun flatZincSourceVerdict(verdict: Verdict, approximation: Boolean): Verdict = if (!approximation) {
    verdict
} else {
    when (verdict) {
        Verdict.SATISFIABLE, Verdict.OPTIMAL -> Verdict.BEST_FOUND
        Verdict.UNSATISFIABLE, Verdict.UNBOUNDED -> Verdict.UNKNOWN
        else -> verdict
    }
}
