package com.eignex.klause.cli.output

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.stats.LpBoundStat
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.cli.stats.StatFormat
import com.eignex.klause.cli.stats.printStatPairs
import com.eignex.klause.cli.stats.solveStatPairs
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import com.eignex.util.process.flushStandardOutput

// Terminal status and proof metadata stay separate from incumbent output.
@InternalKlauseApi
open class BufferedBestOutput(
    private val streamEnumeratedWitness: Boolean,
    private val supportsOptimization: Boolean = false,
    private val streamFiniteWitness: Boolean = false,
    private val statFormat: StatFormat = StatFormat.STANDARD,
) : OutputProtocol {
    protected var best: String? = null
        private set
    private var emittedWitness: String? = null
    private var context = VerdictContext()

    protected open fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.OPTIMAL -> if (supportsOptimization) "s OPTIMUM FOUND" else "s SATISFIABLE"
        Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    protected open fun completionMetadata(verdict: Verdict): List<String> = emptyList()
    protected open fun witnessPreamble(): List<String> = emptyList()
    protected open fun formatContinuousObjective(objective: Double): String = objective.toString()
    protected open fun formatExactObjective(objective: BigFraction): String = objective.toString()
    protected open fun lpBoundStat(): LpBoundStat? = null

    protected open fun verdictReason(verdict: Verdict): String? =
        if (verdict == Verdict.UNKNOWN) context.softVerdictCause() else null

    final override fun onVerdictContext(context: VerdictContext) {
        this.context = context
    }

    final override fun onSolution(rendered: String, objective: Long?, continuousObjective: Double?) {
        if (objective == null && continuousObjective == null) {
            best = rendered
            if (streamEnumeratedWitness) emitWitness(rendered)
        } else {
            // A continuous contribution is the whole value.
            val value = continuousObjective?.let(::formatContinuousObjective) ?: requireNotNull(objective).toString()
            incumbent(rendered, value)
        }
    }

    final override fun onExactSolution(rendered: String, objective: BigFraction) =
        incumbent(rendered, formatExactObjective(objective))

    protected fun incumbent(rendered: String, value: String, stream: Boolean = streamFiniteWitness) {
        best = rendered
        if (supportsOptimization) println("o $value")
        if (stream) emitWitness(rendered)
    }

    private fun emitWitness(rendered: String) {
        printWitness(rendered)
        flushStandardOutput()
        emittedWitness = rendered
    }

    private fun printWitness(rendered: String) {
        witnessPreamble().forEach(::println)
        println(rendered)
    }

    final override fun onComplete(verdict: Verdict) {
        println(statusLine(verdict))
        completionMetadata(verdict).forEach { println("c $it") }
        verdictReason(verdict)?.let { println("c $it") }
        if (verdict.hasWitness) best?.takeUnless { it == emittedWitness }?.let(::printWitness)
    }

    final override fun onAllowanceStatistics(pairs: List<Pair<String, String>>) = printStatPairs("c", pairs)

    final override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) =
        onAllowanceStatistics(solveStatPairs(stats, times, solutions, format = statFormat, bound = lpBoundStat()))
}
