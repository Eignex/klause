package com.eignex.klause.bench.runner

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.FlatZincObjective
import com.eignex.klause.bench.source.ProblemKind
import com.eignex.klause.ir.ObjectiveSense

internal class ResolvedProblem(val ref: ProblemRef) {
    val name get() = ref.name
    val file = if (ref.format == Format.MINIZINC) MiniZincRunner.compileFzn(ref) else CorpusFetcher.resolve(ref.source)
    val mapping = if (ref.format == Format.MINIZINC) MiniZincRunner.outputFile(file) else null
    val cliReportsSense = ref.format == Format.LP || ref.format == Format.AMPL_NL

    private val sense = if (mapping != null) FlatZincObjective.read(file) else ProblemKind.objective(ref.format, file)
    val optimizes = sense != null
    val maximize = sense == ObjectiveSense.MAXIMIZE
}

/** Wall-clock solve budget. */
data class Budget(internal val timeoutMillis: Long = 10_000L) {
    internal val hardTimeoutMs: Long get() = timeoutMillis * 2 + 20_000
}
