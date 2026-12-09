package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.lab.configureLabPaths
import com.eignex.klause.bench.runner.InProcessRunner
import com.eignex.klause.bench.runner.MiniZincRunner
import com.eignex.klause.ir.Factor
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FinitePipelineRequest
import com.eignex.klause.util.ExecutionControl
import java.io.File
import kotlin.time.Duration.Companion.seconds

// Factor kinds before and after subsume-only preparation, and after full preparation with and without
// subsume, so each `suite/problem` selection shows what subsume drops and whether later passes drop it too.
internal object SubsumeDropProfile {
    @JvmStatic
    fun main(args: Array<String>) {
        configureLabPaths()
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        val report = StringBuilder()
        for (selection in args) {
            val result = runCatching { inspect(selection) }.getOrElse { "$selection\tfailure\t$it\n" }
            print(result)
            report.append(result)
        }
        out.resolve("subsume-drops.tsv").writeText(report.toString())
    }

    private fun kinds(factors: Array<Factor>): Map<String, Int> =
        factors.groupingBy { it::class.simpleName ?: "?" }.eachCount()

    private fun inspect(selection: String): String {
        val suite = selection.substringBefore('/')
        val name = selection.substringAfter('/')
        val reference = Catalog.named(suite, listOf(name)).single()
        val resolved = if (reference.format == Format.MINIZINC) {
            MiniZincRunner().resolve(reference)
        } else {
            InProcessRunner.resolve(reference)
        }
        val source = resolved.problem
        val duplicates = source.factors.size - source.factors.map { it.structuralKey() }.toSet().size
        val rows = StringBuilder()
        rows.append("$selection\tsource\t${source.factors.size}\tduplicates=$duplicates\t${kinds(source.factors)}\n")
        for (spec in listOf("off,+subsume", "default", "default,-subsume")) {
            val stop = ExecutionControl.after(60.seconds)
            val start = System.nanoTime()
            val prepared = FinitePipeline.prepare(
                FinitePipelineRequest(
                    source, FiniteEngine.BACKTRACK, resolved.objective, PresolveConfig.parse(spec),
                    cancellation = stop, solveCancellation = stop,
                    presolveBudget = PresolveBudget(1_650_000_000L), randomSeed = 1L,
                ),
            )
            val ms = (System.nanoTime() - start) / 1_000_000
            val factors = prepared.problem.factors
            rows.append("$selection\t$spec\t${factors.size}\t${ms}ms\t${kinds(factors)}\n")
        }
        return rows.toString()
    }
}
