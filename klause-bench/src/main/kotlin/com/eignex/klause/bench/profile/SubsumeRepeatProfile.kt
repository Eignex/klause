package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.lab.configureLabPaths
import com.eignex.klause.bench.runner.InProcessRunner
import com.eignex.klause.bench.runner.MiniZincRunner
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FinitePipelineRequest
import com.eignex.klause.util.ExecutionControl
import java.io.File
import kotlin.time.Duration.Companion.seconds

// Repeats subsume-only preparation on each `suite/problem` selection so a JFR recording samples one
// pass densely. The first argument is the repeat count.
internal object SubsumeRepeatProfile {
    @JvmStatic
    fun main(args: Array<String>) {
        require(args.size >= 2)
        configureLabPaths()
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        val repeats = args[0].toInt()
        val report = StringBuilder()
        for (selection in args.drop(1)) {
            val suite = selection.substringBefore('/')
            val name = selection.substringAfter('/')
            val reference = Catalog.named(suite, listOf(name)).single()
            val resolved = if (reference.format == Format.MINIZINC) {
                MiniZincRunner().resolve(reference)
            } else {
                InProcessRunner.resolve(reference)
            }
            repeat(repeats) { round ->
                val stop = ExecutionControl.after(60.seconds)
                val budget = PresolveBudget(Long.MAX_VALUE / 4)
                val start = System.nanoTime()
                FinitePipeline.prepare(
                    FinitePipelineRequest(
                        resolved.problem, FiniteEngine.BACKTRACK, resolved.objective,
                        PresolveConfig.parse("off,+subsume"),
                        cancellation = stop, solveCancellation = stop, presolveBudget = budget, randomSeed = 1L,
                    ),
                )
                val line = "$selection\t$round\t${System.nanoTime() - start}\t${budget.spent()}"
                println(line)
                report.appendLine(line)
            }
        }
        out.resolve("subsume-repeat.tsv").writeText(report.toString())
    }
}
