package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.checkMpsWitness
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.util.numbers.BigFraction
import java.io.File

internal object MpsRetainedWitnessCheck {
    @JvmStatic
    fun main(args: Array<String>) {
        require(args.size == 3)
        val (caseName, expectedHash, renderedWitness) = args
        val problem = Catalog.uncapped(caseName.substringBefore('/')).problems
            .single { it.name == caseName.substringAfter('/') }
        val bytes = CorpusFiles.open(CorpusFetcher.resolve(problem.source)).use { it.readBytes() }
        val sourceHash = sha256(bytes)
        check(sourceHash == expectedHash)
        val source = checkNotNull(Mps.parse(bytes.decodeToString()).toLinearSourceProblem())
        require(renderedWitness.startsWith("v "))
        val coordinates = renderedWitness.removePrefix("v ").split(' ').associate { coordinate ->
            coordinate.substringBefore('=') to BigFraction.ofLong(coordinate.substringAfter('=').toLong())
        }
        check(coordinates.size == source.variables.size)
        val witness = checkNotNull(source.checkMpsWitness(source.variables.map { coordinates.getValue(it.name) }))
        val report = "sourceSha256=$sourceHash\nsemantics=${source.semantics.effective}\n" +
            "accepted=true\nobjective=${witness.objective}\nexact=${witness.exact}\nviolation=${witness.violation}\n"
        val output = File(checkNotNull(System.getenv("OUT"))).apply { mkdirs() }
        output.resolve("mps-witness-check.txt").writeText(report)
        print(report)
    }
}
