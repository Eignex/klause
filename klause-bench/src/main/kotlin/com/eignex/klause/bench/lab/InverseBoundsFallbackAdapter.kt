package com.eignex.klause.bench.lab

import com.eignex.klause.bench.profile.InverseBoundsFallbackProfile
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchCli
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchDescriptor
import com.eignex.lab.bench.BenchRequest
import com.eignex.lab.bench.BenchResources
import com.eignex.lab.bench.BenchResult
import com.eignex.lab.bench.BenchStatus
import com.eignex.lab.bench.BenchSuite

fun main(args: Array<String>) {
    val stdout = System.out
    System.setOut(System.err)
    BenchCli.execute(InverseBoundsFallbackSuite, args, stdout = stdout)
}

private object InverseBoundsFallbackSuite : BenchSuite {
    override fun describe() = BenchDescriptor("inverse-bounds-fallback", "Wide inverse channel semantic control")

    override fun plan(request: BenchRequest): List<BenchCase> {
        require(request.parameters.isEmpty())
        return listOf(BenchCase(
            id = "inverse-bounds-fallback/wide-permutation",
            parameters = emptyMap(),
            resources = BenchResources(1, 4096, 180),
            inputs = emptyList(),
            attributes = mapOf("suite" to "inverse-bounds-fallback", "problem" to "wide-permutation",
                "format" to "SYNTHETIC", "recordSchema" to "inverse-bounds-fallback-v1"),
        ))
    }

    override fun run(case: BenchCase, context: BenchContext): BenchResult {
        val details = InverseBoundsFallbackProfile.capture()
        val artifact = context.outputDirectory.resolve("bounds-fallback.json").toFile()
        artifact.writeText(details.toString())
        return BenchResult(case.id, BenchStatus.SUCCESS, artifacts = listOf(context.artifact(artifact.name)),
            details = details)
    }
}
