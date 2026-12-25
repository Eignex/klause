package com.eignex.klause.bench.lab

import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.BenchProtocol
import com.eignex.lab.bench.BenchRequest
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class RootMultiplierAdapterTest {
    @Test
    fun `planned cases keep the settings of the suite`() {
        val settings = mapOf("param.multiplier-producer" to "census", "param.multiplier-nodes" to "8")

        val case = RootMultiplierAdapter.plan(request(settings)).single()

        assertEquals(settings, case.parameters.filterKeys { it.startsWith("param.") })
    }

    @Test
    fun `planning expands seeds and repeats and reserves the requested resources`() {
        val settings = mapOf(
            "param.multiplier-producer" to "simplex", "solver-seeds" to "1,3", "repeats" to "2", "cpus" to "1",
            "memory-mib" to "4096", "heap-mib" to "2560", "timeout-ms" to "90000", "compile-timeout-sec" to "30",
            "gc" to "default",
        )

        val cases = RootMultiplierAdapter.plan(request(settings))

        assertEquals(listOf("1", "1", "3", "3"), cases.map { it.parameters["seed"] })
        assertEquals(setOf(4096L), cases.map { it.resources.memoryMiB }.toSet())
        assertEquals(setOf("90000"), cases.map { it.parameters["timeout-ms"] }.toSet())
    }

    @Test
    fun `planned cases carry the requested comparison series`() {
        val settings = mapOf("param.multiplier-producer" to "census", "comparison-series" to "multipliers-v2")

        val case = RootMultiplierAdapter.plan(request(settings)).single()

        assertEquals("multipliers-v2", case.parameters["comparison-series"])
    }

    @ParameterizedTest
    @CsvSource(
        "param.arms,2", "param.multiplier-node,8", "tune.bnb.default-pseudocost,2.0", "lp,off", "presolve,off",
        "exact,true", "engines,cp", "verbose,true", "debug,false", "complete-assignment,true", "jvm-tier,4",
        "harness-jfr,true", "source-staging,temporary", "compiler-seed,1",
    )
    fun `planning refuses a setting the suite ignores`(key: String, value: String) {
        val settings = mapOf("param.multiplier-producer" to "census", key to value)

        assertFailsWith<IllegalArgumentException> { RootMultiplierAdapter.plan(request(settings)) }
    }

    private fun request(settings: Map<String, String>): BenchRequest {
        val input = BenchInput("offline/tiny.mps.zst", BenchInputRoot.CORPUS, "model", "1".repeat(64))
        val template = BenchCase("original", inputs = listOf(input), attributes = mapOf(
            "suite" to "offline", "problem" to "tiny", "format" to "MPS", "category" to "OPTIMIZATION",
            "sourcePlainSha256" to "2".repeat(64)))
        return BenchRequest(settings + mapOf(
            "cases" to BenchProtocol.json.encodeToString(listOf(template)), "measurement" to "resources"))
    }
}
