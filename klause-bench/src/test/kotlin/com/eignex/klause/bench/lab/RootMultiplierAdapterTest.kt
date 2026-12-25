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

    @ParameterizedTest
    @CsvSource("param.arms,2", "param.multiplier-node,8")
    fun `planning refuses a parameter the suite does not read`(key: String, value: String) {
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
