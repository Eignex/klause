package com.eignex.klause.arithmetic.json

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.arithmetic.real.compareExactly
import com.eignex.klause.factor.arithmetic.ExactRealEquality
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlinx.serialization.json.Json
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull

class ExactRealJsonTest : RuntimeInitializedTest() {
    @Test
    fun `closed exact expressions should survive canonical round trips`() {
        for (text in listOf(
            "\"18446744073709551616/3\"",
            """{"root":{"coefficients":["-2","0","1"],"index":2}}""",
            """{"pi":{}}""",
            """{"exp":"1"}""",
            """{"log":"2"}""",
            """{"sin":{"root":{"coefficients":["-2","0","1"],"index":2}}}""",
            """{"cos":{"exp":"1"}}""",
            """{"logistic":"2"}""",
            """{"add":[{"pi":{}},{"multiply":["2",{"power":[{"log":"2"},3]}]}]}""",
        )) {
            val original = ExactRealJson.decodeFromString(text)
            val encoded = ExactRealJson.encodeToJsonElement(original)
            val decoded = ExactRealJson.decodeFromJsonElement(encoded)
            assertEquals(0, original.compareExactly(decoded), text)
            assertEquals(encoded, ExactRealJson.encodeToJsonElement(decoded), text)
        }
    }

    @Test
    fun `sparse algebraic roots should retain exact terms through JSON`() {
        val text = """{"root":{"terms":[[0,"-2"],[1024,"1"]],"index":2}}"""

        val encoded = ExactRealJson.encodeToJsonElement(ExactRealJson.decodeFromString(text))

        assertEquals(Json.parseToJsonElement(text), encoded)
    }

    @Test
    fun `structurally malformed exact values should fail without an approximation fallback`() {
        for (text in listOf(
            "null", "1.4", "\"1/0\"", "\"sqrt(2)\"", "{}",
            """{"root":{"coefficients":["-2","0","1"],"index":0}}""",
            """{"root":{"coefficients":["-2","0","1"],"index":2,"lower":"1"}}""",
            """{"power":[{"pi":{}},-1]}""", """{"exp":"1","sin":"1"}""",
        )) {
            assertFailsWith<IllegalArgumentException>(text) {
                ExactRealJson.decodeFromJsonElement(Json.parseToJsonElement(text))
            }
        }
    }

    @Test
    fun `deep exact real expressions beyond 128 levels should round-trip through JSON`() {
        val textDepth = 256
        val text = """{"exp":""".repeat(textDepth) + """{"pi":{}}""" + "}".repeat(textDepth)
        val decodedText = ExactRealJson.decodeFromString(text)
        assertEquals(text, ExactRealJson.encodeToString(decodedText))
        assertEquals(0, decodedText.compareExactly(decodedText))

        var element: kotlinx.serialization.json.JsonElement =
            kotlinx.serialization.json.JsonObject(mapOf("pi" to kotlinx.serialization.json.JsonObject(emptyMap())))
        repeat(4000) { element = kotlinx.serialization.json.JsonObject(mapOf("exp" to element)) }
        val decoded = ExactRealJson.decodeFromJsonElement(element)
        assertEquals(0, decoded.compareExactly(decoded))
        assertEquals(0, ExactRealJson.decodeFromJsonElement(ExactRealJson.encodeToJsonElement(decoded))
            .compareExactly(decoded))

        var deepAtan: kotlinx.serialization.json.JsonElement =
            kotlinx.serialization.json.JsonObject(mapOf("pi" to kotlinx.serialization.json.JsonObject(emptyMap())))
        repeat(4000) { deepAtan = kotlinx.serialization.json.JsonObject(mapOf("atan" to deepAtan)) }
        val atanDecoded = ExactRealJson.decodeFromJsonElement(deepAtan)
        val zero = ExactRealJson.decodeFromString("\"0\"")
        assertEquals(1, atanDecoded.compareExactly(zero))
        assertEquals(-1, zero.compareExactly(atanDecoded))
    }

    @Test
    fun `invalid domains and nonexistent roots should decode and refute during controlled preparation`() {
        for (text in listOf(
            """{"log":"0"}""",
            """{"log":"-1"}""",
            """{"root":{"coefficients":["1","0","1"],"index":1}}""",
            """{"root":{"coefficients":["-2","0","1"],"index":3}}""",
        )) {
            val decoded = ExactRealJson.decodeFromString(text)
            assertNull(decoded.compareExactly(decoded), text)
            val problem = Problem(
                numBoolVars = 0,
                intBounds = IntBounds.fromModelBounds(LongArray(0), LongArray(0), null, null),
                factors = arrayOf(ExactRealEquality(SourceRealId(0), decoded)),
                numRealVars = 1,
                realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
                realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
            )
            val invocation = SourceSetup.prepare(
                SourceSetupRequest(SourceAttachment(problem), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
            )
            assertIs<SourceProblemRoute.Refuted>(invocation.route, text)
        }
    }

    @Test
    fun `interrupted exact real certification during preparation should decline cleanly and preserve problem reuse`() {
        val decoded = ExactRealJson.decodeFromString("""{"root":{"terms":[[0,"-2"],[64,"1"]],"index":2}}""")
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(LongArray(0), LongArray(0), null, null),
            factors = arrayOf(ExactRealEquality(SourceRealId(0), decoded)),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(4.0),
        )
        var polls = 0
        val cancelled = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl(Cancellation { ++polls >= 3 }),
            ),
        )
        val declined = assertIs<SourceExecutionResult.Declined>(SourceSetup.execute(SourceExecutionRequest(cancelled)))
        assertEquals(TerminationReason.Cancelled, declined.reason)

        val ready = SourceSetup.prepare(
            SourceSetupRequest(SourceAttachment(problem), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )
        assertEquals(0, decoded.compareExactly(decoded))
        assertIs<SourceProblemRoute.PolynomialTheory>(ready.route)
    }
}
