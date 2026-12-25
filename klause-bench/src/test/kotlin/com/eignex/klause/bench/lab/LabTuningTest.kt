package com.eignex.klause.bench.lab

import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonObject
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class LabTuningTest {
    @Test
    fun `lab settings should reject unknown or out of range tune overrides at plan time`() {
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("tune.bnb.not-a-key" to "1"))
        }
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("tune.bnb.default-pseudocost" to "0.0"))
        }
        assertFailsWith<IllegalArgumentException> {
            LabSettings(mapOf("tune.unknown.key" to "1"))
        }
    }

    @Test
    fun `declared experiment should track tune parameters as passed through arm treatments`() {
        val manifest = Json.parseToJsonElement(
            """
            {
              "base": {"ref": "0123456789abcdef0123456789abcdef01234567"},
              "configs": [
                {"label": "base"},
                {"label": "tuned", "param.tune.bnb.default-pseudocost": "2.0"}
              ],
              "bench": {
                "request": {
                  "parameters": {
                    "param.node-limit": "1000"
                  }
                }
              }
            }
            """.trimIndent(),
        ).jsonObject

        val declaration = DeclaredExperiment.declaration(manifest)

        assertTrue("tune.bnb.default-pseudocost" in declaration.treatments)
        assertEquals(null, declaration.expected.getValue("base").parameters["tune.bnb.default-pseudocost"])
        assertEquals("2.0", declaration.expected.getValue("tuned").parameters["tune.bnb.default-pseudocost"])
    }
}
