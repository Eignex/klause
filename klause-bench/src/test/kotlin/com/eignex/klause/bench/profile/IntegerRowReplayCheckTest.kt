package com.eignex.klause.bench.profile

import com.eignex.klause.bench.metric.sha256
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.boolean
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonArray
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class IntegerRowReplayCheckTest {
    // x0 in 0..6, x1 in 0..12, x2 in 0..24 with 2·x0 + x1 - x2 <= 0 and 2·x0 - x1 <= 0. Resolving the first row
    // on x1 against the second gives the admitted 4·x0 - x2 <= 0.
    private val model = buildJsonObject {
        put("ints", buildJsonArray {
            for (upper in listOf(6, 12, 24)) {
                add(buildJsonObject {
                    put("lower", 0)
                    put("upper", upper)
                })
            }
        })
        put("factors", buildJsonArray {
            add(linear(listOf(0, 1, 2), listOf(2, 1, -1)))
            add(linear(listOf(0, 1), listOf(2, -1)))
        })
    }.toString()

    private fun linear(vars: List<Int>, coefficients: List<Int>) = buildJsonObject {
        put("linear", buildJsonObject {
            put("vars", JsonArray(vars.map(::JsonPrimitive)))
            put("op", "LE")
            put("coefficients", JsonArray(coefficients.map(::JsonPrimitive)))
            put("bound", 0)
        })
    }

    private fun event(kind: String, vararg data: Long) = buildJsonObject {
        put("kind", kind)
        put("data", JsonArray(data.map(::JsonPrimitive)))
    }

    private fun row(kind: String, terms: List<Pair<Long, Long>>) =
        listOf(event(kind, 0, -1), event("$kind.guard", -1)) + terms.map { (variable, coefficient) ->
            event("$kind.endpoint", variable, coefficient, 0, 6, 0, -1, -1)
        }

    // With [throughCutoff] the reason 2·x0 - x1 <= 0 is the objective cutoff, factor 2, of the objective 2·x0 - x1.
    private fun capture(admittedX0: Long, throughCutoff: Boolean = false): List<String> {
        val admitted = listOf(0L to admittedX0, 2L to -1L)
        val reasonFactor = if (throughCutoff) 2L else 1L
        val events = listOf(event("analysis.begin", 0, 2, 10), event("analysis.seed", 0, 2)) +
            row("integer.seed-row", listOf(0L to 2L, 1L to 1L, 2L to -1L)) +
            listOfNotNull(event("integer.cutoff-source", 2).takeIf { throughCutoff }) +
            event("integer.eliminate", 1, reasonFactor, 5, 0) +
            row("integer.pivot-row", listOf(0L to 2L, 1L to -1L)) +
            row("integer.derived", admitted) +
            event("integer.stored", 0, 2) +
            row("integer.stored-row", admitted) +
            event("consumer.later", 0, 2, 1)
        val session = buildJsonObject {
            put("event", "native-capture")
            put("session", 0)
            put("traceMode", "integer-lineage")
            put("original", model)
            put("prepared", model)
            put("preparedSha256", sha256(model.encodeToByteArray()))
            put("preparedObjective", buildJsonObject {
                put("constant", 0)
                put("boolWeights", JsonArray(emptyList()))
                put("intCoefficients", JsonArray(listOf(2, -1, 0).map(::JsonPrimitive)))
                put("realTerms", 0)
            })
            put("trace", buildJsonObject { put("events", JsonArray(events)) })
        }
        val arm = buildJsonObject {
            put("event", "arm-result")
            put("seed", 1)
            put("sourceConclusion", "OPTIMAL")
            put("exactObjective", "0")
        }
        return listOf(session.toString(), arm.toString())
    }

    @Test
    fun `row rederived from its premises with a later use should qualify`() {
        val report = IntegerRowReplayCheck.check(capture(admittedX0 = 4), case = null)

        assertTrue(report.getValue("qualifies").jsonPrimitive.boolean)
    }

    @Test
    fun `admitted row with a changed coefficient should not rederive`() {
        val report = IntegerRowReplayCheck.check(capture(admittedX0 = 3), case = null)

        assertFalse(report.getValue("qualifies").jsonPrimitive.boolean)
        assertFalse(report.getValue("rows").jsonArray.single().jsonObject.getValue("rederived").jsonPrimitive.boolean)
    }

    @Test
    fun `row rederived through an objective cutoff should not qualify`() {
        val report = IntegerRowReplayCheck.check(capture(admittedX0 = 4, throughCutoff = true), case = null)

        val row = report.getValue("rows").jsonArray.single().jsonObject
        assertTrue(row.getValue("rederived").jsonPrimitive.boolean)
        assertFalse(report.getValue("qualifies").jsonPrimitive.boolean)
    }

    @Test
    fun `Boolean PB and cardinality rows should rederive and qualify`() {
        val boolModel = buildJsonObject {
            put("bools", 5)
            put("ints", buildJsonArray {
                add(buildJsonObject {
                    put("lower", 0)
                    put("upper", 0)
                })
            })
            put("factors", buildJsonArray {
                add(buildJsonObject {
                    put("cardinality", buildJsonObject {
                        put("literals", JsonArray(listOf(0, 2, 4).map(::JsonPrimitive)))
                        put("min", 2)
                        put("max", 3)
                    })
                })
                add(buildJsonObject {
                    put("pseudoBoolean", buildJsonObject {
                        put("literals", JsonArray(listOf(2, 4, 6, 8).map(::JsonPrimitive)))
                        put("op", "LE")
                        put("coefficients", JsonArray(listOf(3, 3, 2, 2).map(::JsonPrimitive)))
                        put("bound", 7)
                    })
                })
            })
        }.toString()

        // (-b0 - b1 - b2 <= -2) * 3 + (3 b1 + 3 b2 + 2 b3 + 2 b4 <= 7) => -3 b0 + 2 b3 + 2 b4 <= 1
        fun boolRow(kind: String, bound: Long, terms: List<Pair<Long, Long>>) =
            listOf(event(kind, bound, -1), event("$kind.guard", -1)) + terms.map { (v, c) ->
                event("$kind.endpoint", v, c, 0, 1, 0, -1, -1)
            }
        val admitted = listOf(-5L to 2L, -4L to 2L, -1L to -3L)
        val events = listOf(event("analysis.begin", 1, 2, 10), event("analysis.seed", 1, 2)) +
            boolRow("integer.seed-row", 7, listOf(-5L to 2L, -4L to 2L, -3L to 3L, -2L to 3L)) +
            event("integer.eliminate", -2, 0, 5, 0) +
            boolRow("integer.pivot-row", -2, listOf(-3L to -1L, -2L to -1L, -1L to -1L)) +
            boolRow("integer.derived", 1, admitted) +
            event("integer.stored", 0, 2) +
            boolRow("integer.stored-row", 1, admitted) +
            event("consumer.later", 0, 2, 1)
        val session = buildJsonObject {
            put("event", "native-capture")
            put("session", 0)
            put("traceMode", "integer-lineage")
            put("original", boolModel)
            put("prepared", boolModel)
            put("preparedSha256", sha256(boolModel.encodeToByteArray()))
            put("preparedObjective", buildJsonObject {
                put("constant", 0)
                put("boolWeights", JsonArray(listOf(1, 0, 0, 0, 0).map(::JsonPrimitive)))
                put("intCoefficients", JsonArray(listOf(0).map(::JsonPrimitive)))
                put("realTerms", 0)
            })
            put("trace", buildJsonObject { put("events", JsonArray(events)) })
        }
        val arm = buildJsonObject {
            put("event", "arm-result")
            put("seed", 1)
            put("sourceConclusion", "OPTIMAL")
            put("exactObjective", "0")
        }

        val report = IntegerRowReplayCheck.check(listOf(session.toString(), arm.toString()), case = null)

        assertTrue(report.getValue("qualifies").jsonPrimitive.boolean)
    }

    @Test
    fun `exact Boolean linear row in original model should block novelty qualification`() {
        val boolModel = buildJsonObject {
            put("bools", 5)
            put("ints", buildJsonArray {
                add(buildJsonObject {
                    put("lower", 0)
                    put("upper", 0)
                })
            })
            put("factors", buildJsonArray {
                add(buildJsonObject {
                    put("cardinality", buildJsonObject {
                        put("literals", JsonArray(listOf(0, 2, 4).map(::JsonPrimitive)))
                        put("min", 2)
                        put("max", 3)
                    })
                })
                add(buildJsonObject {
                    put("pseudoBoolean", buildJsonObject {
                        put("literals", JsonArray(listOf(2, 4, 6, 8).map(::JsonPrimitive)))
                        put("op", "LE")
                        put("coefficients", JsonArray(listOf(3, 3, 2, 2).map(::JsonPrimitive)))
                        put("bound", 7)
                    })
                })
                add(buildJsonObject {
                    put("linear", buildJsonObject {
                        put("vars", JsonArray(emptyList()))
                        put("boolLits", JsonArray(listOf(0, 6, 8).map(::JsonPrimitive)))
                        put("op", "LE")
                        put("coefficients", JsonArray(listOf(-3, 2, 2).map(::JsonPrimitive)))
                        put("bound", 1)
                    })
                })
            })
        }.toString()
        fun boolRow(kind: String, bound: Long, terms: List<Pair<Long, Long>>) =
            listOf(event(kind, bound, -1), event("$kind.guard", -1)) + terms.map { (v, c) ->
                event("$kind.endpoint", v, c, 0, 1, 0, -1, -1)
            }
        val admitted = listOf(-5L to 2L, -4L to 2L, -1L to -3L)
        val events = listOf(event("analysis.begin", 1, 2, 10), event("analysis.seed", 1, 2)) +
            boolRow("integer.seed-row", 7, listOf(-5L to 2L, -4L to 2L, -3L to 3L, -2L to 3L)) +
            event("integer.eliminate", -2, 0, 5, 0) +
            boolRow("integer.pivot-row", -2, listOf(-3L to -1L, -2L to -1L, -1L to -1L)) +
            boolRow("integer.derived", 1, admitted) +
            event("integer.stored", 0, 3) +
            boolRow("integer.stored-row", 1, admitted) +
            event("consumer.later", 0, 3, 1)
        val session = buildJsonObject {
            put("event", "native-capture")
            put("session", 0)
            put("traceMode", "integer-lineage")
            put("original", boolModel)
            put("prepared", boolModel)
            put("preparedSha256", sha256(boolModel.encodeToByteArray()))
            put("trace", buildJsonObject { put("events", JsonArray(events)) })
        }
        val arm = buildJsonObject {
            put("event", "arm-result")
            put("seed", 1)
            put("sourceConclusion", "OPTIMAL")
            put("exactObjective", "0")
        }

        val report = IntegerRowReplayCheck.check(listOf(session.toString(), arm.toString()), case = null)

        assertFalse(report.getValue("qualifies").jsonPrimitive.boolean)
    }

    @Test
    fun `declared values endpoints should govern saturation during replay`() {
        val narrowedModel = buildJsonObject {
            put("ints", buildJsonArray {
                add(buildJsonObject {
                    put("lower", 0)
                    put("upper", 6)
                    put("values", buildJsonArray { add(JsonArray(listOf(0, 1).map(::JsonPrimitive))) })
                })
                add(buildJsonObject {
                    put("lower", 0)
                    put("upper", 12)
                })
                add(buildJsonObject {
                    put("lower", 0)
                    put("upper", 24)
                })
            })
            put("factors", buildJsonArray {
                add(buildJsonObject {
                    put("linear", buildJsonObject {
                        put("vars", JsonArray(listOf(0, 1, 2).map(::JsonPrimitive)))
                        put("op", "LE")
                        put("coefficients", JsonArray(listOf(2, 1, -1).map(::JsonPrimitive)))
                        put("bound", 3)
                    })
                })
                add(linear(listOf(0, 1), listOf(2, -1)))
            })
        }.toString()

        // 4*x0 - x2 <= 3 with x0 in {0, 1} and x2 in 0..24 has degree = -3 + 4*1 - 1*0 = 1, saturating to x0 - x2 <= 0.
        fun boundRow(kind: String, bound: Long, terms: List<Pair<Long, Long>>) =
            listOf(event(kind, bound, -1), event("$kind.guard", -1)) + terms.map { (v, c) ->
                event("$kind.endpoint", v, c, 0, 1, 0, -1, -1)
            }
        val admitted = listOf(0L to 1L, 2L to -1L)
        val events = listOf(event("analysis.begin", 0, 2, 10), event("analysis.seed", 0, 2)) +
            boundRow("integer.seed-row", 3, listOf(0L to 2L, 1L to 1L, 2L to -1L)) +
            event("integer.eliminate", 1, 1, 5, 0) +
            boundRow("integer.pivot-row", 0, listOf(0L to 2L, 1L to -1L)) +
            boundRow("integer.derived", 0, admitted) +
            event("integer.stored", 0, 2) +
            boundRow("integer.stored-row", 0, admitted) +
            event("consumer.later", 0, 2, 1)
        val session = buildJsonObject {
            put("event", "native-capture")
            put("session", 0)
            put("traceMode", "integer-lineage")
            put("original", narrowedModel)
            put("prepared", narrowedModel)
            put("preparedSha256", sha256(narrowedModel.encodeToByteArray()))
            put("trace", buildJsonObject { put("events", JsonArray(events)) })
        }
        val arm = buildJsonObject {
            put("event", "arm-result")
            put("seed", 1)
            put("sourceConclusion", "OPTIMAL")
            put("exactObjective", "0")
        }

        val report = IntegerRowReplayCheck.check(listOf(session.toString(), arm.toString()), case = null)

        assertTrue(report.getValue("qualifies").jsonPrimitive.boolean)
    }
}
