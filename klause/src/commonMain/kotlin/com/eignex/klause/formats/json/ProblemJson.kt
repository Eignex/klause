package com.eignex.klause.formats.json

import com.eignex.klause.factor.codec.FactorCodec
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.factor.codec.MissingFactorCodecException
import com.eignex.klause.formats.ProblemSerializer
import com.eignex.klause.ir.Problem
import com.eignex.skema.schemaJsonConfig
import com.eignex.skema.serialization.JsonNodeCatalog
import com.eignex.skema.serialization.toJsonSchema
import kotlinx.serialization.SerializationException
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject

/**
 * Lossless JSON interchange of [Problem] models using [ProblemSerializer]. Each factor is one
 * `{key: payload}` node written by the [FactorCodec] registered for its exact class. A factor or key without a
 * codec fails with [MissingFactorCodecException]. Decoding is strict and reports malformed input as a
 * [JsonFormatException] naming its document path.
 */
class ProblemJson(
    /** Codecs this instance reads and writes factors with. */
    val codecs: FactorCodecs = FactorCodecs.builtin,
) {
    private val json: Json = Json { schemaJsonConfig() }
    private val serializer = ProblemSerializer(codecs)
    private val catalog: JsonNodeCatalog = JsonNodeCatalog { listOf(codecs.nodeSerializer, FloatSemanticsSerializer) }

    /** Encode [problem] as a JSON object. */
    fun encodeToJsonElement(problem: Problem): JsonObject = withJsonErrors("unrepresentable problem") {
        json.encodeToJsonElement(serializer, problem) as JsonObject
    }

    /** Encode [problem] as JSON text. */
    fun encodeToString(problem: Problem): String = encodeToJsonElement(problem).toString()

    /** Decode a document produced by [encodeToJsonElement]. */
    fun decodeFromJsonElement(element: JsonElement): Problem = withJsonErrors("malformed problem document") {
        json.decodeFromJsonElement(serializer, element)
    }

    /** Decode JSON [text] produced by [encodeToString]. */
    fun decodeFromString(text: String): Problem = decodeFromJsonElement(withJsonErrors("malformed JSON") {
        json.parseToJsonElement(text)
    })

    /** JSON Schema (draft 2020-12) of the documents this instance reads, derived from the same serializers. */
    fun jsonSchema(): JsonObject = serializer.jsonDocumentSerializer.toJsonSchema(catalog, json)

    /** Shared instances. */
    companion object {
        /** An instance over [FactorCodecs.builtin]. */
        val default: ProblemJson by lazy { ProblemJson() }
    }
}

private inline fun <T> withJsonErrors(fallback: String, block: () -> T): T = try {
    block()
} catch (e: MissingFactorCodecException) {
    throw e
} catch (e: SerializationException) {
    throw JsonFormatException(e.message ?: fallback, e)
}
