package com.eignex.klause.arithmetic.json

import com.eignex.klause.arithmetic.polynomial.SparseCoefficients
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.*

/**
 * Canonical JSON for closed [ExactRealValue] expressions. Rational leaves are fraction strings;
 * algebraic leaves select a one-based distinct real root of a rational polynomial with ascending coefficients.
 * Analytic functions, sums, products and powers use structured operator nodes. Approximations and
 * isolating intervals have no identity or decoding authority.
 */
object ExactRealJson {
    /** Encode the exact expression without numerical projection. */
    fun encodeToJsonElement(value: ExactRealValue): JsonElement = encode(value.expression)

    /** Encode the exact expression as JSON text. */
    fun encodeToString(value: ExactRealValue): String = encodeToJsonElement(value).toString()

    /** Decode and validate every root selection, exponent and analytic function domain. */
    fun decodeFromJsonElement(element: JsonElement): ExactRealValue = decodeExactReal {
        fun decode(node: JsonElement, depth: Int): ExactRealValue {
            requireExactRealDepth(depth)
            if (node is JsonPrimitive) {
                require(node.isString) { "an exact rational must be a fraction string" }
                return arithmetic.rational(Json.decodeFromJsonElement(BigFractionSerializer, node))
            }
            require(node is JsonObject && node.size == 1) { "expected one exact real operator" }
            val (key, payload) = node.entries.single()
            fun operands(): List<ExactRealValue> {
                require(payload is JsonArray) { "$key requires an operand array" }
                return payload.map { decode(it, depth + 1) }
            }
            return when (key) {
                "root" -> {
                    require(payload is JsonObject) { "root requires a polynomial and index" }
                    val coefficients = rootCoefficients(payload, ::checkpoint)
                    val index = (payload["index"] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                        ?: invalidExactReal("root index must be an integer")
                    root(coefficients, index)
                }

                "pi" -> {
                    require(payload is JsonObject && payload.isEmpty()) { "pi requires an empty object" }
                    arithmetic.pi()
                }

                "exp", "log", "sin", "cos", "atan", "asin", "acos", "logistic" -> arithmetic.function(
                    ExactRealFunction.valueOf(key.uppercase()),
                    decode(payload, depth + 1),
                )

                "add" -> arithmetic.add(operands())

                "multiply" -> arithmetic.multiply(operands())

                "power" -> {
                    require(payload is JsonArray && payload.size == 2) { "power requires a base and exponent" }
                    val exponent = (payload[1] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                        ?: invalidExactReal("power exponent must be an integer")
                    require(exponent >= 0) { "power exponent must be nonnegative" }
                    arithmetic.power(decode(payload[0], depth + 1), exponent)
                }

                else -> invalidExactReal("unknown exact real operator '$key'")
            }
        }
        decode(element, 0)
    }

    /** Decode JSON text using the same closed expression contract. */
    fun decodeFromString(text: String): ExactRealValue = decodeFromJsonElement(Json.parseToJsonElement(text))

    private fun rootCoefficients(payload: JsonObject, checkpoint: () -> Unit): List<BigFraction> {
        fun fraction(element: JsonElement): BigFraction {
            checkpoint()
            require(element is JsonPrimitive && element.isString) { "root coefficients must be fraction strings" }
            return Json.decodeFromJsonElement(BigFractionSerializer, element)
        }
        if (payload.keys == setOf("terms", "index")) {
            val terms = payload["terms"] as? JsonArray ?: invalidExactReal("root terms must be an array")
            require(terms.isNotEmpty()) { "root requires a nonempty polynomial" }
            val termsByExponent = SparseRootTerms()
            for (term in terms) {
                require(term is JsonArray && term.size == 2) { "root terms require exponent and coefficient" }
                val exponent = (term[0] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                    ?: invalidExactReal("root exponent must be an integer")
                termsByExponent.add(exponent, fraction(term[1]))
            }
            return termsByExponent.toCoefficients()
        }
        require(payload.keys == setOf("coefficients", "index")) { "root requires a polynomial and index" }
        val coefficients = payload["coefficients"] as? JsonArray
            ?: invalidExactReal("root coefficients must be an array")
        require(coefficients.size >= 2) { "root requires a nonconstant polynomial" }
        if (coefficients.size <= DENSE_JSON_COEFFICIENTS) {
            return coefficients.map(::fraction).also {
                require(!it.last().isZero) { "root polynomial must have nonzero leading coefficient" }
            }
        }
        val nonzero = MutableIntObjectMap<BigFraction>()
        for (exponent in coefficients.indices) {
            val coefficient = fraction(coefficients[exponent])
            if (!coefficient.isZero) nonzero.put(exponent, coefficient)
        }
        require(nonzero[coefficients.lastIndex] != null) { "root polynomial must have nonzero leading coefficient" }
        return SparseCoefficients(coefficients.size, BigFraction.ZERO, nonzero)
    }

    private fun encode(node: ExactRealExpression): JsonElement = when (node) {
        is ExactRealExpression.Algebraic -> node.value.rational?.let { JsonPrimitive(it.toString()) }
            ?: buildJsonObject {
                put(
                    "root",
                    buildJsonObject {
                        val polynomial = node.value.definingPolynomial
                        if (polynomial.degree < DENSE_JSON_COEFFICIENTS) {
                            val coefficients = node.value.definingCoefficients.map { JsonPrimitive(it.toString()) }
                            put("coefficients", JsonArray(coefficients))
                        } else {
                            put("terms", buildJsonArray {
                                polynomial.forEachCoefficient { exponent, coefficient ->
                                    if (!coefficient.isZero) {
                                        add(JsonArray(listOf(JsonPrimitive(exponent),
                                            JsonPrimitive(coefficient.toString()))))
                                    }
                                }
                            })
                        }
                        put("index", node.value.rootIndex)
                    },
                )
            }

        ExactRealExpression.Pi -> buildJsonObject { put("pi", JsonObject(emptyMap())) }

        is ExactRealExpression.Function -> buildJsonObject {
            put(node.function.name.lowercase(), encode(node.argument))
        }

        is ExactRealExpression.Sum -> buildJsonObject { put("add", JsonArray(node.operands.map(::encode))) }

        is ExactRealExpression.Product -> buildJsonObject { put("multiply", JsonArray(node.operands.map(::encode))) }

        is ExactRealExpression.Power -> buildJsonObject {
            put("power", JsonArray(listOf(encode(node.base), JsonPrimitive(node.exponent))))
        }
    }

    private const val DENSE_JSON_COEFFICIENTS = 1024
}
