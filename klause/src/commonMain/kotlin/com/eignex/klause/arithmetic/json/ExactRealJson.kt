package com.eignex.klause.arithmetic.json

import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.evaluate
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.klause.util.real.SparseCoefficients
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonElement
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonArray
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.intOrNull
import kotlinx.serialization.json.put

/**
 * Canonical JSON for closed [ExactRealValue] expressions. Rational leaves are fraction strings;
 * algebraic leaves select a one-based distinct real root of a rational polynomial with ascending coefficients.
 * Analytic functions, sums, products and powers use structured operator nodes. Approximations and
 * isolating intervals have no identity or decoding authority.
 */
object ExactRealJson {
    /** Encode the exact expression without numerical projection. */
    fun encodeToJsonElement(value: ExactRealValue): JsonElement = value.expression.evaluate({}) { node, operands ->
        when (node) {
            is ExactRealExpression.Algebraic -> node.value.rational?.let { JsonPrimitive(it.toString()) }
                ?: encodeRoot(node.value.definingPolynomial, node.value.rootIndex)

            is ExactRealExpression.Root -> encodeRoot(node.definingPolynomial, node.rootIndex)

            ExactRealExpression.Pi -> operator("pi", JsonObject(emptyMap()))

            is ExactRealExpression.Function -> operator(node.function.name.lowercase(), operands.single())

            is ExactRealExpression.Sum -> operator("add", JsonArray(operands))

            is ExactRealExpression.Product -> operator("multiply", JsonArray(operands))

            is ExactRealExpression.Power ->
                operator("power", JsonArray(listOf(operands.single(), JsonPrimitive(node.exponent))))
        }
    }

    private fun operator(key: String, payload: JsonElement): JsonElement = JsonObject(mapOf(key to payload))

    /** Encode the exact expression as JSON text. */
    fun encodeToString(value: ExactRealValue): String = encodeToJsonElement(value).toString()

    /** Decode the exact expression structurally without isolating roots or checking analytic domains. */
    fun decodeFromJsonElement(element: JsonElement): ExactRealValue {
        val decoder = ExactRealDecoder()
        // Elements still to read, above the operators that wait for them as operands.
        val pending = ArrayDeque<Any>()
        fun await(node: ExactRealNode, operands: List<JsonElement>) {
            pending.addLast(node)
            for (operand in operands.asReversed()) pending.addLast(operand)
        }
        pending.addLast(element)
        while (pending.isNotEmpty()) {
            val node = pending.removeLast()
            if (node is ExactRealNode) {
                decoder.add(node)
                continue
            }
            if (node is JsonPrimitive) {
                require(node.isString) { "an exact rational must be a fraction string" }
                decoder.add(ExactRealNode.Rational(Json.decodeFromJsonElement(BigFractionSerializer, node)))
                continue
            }
            require(node is JsonObject && node.size == 1) { "expected one exact real operator" }
            val (key, payload) = node.entries.single()
            when (key) {
                "root" -> {
                    require(payload is JsonObject) { "root requires a polynomial and index" }
                    val coefficients = rootCoefficients(payload)
                    val index = (payload["index"] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                        ?: invalidExactReal("root index must be an integer")
                    decoder.add(ExactRealNode.DenseRoot(coefficients, index))
                }

                "pi" -> {
                    require(payload is JsonObject && payload.isEmpty()) { "pi requires an empty object" }
                    decoder.add(ExactRealNode.Pi)
                }

                "exp", "log", "sin", "cos", "atan", "asin", "acos", "logistic" ->
                    await(ExactRealNode.Function(ExactRealFunction.valueOf(key.uppercase())), listOf(payload))

                "add" -> {
                    require(payload is JsonArray) { "add requires an operand array" }
                    await(ExactRealNode.Sum(payload.size), payload)
                }

                "multiply" -> {
                    require(payload is JsonArray) { "multiply requires an operand array" }
                    await(ExactRealNode.Product(payload.size), payload)
                }

                "power" -> {
                    require(payload is JsonArray && payload.size == 2) { "power requires a base and exponent" }
                    val exponent = (payload[1] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                        ?: invalidExactReal("power exponent must be an integer")
                    require(exponent >= 0) { "power exponent must be nonnegative" }
                    await(ExactRealNode.Power(exponent), listOf(payload[0]))
                }

                else -> invalidExactReal("unknown exact real operator '$key'")
            }
        }
        return decoder.value()
    }

    /** Decode JSON text using the same structural expression contract. */
    fun decodeFromString(text: String): ExactRealValue = decodeFromJsonElement(Json.parseToJsonElement(text))

    private fun rootCoefficients(payload: JsonObject): List<BigFraction> {
        fun fraction(element: JsonElement): BigFraction {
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

    private fun encodeRoot(polynomial: RationalPolynomial, rootIndex: Int): JsonElement = buildJsonObject {
        put(
            "root",
            buildJsonObject {
                if (polynomial.degree < DENSE_JSON_COEFFICIENTS) {
                    val coefficients = polynomial.coefficients.map { JsonPrimitive(it.toString()) }
                    put("coefficients", JsonArray(coefficients))
                } else {
                    put("terms", buildJsonArray {
                        polynomial.forEachCoefficient { exponent, coefficient ->
                            if (!coefficient.isZero) {
                                add(JsonArray(listOf(JsonPrimitive(exponent), JsonPrimitive(coefficient.toString()))))
                            }
                        }
                    })
                }
                put("index", rootIndex)
            },
        )
    }

    private const val DENSE_JSON_COEFFICIENTS = 1024
}
