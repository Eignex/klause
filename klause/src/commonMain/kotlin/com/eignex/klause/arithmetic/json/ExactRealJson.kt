package com.eignex.klause.arithmetic.json

import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.arithmetic.polynomial.SparseCoefficients
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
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
    private sealed interface DecodeFrame {
        class Visit(val element: JsonElement) : DecodeFrame
        class Function(val function: ExactRealFunction) : DecodeFrame
        class Sum(val count: Int) : DecodeFrame
        class Product(val count: Int) : DecodeFrame
        class Power(val exponent: Int) : DecodeFrame
    }

    private sealed interface EncodeFrame {
        class Visit(val node: ExactRealExpression) : EncodeFrame
        class Function(val name: String) : EncodeFrame
        class Aggregate(val key: String, val count: Int) : EncodeFrame
        class Power(val exponent: Int) : EncodeFrame
    }

    /** Encode the exact expression without numerical projection. */
    fun encodeToJsonElement(value: ExactRealValue): JsonElement {
        val frames = ArrayDeque<EncodeFrame>()
        val results = ArrayList<JsonElement>()
        frames.addLast(EncodeFrame.Visit(value.expression))
        while (frames.isNotEmpty()) {
            when (val frame = frames.removeLast()) {
                is EncodeFrame.Visit -> when (val node = frame.node) {
                    is ExactRealExpression.Algebraic -> results.add(
                        node.value.rational?.let { JsonPrimitive(it.toString()) }
                            ?: encodeRoot(node.value.definingPolynomial, node.value.rootIndex),
                    )

                    is ExactRealExpression.Root -> results.add(
                        encodeRoot(node.definingPolynomial, node.rootIndex),
                    )

                    ExactRealExpression.Pi -> results.add(buildJsonObject { put("pi", JsonObject(emptyMap())) })

                    is ExactRealExpression.Function -> {
                        frames.addLast(EncodeFrame.Function(node.function.name.lowercase()))
                        frames.addLast(EncodeFrame.Visit(node.argument))
                    }

                    is ExactRealExpression.Sum -> {
                        val operands = node.operands
                        frames.addLast(EncodeFrame.Aggregate("add", operands.size))
                        for (index in operands.lastIndex downTo 0) {
                            frames.addLast(EncodeFrame.Visit(operands[index]))
                        }
                    }

                    is ExactRealExpression.Product -> {
                        val operands = node.operands
                        frames.addLast(EncodeFrame.Aggregate("multiply", operands.size))
                        for (index in operands.lastIndex downTo 0) {
                            frames.addLast(EncodeFrame.Visit(operands[index]))
                        }
                    }

                    is ExactRealExpression.Power -> {
                        frames.addLast(EncodeFrame.Power(node.exponent))
                        frames.addLast(EncodeFrame.Visit(node.base))
                    }
                }

                is EncodeFrame.Function -> {
                    val argument = results.removeAt(results.lastIndex)
                    results.add(buildJsonObject { put(frame.name, argument) })
                }

                is EncodeFrame.Aggregate -> {
                    val operands = results.popLast(frame.count)
                    results.add(buildJsonObject { put(frame.key, JsonArray(operands)) })
                }

                is EncodeFrame.Power -> {
                    val base = results.removeAt(results.lastIndex)
                    results.add(buildJsonObject {
                        put("power", JsonArray(listOf(base, JsonPrimitive(frame.exponent))))
                    })
                }
            }
        }
        return results.single()
    }

    /** Encode the exact expression as JSON text. */
    fun encodeToString(value: ExactRealValue): String = encodeToJsonElement(value).toString()

    /** Decode the exact expression structurally without isolating roots or checking analytic domains. */
    fun decodeFromJsonElement(element: JsonElement): ExactRealValue {
        val frames = ArrayDeque<DecodeFrame>()
        val results = ArrayList<ExactRealExpression>()
        frames.addLast(DecodeFrame.Visit(element))
        while (frames.isNotEmpty()) {
            when (val frame = frames.removeLast()) {
                is DecodeFrame.Visit -> {
                    val node = frame.element
                    if (node is JsonPrimitive) {
                        require(node.isString) { "an exact rational must be a fraction string" }
                        results.add(decodedRational(Json.decodeFromJsonElement(BigFractionSerializer, node)))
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
                            results.add(decodedRoot(coefficients, index))
                        }

                        "pi" -> {
                            require(payload is JsonObject && payload.isEmpty()) { "pi requires an empty object" }
                            results.add(ExactRealExpression.Pi)
                        }

                        "exp", "log", "sin", "cos", "atan", "asin", "acos", "logistic" -> {
                            frames.addLast(DecodeFrame.Function(ExactRealFunction.valueOf(key.uppercase())))
                            frames.addLast(DecodeFrame.Visit(payload))
                        }

                        "add" -> {
                            require(payload is JsonArray) { "add requires an operand array" }
                            frames.addLast(DecodeFrame.Sum(payload.size))
                            for (index in payload.lastIndex downTo 0) {
                                frames.addLast(DecodeFrame.Visit(payload[index]))
                            }
                        }

                        "multiply" -> {
                            require(payload is JsonArray) { "multiply requires an operand array" }
                            frames.addLast(DecodeFrame.Product(payload.size))
                            for (index in payload.lastIndex downTo 0) {
                                frames.addLast(DecodeFrame.Visit(payload[index]))
                            }
                        }

                        "power" -> {
                            require(payload is JsonArray && payload.size == 2) { "power requires a base and exponent" }
                            val exponent = (payload[1] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                                ?: invalidExactReal("power exponent must be an integer")
                            require(exponent >= 0) { "power exponent must be nonnegative" }
                            frames.addLast(DecodeFrame.Power(exponent))
                            frames.addLast(DecodeFrame.Visit(payload[0]))
                        }

                        else -> invalidExactReal("unknown exact real operator '$key'")
                    }
                }

                is DecodeFrame.Function -> {
                    val argument = results.removeAt(results.lastIndex)
                    results.add(ExactRealExpression.Function(frame.function, argument))
                }

                is DecodeFrame.Sum -> results.add(ExactRealExpression.Sum(results.popLast(frame.count)))

                is DecodeFrame.Product -> results.add(ExactRealExpression.Product(results.popLast(frame.count)))

                is DecodeFrame.Power -> {
                    val base = results.removeAt(results.lastIndex)
                    results.add(ExactRealExpression.Power(base, frame.exponent))
                }
            }
        }
        return decodedExactReal(results.single())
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

    private fun <T> MutableList<T>.popLast(count: Int): List<T> {
        if (count == 0) return emptyList()
        val slice = subList(size - count, size)
        return slice.toList().also { slice.clear() }
    }

    private const val DENSE_JSON_COEFFICIENTS = 1024
}
