package com.eignex.klause.arithmetic.json

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.arithmetic.polynomial.SparseCoefficients
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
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
    fun decodeFromJsonElement(element: JsonElement): ExactRealValue {
        var polls = 0
        val stop = ExecutionControl { ++polls > 100000 }
        val algebraic = AlgebraicArithmetic(PolynomialArithmetic(stop))
        val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(stop, maximumWork = 100000), algebraic)
        fun decode(node: JsonElement, depth: Int): ExactRealValue {
            require(depth <= 128) { "exact real expression is too deep" }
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
                    val coefficients = rootCoefficients(payload) { if (stop()) throw PolynomialInterrupted() }
                    val index = (payload["index"] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                        ?: invalid("root index must be an integer")
                    require(index > 0) { "root index must be positive" }
                    val roots = algebraic.roots(RationalPolynomial(coefficients))
                    require(index <= roots.size) { "root index exceeds the number of distinct real roots" }
                    arithmetic.scalar(roots[index - 1])
                }

                "pi" -> {
                    require(payload is JsonObject && payload.isEmpty()) { "pi requires an empty object" }
                    arithmetic.pi()
                }

                "exp", "log", "sin", "cos" -> arithmetic.function(
                    ExactRealFunction.valueOf(key.uppercase()),
                    decode(payload, depth + 1),
                )

                "add" -> arithmetic.add(operands())

                "multiply" -> arithmetic.multiply(operands())

                "power" -> {
                    require(payload is JsonArray && payload.size == 2) { "power requires a base and exponent" }
                    val exponent = (payload[1] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                        ?: invalid("power exponent must be an integer")
                    require(exponent >= 0) { "power exponent must be nonnegative" }
                    arithmetic.power(decode(payload[0], depth + 1), exponent)
                }

                else -> invalid("unknown exact real operator '$key'")
            }
        }
        return try {
            decode(element, 0)
        } catch (error: RealDomainInvalid) {
            invalid("exact real function domain is invalid", error)
        } catch (error: RealCertificationUnavailable) {
            invalid("exact real function domain could not be certified", error)
        } catch (error: PolynomialInterrupted) {
            invalid("exact real decoding allowance exceeded", error)
        } catch (error: PolynomialResourceLimit) {
            invalid("exact real polynomial representation limit exceeded", error)
        } catch (error: TranscendentalInterrupted) {
            invalid("exact real decoding allowance exceeded", error)
        } catch (error: TranscendentalResourceLimit) {
            invalid("exact real analytic representation limit exceeded", error)
        }
    }

    /** Decode JSON text using the same closed expression contract. */
    fun decodeFromString(text: String): ExactRealValue = decodeFromJsonElement(Json.parseToJsonElement(text))

    private fun invalid(message: String, cause: Throwable? = null): Nothing =
        throw IllegalArgumentException(message, cause)

    private fun rootCoefficients(payload: JsonObject, checkpoint: () -> Unit): List<BigFraction> {
        fun fraction(element: JsonElement): BigFraction {
            checkpoint()
            require(element is JsonPrimitive && element.isString) { "root coefficients must be fraction strings" }
            return Json.decodeFromJsonElement(BigFractionSerializer, element)
        }
        if (payload.keys == setOf("terms", "index")) {
            val terms = payload["terms"] as? JsonArray ?: invalid("root terms must be an array")
            require(terms.isNotEmpty()) { "root requires a nonempty polynomial" }
            val coefficients = MutableIntObjectMap<BigFraction>()
            var greatest = -1
            for (term in terms) {
                require(term is JsonArray && term.size == 2) { "root terms require exponent and coefficient" }
                val exponent = (term[0] as? JsonPrimitive)?.takeUnless { it.isString }?.intOrNull
                    ?: invalid("root exponent must be an integer")
                require(exponent > greatest && exponent < Int.MAX_VALUE) {
                    "root exponents must be nonnegative, representable and strictly increasing"
                }
                val coefficient = fraction(term[1])
                require(!coefficient.isZero) { "root terms must have nonzero coefficients" }
                coefficients.put(exponent, coefficient)
                greatest = exponent
            }
            require(greatest > 0) { "root requires a nonconstant polynomial" }
            return SparseCoefficients(greatest + 1, BigFraction.ZERO, coefficients)
        }
        require(payload.keys == setOf("coefficients", "index")) { "root requires a polynomial and index" }
        val coefficients = payload["coefficients"] as? JsonArray ?: invalid("root coefficients must be an array")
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
