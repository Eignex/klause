package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipFunctionKind
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.mipPolynomialDegree
import com.eignex.klause.formats.validateMipFunctionBase
import com.eignex.klause.formats.validateMipFunctionMode
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo

internal class MpsFunctionRecord(private val kind: MipFunctionKind) {
    private var options = false
    private var input: String? = null
    private var result: String? = null
    private var parameter: BigFraction? = null
    private val polynomial = LinkedHashMap<BigInt, BigFraction>()
    private var previous: BigInt? = null

    fun isOperandRecord(fields: List<String>, columnExists: (String) -> Boolean): Boolean =
        input == null && fields.size == 2 && fields.all(columnExists)

    fun read(
        fields: List<String>,
        columnExists: (String) -> Boolean,
        number: (String) -> BigFraction,
        exactNumber: (String) -> BigFraction,
    ) {
        if (input == null) {
            if (fields[0].equals("Options", ignoreCase = true) && !isOperandRecord(fields, columnExists)) {
                if (options || fields.size !in 5..6) mpsError("invalid GENCONS function options")
                options = true
                val values = fields.drop(1).map(number)
                values.getOrNull(4)?.let { validateMipFunctionMode(it, ::mpsError) }
                return
            }
            if (!isOperandRecord(fields, columnExists)) mpsError("GENCONS function requires two named columns")
            input = fields[0]
            result = fields[1]
            return
        }
        if (kind == MipFunctionKind.POLY) {
            readMonomial(fields, number, exactNumber)
        } else {
            if (!parameterized || fields.size != 1 || parameter != null) mpsError("unexpected GENCONS function data")
            parameter = number(fields.single()).also {
                if (kind != MipFunctionKind.POW) validateMipFunctionBase(it, kind == MipFunctionKind.LOGA, ::mpsError)
            }
        }
    }

    fun finish(): MipFunctionalConstraint.Univariate {
        val operand = input ?: mpsError("GENCONS function is missing its input column")
        val target = result ?: mpsError("GENCONS function is missing its result column")
        if (kind == MipFunctionKind.POLY && polynomial.isEmpty()) mpsError("GENCONS POLY requires a coefficient")
        if (parameterized && parameter == null) mpsError("GENCONS function is missing its exponent or base")
        return MipFunctionalConstraint.Univariate(kind, operand, target, parameter, polynomial.toMap())
    }

    private fun readMonomial(
        fields: List<String>,
        number: (String) -> BigFraction,
        exactNumber: (String) -> BigFraction,
    ) {
        if (fields.size != 2) mpsError("GENCONS POLY requires a coefficient and degree per record")
        val degree = mipPolynomialDegree(exactNumber(fields[1]), ::mpsError)
        val last = previous
        if (last != null && degree >= last) mpsError("GENCONS polynomial degrees must be strictly decreasing")
        polynomial[degree] = number(fields[0])
        previous = degree
    }

    private val parameterized: Boolean get() =
        kind == MipFunctionKind.POW || kind == MipFunctionKind.EXPA || kind == MipFunctionKind.LOGA
}
