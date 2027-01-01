package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipFunctionKind
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.compareNonNegativeDecimalIntegers
import com.eignex.klause.formats.validateMipFunctionBase
import com.eignex.klause.formats.validateMipFunctionMode
import com.eignex.klause.formats.validateMipPolynomialDegree

internal class MpsFunctionRecord(private val kind: MipFunctionKind) {
    private var options = false
    private var input: String? = null
    private var result: String? = null
    private var parameter: SourceNumber? = null
    private val polynomial = ArrayList<Pair<SourceNumber, SourceNumber>>()
    private var previous: SourceNumber? = null

    fun isOperandRecord(fields: List<String>, columnExists: (String) -> Boolean): Boolean =
        input == null && fields.size == 2 && fields.all(columnExists)

    fun read(
        fields: List<String>,
        columnExists: (String) -> Boolean,
        number: (String) -> SourceNumber,
        exactNumber: (String) -> SourceNumber,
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
        return MipFunctionalConstraint.Univariate(kind, operand, target, parameter, polynomial.toList())
    }

    private fun readMonomial(
        fields: List<String>,
        number: (String) -> SourceNumber,
        exactNumber: (String) -> SourceNumber,
    ) {
        if (fields.size != 2) mpsError("GENCONS POLY requires a coefficient and degree per record")
        val degree = validateMipPolynomialDegree(exactNumber(fields[1]), ::mpsError)
        val last = previous
        if (last != null && compareNonNegativeDecimalIntegers(degree, last) >= 0) {
            mpsError("GENCONS polynomial degrees must be strictly decreasing")
        }
        polynomial.add(degree to number(fields[0]))
        previous = degree
    }

    private val parameterized: Boolean get() =
        kind == MipFunctionKind.POW || kind == MipFunctionKind.EXPA || kind == MipFunctionKind.LOGA
}
