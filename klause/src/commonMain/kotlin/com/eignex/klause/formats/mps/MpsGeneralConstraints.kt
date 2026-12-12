package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipGeneralArgument
import com.eignex.klause.formats.MipGeneralConstraint
import com.eignex.klause.formats.MipGeneralRelation
import com.eignex.klause.formats.MipGeneralType
import com.eignex.klause.formats.MipPiecewiseLinear
import com.eignex.util.numbers.BigFraction

internal class MpsGeneralConstraints {
    private val constraints = ArrayList<MipGeneralRelation>()
    private var type: MipGeneralType? = null
    private var result: String? = null
    private val arguments = ArrayList<MipGeneralArgument>()
    private var piecewise = false
    private var input: String? = null
    private val points = ArrayList<Pair<BigFraction, BigFraction>>()

    fun read(fields: List<String>, offset: Int, columnExists: (String) -> Boolean, number: (String) -> BigFraction) {
        val operation = fields[0].uppercase() in OPERATIONS
        val fixedHeader = offset == 1 && operation
        if (piecewise && (!operation || (input == null && fields.size == 2 && fields.all(columnExists)))) {
            readGraph(fields, columnExists, number)
            return
        }
        if (type == null || fields.size > 1 || fixedHeader) {
            finishConstraint()
            if (fields[0].equals("PWL", ignoreCase = true)) {
                if (fields.size > 2) mpsError("unexpected GENCONS fields for 'PWL'")
                piecewise = true
            } else {
                type = readType(fields)
            }
            return
        }
        val value = fields.single()
        if (result == null) {
            if (!columnExists(value)) mpsError("GENCONS references unknown result column '$value'")
            result = value
        } else {
            arguments += if (columnExists(value)) MipGeneralArgument.Column(value)
            else MipGeneralArgument.Constant(number(value))
        }
    }

    private fun readGraph(fields: List<String>, columnExists: (String) -> Boolean, number: (String) -> BigFraction) {
        if (fields.size != 2) mpsError("GENCONS PWL rows require two fields")
        val (first, second) = fields
        if (input == null) {
            if (!columnExists(first) || !columnExists(second)) mpsError("GENCONS PWL refers to an unknown column")
            input = first
            result = second
        } else {
            points += number(first) to number(second)
        }
    }

    private fun readType(fields: List<String>): MipGeneralType {
        val operation = fields[0].uppercase()
        if (operation == "NORM") {
            if (fields.size !in 2..3) mpsError("NORM requires an order and an optional constraint name")
            return when (fields[1].uppercase()) {
                "1" -> MipGeneralType.ONE_NORM
                "INF" -> MipGeneralType.INFINITY_NORM
                else -> mpsError("supported norm orders are 1 and INF")
            }
        }
        if (fields.size > 2) mpsError("unexpected GENCONS fields for '$operation'")
        return MipGeneralType.entries.firstOrNull {
            it.name == operation && it != MipGeneralType.INFINITY_NORM && it != MipGeneralType.ONE_NORM
        }
            ?: mpsError("unsupported GENCONS type '$operation'")
    }

    fun finishConstraint() {
        if (piecewise) {
            val x = input ?: mpsError("GENCONS is missing the PWL input column")
            val y = result ?: mpsError("GENCONS is missing the PWL result column")
            constraints += MipPiecewiseLinear(x, y, points, ::mpsError)
            piecewise = false
            input = null
            points.clear()
        } else if (type != null) {
            val operation = requireNotNull(type)
            val output = result ?: mpsError("GENCONS is missing the result column for $operation")
            constraints += MipGeneralConstraint(operation, output, arguments, ::mpsError)
            type = null
            arguments.clear()
        }
        result = null
    }

    fun finish(): List<MipGeneralRelation> {
        finishConstraint()
        return constraints.toList()
    }
}

private val OPERATIONS = setOf("MIN", "MAX", "ABS", "AND", "OR", "NORM", "PWL", "POLY", "POW", "EXP", "EXPA",
    "LOG", "LOGA", "LOGISTIC", "SIN", "COS", "TAN", "NL")
