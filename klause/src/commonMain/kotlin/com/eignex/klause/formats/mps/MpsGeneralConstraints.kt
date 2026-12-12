package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipGeneralArgument
import com.eignex.klause.formats.MipGeneralConstraint
import com.eignex.klause.formats.MipGeneralType
import com.eignex.util.numbers.BigFraction

internal class MpsGeneralConstraints {
    private val constraints = ArrayList<MipGeneralConstraint>()
    private var type: MipGeneralType? = null
    private var result: String? = null
    private val arguments = ArrayList<MipGeneralArgument>()

    fun read(fields: List<String>, offset: Int, columnExists: (String) -> Boolean, number: (String) -> BigFraction) {
        val knownOperation = fields[0].uppercase() in OPERATIONS
        if (type == null || fields.size > 1 || (offset == 1 && knownOperation)) {
            finishConstraint()
            type = readType(fields)
            return
        }
        val value = fields.single()
        if (type == null) mpsError("GENCONS is missing a constraint header before '$value'")
        if (result == null) {
            if (!columnExists(value)) mpsError("GENCONS references unknown result column '$value'")
            result = value
        } else {
            arguments += if (columnExists(value)) MipGeneralArgument.Column(value)
            else MipGeneralArgument.Constant(number(value))
        }
    }

    private fun readType(fields: List<String>): MipGeneralType {
        val operation = fields[0].uppercase()
        if (operation == "NORM") {
            if (fields.size !in 2..3 || !fields[1].equals("INF", ignoreCase = true)) {
                mpsError("only the infinity norm is supported")
            }
            return MipGeneralType.INFINITY_NORM
        }
        if (fields.size > 2) mpsError("unexpected GENCONS fields for '$operation'")
        return MipGeneralType.entries.firstOrNull { it.name == operation && it != MipGeneralType.INFINITY_NORM }
            ?: mpsError("unsupported GENCONS type '$operation'")
    }

    fun finishConstraint() {
        val operation = type ?: return
        val output = result ?: mpsError("GENCONS is missing the result column for $operation")
        constraints += MipGeneralConstraint(operation, output, arguments, ::mpsError)
        type = null
        result = null
        arguments.clear()
    }

    fun finish(): List<MipGeneralConstraint> {
        finishConstraint()
        return constraints.toList()
    }
}

private val OPERATIONS = setOf("MIN", "MAX", "ABS", "AND", "OR", "NORM", "PWL", "POLY", "POW", "EXP", "EXPA",
    "LOG", "LOGA", "LOGISTIC", "SIN", "COS", "TAN", "NL")
