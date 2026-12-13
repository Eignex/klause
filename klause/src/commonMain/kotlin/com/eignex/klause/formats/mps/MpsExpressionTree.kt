package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionData
import com.eignex.klause.formats.MipExpressionOpcode
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.mipExpressionOpcode
import com.eignex.util.numbers.BigFraction

internal fun MipExpressionTree.Capture.readMpsExpressionNode(
    fields: List<String>,
    columnExists: (String) -> Boolean,
    number: (String) -> BigFraction,
) {
    if (fields.size != 3) mpsError("nonlinear expression node requires an opcode, data and parent")
    val (name, value, parentField) = fields
    val opcode = mipExpressionOpcode(name, ::mpsError)
    val data = when (opcode) {
        MipExpressionOpcode.CONSTANT -> MipExpressionData.Constant(number(value))
        MipExpressionOpcode.VARIABLE -> {
            if (!columnExists(value)) mpsError("nonlinear expression references unknown column '$value'")
            MipExpressionData.Variable(value)
        }
        else -> {
            if (value.toIntOrNull() != -1) mpsError("nonlinear expression opcode ${opcode.name} requires -1 data")
            MipExpressionData.None
        }
    }
    val parent = parentField.toIntOrNull() ?: mpsError("invalid nonlinear expression parent '$parentField'")
    add(opcode, data, parent, ::mpsError)
}
