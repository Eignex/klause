package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionData
import com.eignex.klause.formats.MipExpressionOpcode
import com.eignex.klause.formats.MipExpressionRow
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.mipExpressionOpcode
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.util.numbers.BigFraction

internal class MpsNonlinearRows {
    private class Row(val name: String, val relation: PolynomialRelation, val bound: SemanticRational) {
        val tree = MipExpressionTree.Capture()
    }

    private val rows = ArrayList<MipExpressionRow>()
    private val names = HashSet<String>()
    private var current: Row? = null

    fun read(
        fields: List<String>,
        offset: Int,
        columnExists: (String) -> Boolean,
        number: (String) -> BigFraction,
    ) {
        val active = current
        val relation = when (fields.getOrNull(1)?.uppercase()) {
            "L" -> PolynomialRelation.LE
            "E" -> PolynomialRelation.EQ
            "G" -> PolynomialRelation.GE
            else -> null
        }
        val opcode = MipExpressionOpcode.entries.any { it.name.equals(fields[0], ignoreCase = true) }
        // Fixed-format node records can reference columns named L, E or G.
        if (relation != null && (active == null || offset == 1 || !opcode)) {
            if (fields.size != 3) mpsError("NLCONS row requires a name, sense and right-hand side")
            closeRow()
            val (name, _, rhs) = fields
            if (!names.add(name)) mpsError("duplicate nonlinear row '$name'")
            current = Row(name, relation, SemanticRational.fromFraction(number(rhs)))
        } else {
            if (active == null) mpsError("NLCONS row requires a name, sense and right-hand side")
            active.tree.readMpsExpressionNode(fields, columnExists, number)
        }
    }

    fun finish(): List<MipExpressionRow> {
        closeRow()
        return rows.toList()
    }

    private fun closeRow() {
        val row = current ?: return
        rows += MipExpressionRow(row.name, row.tree.finish(::mpsError), row.relation, row.bound)
        current = null
    }
}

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
