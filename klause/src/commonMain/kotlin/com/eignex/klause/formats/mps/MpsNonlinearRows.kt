package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionData
import com.eignex.klause.formats.MipExpressionOpcode
import com.eignex.klause.formats.MipExpressionRow
import com.eignex.klause.formats.MipExpressionTree
import com.eignex.klause.formats.mipExpressionOpcode
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.util.numbers.BigFraction

internal class MpsNonlinearRows(
    private val columnExists: (String) -> Boolean,
    private val number: (String) -> BigFraction,
) {
    private class Row(val name: String, val relation: PolynomialRelation, val bound: SemanticRational) {
        val tree = MipExpressionTree.Capture()
    }

    private class Record(val fields: List<String>) {
        val relation = when (fields.getOrNull(1)?.uppercase()) {
            "L" -> PolynomialRelation.LE
            "E" -> PolynomialRelation.EQ
            "G" -> PolynomialRelation.GE
            else -> null
        }
    }

    private val rows = ArrayList<MipExpressionRow>()
    private val names = HashSet<String>()
    private var current: Row? = null
    private val pending = ArrayDeque<Record>()

    fun add(fields: List<String>) {
        val record = Record(fields)
        pending.addLast(record)
        if (pending.size <= 2 || record.relation == null || !record.isRoot()) readAvailable(atEnd = false)
    }

    fun finish(): List<MipExpressionRow> {
        readAvailable(atEnd = true)
        closeRow()
        return rows.toList()
    }

    private fun readAvailable(atEnd: Boolean) {
        while (pending.isNotEmpty()) {
            val record = pending.first()
            val fields = record.fields
            val relation = record.relation
            val startsRow = relation != null && (resolveHeader(record, atEnd) ?: return)
            pending.removeFirst()
            if (startsRow) {
                if (fields.size != 3) mpsError("NLCONS row requires a name, sense and right-hand side")
                closeRow()
                val (name, _, rhs) = fields
                if (!names.add(name)) mpsError("duplicate nonlinear row '$name'")
                current = Row(name, checkNotNull(relation), SemanticRational.fromFraction(number(rhs)))
            } else {
                val active = current ?: mpsError("NLCONS row requires a name, sense and right-hand side")
                active.tree.readMpsExpressionNode(fields, columnExists, number)
            }
        }
    }

    private fun resolveHeader(record: Record, atEnd: Boolean): Boolean? {
        val tree = current?.tree ?: return true
        val fields = record.fields
        if (fields.size != 3 || !fields[0].equals("VARIABLE", ignoreCase = true) ||
            !columnExists(fields[1])
        ) return true
        val parent = fields[2].toIntOrNull() ?: return true
        if (!tree.acceptsParent(parent)) return true
        if (!tree.isComplete()) return false
        // A VARIABLE root has no children, so records that can serve both roles alternate header and root.
        var needsRoot = true
        for (index in 1 until pending.size) {
            val next = pending[index]
            if (!next.isRoot()) return !needsRoot && next.relation != null
            if (next.relation == null) return needsRoot
            needsRoot = !needsRoot
        }
        return if (atEnd) !needsRoot else null
    }

    private fun Record.isRoot(): Boolean {
        if (fields.size != 3 || fields[2].toIntOrNull() != -1) return false
        return when (MipExpressionOpcode.entries.firstOrNull { it.name.equals(fields[0], ignoreCase = true) }) {
            MipExpressionOpcode.CONSTANT -> relation == null
            MipExpressionOpcode.VARIABLE -> columnExists(fields[1])
            null -> false
            else -> fields[1].toIntOrNull() == -1
        }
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
