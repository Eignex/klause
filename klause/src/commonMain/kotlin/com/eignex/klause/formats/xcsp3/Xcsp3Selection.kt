package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.newIntSelection
import com.eignex.klause.lowering.trueLit
import com.eignex.util.collections.LongArrayList

internal data class ElementSelectionKey(
    val idx: Int,
    val arrIsVars: Boolean,
    val indexOffset: Int,
    val arr: List<Long>,
)

// Covers 2D matrices up to 64x64 with STR2 GAC propagation (and up to MAX_TABLE_TUPLES = 1024 with exact LP hull)
// while larger matrices fall back to the linear flat-index Element decomposition without refusing the model.
private const val CONSTANT_MATRIX_TABLE_LIMIT: Long = 4096L

internal fun Compiler.Builder.selectionTerm(condition: Int, whenTrue: Int, whenFalse: Int): IntComb {
    val index = litTo01(condition)
    val domain = IntDomain(minOf(domains[whenTrue].min, domains[whenFalse].min),
        maxOf(domains[whenTrue].max, domains[whenFalse].max))
    val result = problemBuilder.newIntSelection(index, longArrayOf(whenFalse.toLong(), whenTrue.toLong()), domain)
    definedVars.add(result)
    return IntComb.Narrow(LinComb(mapOf(result to 1L), 0L))
}

internal fun selectionOffset(element: XmlElement): Int =
    axisOffset(element, element.child("list"), "startIndex")

internal fun matrixAxisOffsets(element: XmlElement, matrix: XmlElement): Pair<Int, Int> {
    if (element.attr("startIndex").isNotBlank() || matrix.attr("startIndex").isNotBlank()) {
        throw UnsupportedXcsp3Exception("selection: matrix element does not support startIndex")
    }
    return axisOffset(element, matrix, "startRowIndex") to axisOffset(element, matrix, "startColIndex")
}

private fun axisOffset(element: XmlElement, child: XmlElement?, attribute: String): Int {
    val standard = parseAxisOffset(child?.attr(attribute), attribute)
    val legacy = parseAxisOffset(element.attr(attribute), attribute)
    if (standard != null && legacy != null && standard != legacy) {
        throw UnsupportedXcsp3Exception("selection: conflicting $attribute attributes")
    }
    return standard ?: legacy ?: 0
}

private fun parseAxisOffset(raw: String?, attribute: String): Int? {
    val text = raw.orEmpty().trim()
    if (text.isEmpty()) return null
    return text.toIntOrNull() ?: throw UnsupportedXcsp3Exception("selection: invalid $attribute")
}

internal fun requireAnySelectionRank(element: XmlElement) {
    val rank = element.child("index")?.attr("rank").orEmpty()
    if (rank.isNotBlank() && rank != "any") throw UnsupportedXcsp3Exception("selection: unsupported rank '$rank'")
}

internal fun Compiler.Builder.elementConstantMatrix(
    rows: List<IntArray>,
    row: Int,
    column: Int,
    result: Int,
    rowOffset: Int,
    columnOffset: Int,
) {
    val cells = rows.sumOf { it.size.toLong() }
    require(cells <= Int.MAX_VALUE) { "element: matrix is too large" }
    if (cells == 0L) {
        factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        return
    }
    if (cells <= CONSTANT_MATRIX_TABLE_LIMIT && row != column && row != result && column != result) {
        val rowDom = domains[row]
        val colDom = domains[column]
        val resDom = domains[result]
        val tuples = LongArrayList()
        for (r in rows.indices) {
            val rowVal = rowOffset.toLong() + r
            if (rowVal !in rowDom) continue
            val entries = rows[r]
            for (c in entries.indices) {
                val colVal = columnOffset.toLong() + c
                if (colVal !in colDom) continue
                val resVal = entries[c].toLong()
                if (resVal !in resDom) continue
                tuples.add(rowVal)
                tuples.add(colVal)
                tuples.add(resVal)
            }
        }
        definedVars.add(result)
        if (tuples.isEmpty()) {
            factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        } else {
            factors.add(Table(intArrayOf(row, column, result), tuples.toLongArray()))
        }
        return
    }
    var offset = 0L
    val starts = LongArray(rows.size) { position -> offset.also { offset += rows[position].size } }
    val lengths = LongArray(rows.size) { rows[it].size.toLong() }
    val start = newAuxVar(starts.min(), starts.max())
    val length = newAuxVar(lengths.min(), lengths.max())
    val index = newAuxVar(0, cells - 1)
    definedVars.add(start)
    definedVars.add(length)
    definedVars.add(index)
    definedVars.add(result)
    factors.add(Element(row, start, starts, arrIsVars = false, indexOffset = rowOffset))
    factors.add(Element(row, length, lengths, arrIsVars = false, indexOffset = rowOffset))
    factors.add(Linear(longArrayOf(1), intArrayOf(column), LinearOp.GE, columnOffset.toLong()))
    factors.add(Linear(longArrayOf(1, -1), intArrayOf(column, length), LinearOp.LE, columnOffset.toLong() - 1))
    factors.add(Linear(longArrayOf(1, 1, -1), intArrayOf(start, column, index), LinearOp.EQ,
        columnOffset.toLong()))
    factors.add(Element(index, result, rows.flatMap { it.map(Int::toLong) }.toLongArray(),
        arrIsVars = false, indexOffset = 0))
}
