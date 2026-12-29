package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.scanLong

// A tuple column may be a value, a `*` wildcard, or a `lo..hi` range. Positive and negative tables retain
// short-tuple bounds directly so parsing stays linear in the written tuples rather than the Cartesian product.

internal fun Compiler.Builder.extension(e: XmlElement) {
    val vars = listVars(e)
    // Untrimmed: the support template cache keys on the String object a group's rows share.
    val supports = e.child("supports")?.textContent
    val conflicts = e.child("conflicts")?.textContent
    when {
        supports != null && supports.isBlank() -> postFalse()

        conflicts != null && conflicts.isBlank() -> Unit

        supports != null -> postSupportTable(vars, supports)

        conflicts != null -> postConflicts(vars, conflicts)

        else -> throw UnsupportedXcsp3Exception("extension without supports or conflicts")
    }
}

// Shared across a group's rows. [hi] is null for a fully ground table; [matchesAll] flags a fully unbounded row, which
// matches every assignment: a support table then always holds and a conflict table never does.
internal class RowTemplate(val matchesAll: Boolean, val tuples: LongArray, val hi: LongArray?)

internal fun Compiler.Builder.postConflicts(vars: IntArray, text: String) {
    val arity = vars.size
    val tpl = rowTemplates.get(text) { buildRowTemplate(arity, text) }
    if (tpl.matchesAll) {
        postFalse()
        return
    }
    if (tpl.tuples.isEmpty()) return
    factors.add(ConflictTable(xs = vars, tuples = tpl.tuples, hi = tpl.hi))
}

internal fun Compiler.Builder.postSupportTable(vars: IntArray, text: String) {
    val arity = vars.size
    val tpl = rowTemplates.get(text) { buildRowTemplate(arity, text) }
    if (tpl.matchesAll) return
    factors.add(Table(xs = vars, tuples = tpl.tuples, hi = tpl.hi))
}

private fun Compiler.Builder.buildRowTemplate(arity: Int, text: String): RowTemplate {
    val rows = parseShortRows(text, arity)
    val n = rows.lo.size / arity
    for (r in 0 until n) {
        var allFree = true
        for (c in 0 until arity) {
            if (!(rows.lo[r * arity + c] == Long.MIN_VALUE && rows.hi[r * arity + c] == Long.MAX_VALUE)) {
                allFree = false
                break
            }
        }
        if (allFree) return RowTemplate(matchesAll = true, tuples = LongArray(0), hi = null)
    }
    return RowTemplate(matchesAll = false, tuples = rows.lo, hi = if (rows.short) rows.hi else null)
}

// Row-major inclusive cell bounds. A ground table carries no second array, since a multi-MB table would otherwise
// pay a full duplicate; [hi] is then [lo]. Both arrays are read-only.
internal class ShortRows(val lo: LongArray, private val intervals: LongArray?) {
    val hi: LongArray get() = intervals ?: lo

    val short: Boolean get() = intervals != null
}

// Unary tables may use the bare-value form (`0 1 2`, no parentheses).
internal fun Compiler.Builder.parseShortRows(text: String, arity: Int): ShortRows {
    val bare = arity == 1 && '(' !in text
    // Size the cell arrays exactly to avoid transient copies from growable lists. Materialize `hi` only
    // after an interval cell appears, back-filling the points already read.
    val cells = if (bare) countBareCells(text) else countTuples(text) * arity
    val lo = LongArray(cells)
    var intervals: LongArray? = null
    var k = 0

    fun put(cellLo: Long, cellHi: Long) {
        require(cellLo <= cellHi) { "invalid table interval $cellLo..$cellHi" }
        lo[k] = cellLo
        if (cellHi != cellLo) {
            val hi = intervals ?: LongArray(cells).also { fresh ->
                lo.copyInto(fresh, 0, 0, k) // every earlier cell was a point, so its hi equals its lo
                intervals = fresh
            }
            hi[k] = cellHi
        } else {
            intervals?.set(k, cellHi)
        }
        k++
    }

    // A cell is read from the source in place (no substring per field): a `*` wildcard, a `lo..hi`
    // interval, or a point value. Parsing dominates ingestion of a multi-MB table, so it allocates no
    // MatchResult per tuple nor String per field.
    fun addCell(from: Int, to: Int) {
        if (k >= lo.size) throw UnsupportedXcsp3Exception("tuple exceeds arity $arity")
        var a = from
        var b = to
        while (a < b && text[a].isWhitespace()) a++
        while (b > a && text[b - 1].isWhitespace()) b--
        if (b - a == 1 && text[a] == '*') {
            put(Long.MIN_VALUE, Long.MAX_VALUE)
            return
        }
        // One pass over a point cell, the bulk of a numeric table. An interval continues with `..` after its low end.
        var p = b
        val first = scanLong(
            a, b, charAt = { text[it] }, stoppedAt = { p = it }, invalid = { invalidTableInteger(text, a, b) },
        )
        if (p == b) {
            put(first, first)
        } else {
            require(p + 1 < b && text[p] == '.' && text[p + 1] == '.') { "non-digit '${text[p]}' in table tuple" }
            put(first, parseLongIn(text, p + 2, b))
        }
    }

    val n = text.length
    if (bare) {
        var i = 0
        while (i < n) {
            while (i < n && text[i].isWhitespace()) i++
            if (i >= n) break
            val start = i
            while (i < n && !text[i].isWhitespace()) i++
            addCell(start, i)
        }
    } else {
        var i = 0
        while (true) {
            while (i < n && text[i] != '(') i++
            if (i >= n) break
            i++
            var cellStart = i
            var cells = 0
            while (i < n && text[i] != ')') {
                if (text[i] == ',') {
                    addCell(cellStart, i)
                    cells++
                    cellStart = i + 1
                }
                i++
            }
            addCell(cellStart, i)
            cells++
            if (cells != arity) throw UnsupportedXcsp3Exception("tuple arity $cells != $arity")
            if (i < n) i++ // past ')'
        }
    }
    // A malformed table can produce fewer cells than the count promised; trim rather than leave zeros.
    return if (k == cells) ShortRows(lo, intervals) else ShortRows(lo.copyOf(k), intervals?.copyOf(k))
}

private fun countTuples(text: String): Int {
    var count = 0
    for (c in text) if (c == '(') count++
    return count
}

private fun countBareCells(text: String): Int {
    var count = 0
    var inToken = false
    for (c in text) {
        val space = c.isWhitespace()
        if (!space && !inToken) count++
        inToken = !space
    }
    return count
}

internal fun parseLongIn(text: String, from: Int, to: Int): Long = scanLong(
    from, to, charAt = { text[it] },
    stoppedAt = { if (it != to) invalidTableInteger(text, from, to) },
    invalid = { invalidTableInteger(text, from, to) },
)

private fun invalidTableInteger(text: String, from: Int, to: Int): Nothing =
    throw IllegalArgumentException("not a 64-bit integer in a tuple: '${text.substring(from, to)}'")

internal inline fun forEachTuple(text: String, cell: (String) -> Unit, endRow: () -> Unit) {
    val n = text.length
    var i = 0
    while (true) {
        while (i < n && text[i] != '(') i++
        if (i >= n) break
        i++
        var start = i
        while (i < n && text[i] != ')') {
            if (text[i] == ',') {
                cell(text.substring(start, i).trim())
                start = i + 1
            }
            i++
        }
        cell(text.substring(start, i).trim())
        if (i < n) i++ // past ')'
        endRow()
    }
}
