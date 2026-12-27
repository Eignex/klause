package com.eignex.klause.formats.xcsp3

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.factor.global.BinPacking
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Element
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.namedComparison
import com.eignex.klause.lowering.postValuePrecedence
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.trueLit
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableLongIntMap

internal fun Compiler.Builder.count(e: XmlElement) {
    val vars = listVars(e)
    val values = parseInts(e.child("values")?.textContent)
        ?: throw UnsupportedXcsp3Exception("count: only constant <values> supported")
    if (values.size != 1) throw UnsupportedXcsp3Exception("count: only a single value supported")
    val condition = requireNotNull(e.child("condition")).textContent.trim()
    val target = equalityTarget(condition)?.takeIf { it !in vars }
    val cnt = target ?: newAuxVar(0L, vars.size.toLong())
    val channels = IntArray(vars.size) { i ->
        val x = vars[i]
        val domain = domains[x]
        if (values[0] == 1 && domain.min >= 0L && domain.max <= 1L) x else eqValue01(x, values[0].toLong())
    }
    val sumCoeffs = IntArray(channels.size + 1) { if (it < channels.size) 1 else -1 }
    val sumVars = IntArray(channels.size + 1) { if (it < channels.size) channels[it] else cnt }
    factors.add(Linear(sumCoeffs, sumVars, LinearOp.EQ, 0))
    definedVars.add(cnt)
    defineLinear(cnt, sumCoeffs.widenToLong(), sumVars, 0L)
    if (target == null) postCondition(intArrayOf(1), intArrayOf(cnt), condition)
}

internal fun Compiler.Builder.element(e: XmlElement) {
    e.child("matrix")?.let { return elementMatrix(e, it) }
    val offset = selectionOffset(e)
    requireAnySelectionRank(e)
    // An all-constant `<list>` becomes a constant-array Element with incremental support counts; fixed variables
    // would take the variable-array path, which is quadratic when the result domain is wide.
    val listText = requireNotNull(e.child("list")).textContent
    val constArr = parseInts(listText)?.widenToLong()
    val vars = if (constArr == null) refList(listText) else null
    val arr = constArr ?: requireNotNull(vars).widenToLong()
    val indexEl = e.child("index")
    val condEl = e.child("condition")
    val valueText = if (condEl == null) {
        e.child("value")?.textContent?.trim()
            ?: throw UnsupportedXcsp3Exception("element: missing <value> or <condition>")
    } else {
        null
    }
    if (arr.isEmpty()) {
        indexEl?.let { singleTermVar(it.textContent) }
        valueText?.let { singleTermVar(it) }
        factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        return
    }
    // Omitting `<index>` makes the position existential (XCSP3 element membership).
    val idx = if (indexEl != null) singleTermVar(indexEl.textContent) else newAuxVar(0L, (arr.size - 1).toLong())
    val effectiveOffset = if (indexEl != null) offset else 0
    val selectionKey = indexEl?.let { ElementSelectionKey(idx, constArr == null, effectiveOffset, arr.toList()) }
    if (condEl != null) {
        val selected = selectElementConditionVar(idx, effectiveOffset, constArr, vars, arr, selectionKey)
        postCondition(intArrayOf(1), intArrayOf(selected), condEl.textContent.trim())
    } else {
        val result = singleTermVar(requireNotNull(valueText))
        postElementValue(idx, effectiveOffset, arr, constArr == null, result, selectionKey)
    }
}

private fun Compiler.Builder.postElementValue(
    idx: Int,
    offset: Int,
    arr: LongArray,
    arrIsVars: Boolean,
    result: Int,
    selectionKey: ElementSelectionKey?,
) {
    if (selectionKey != null) {
        val existing = elementSelections[selectionKey]
        if (existing != null) {
            if (existing != result) {
                factors.add(Linear(intArrayOf(1, -1), intArrayOf(result, existing), LinearOp.EQ, 0))
            }
            return
        }
        definedVars.add(result)
        elementSelections[selectionKey] = result
    }
    factors.add(Element(idx = idx, result = result, arr = arr, arrIsVars = arrIsVars, indexOffset = offset))
}

private fun Compiler.Builder.selectElementConditionVar(
    idx: Int,
    offset: Int,
    constArr: LongArray?,
    vars: IntArray?,
    arr: LongArray,
    selectionKey: ElementSelectionKey?,
): Int {
    val create = {
        val lo: Long
        val hi: Long
        if (constArr != null) {
            lo = constArr.min()
            hi = constArr.max()
        } else {
            val v = requireNotNull(vars)
            lo = domainMin(v)
            hi = domainMin(v) + domainSpan(v) - 1
        }
        val fresh = newAuxVar(lo, hi)
        definedVars.add(fresh)
        factors.add(
            Element(idx = idx, result = fresh, arr = arr, arrIsVars = constArr == null, indexOffset = offset),
        )
        fresh
    }
    return if (selectionKey != null) elementSelections.getOrPut(selectionKey, create) else create()
}

private data class MatrixIndex(val row: Int, val col: Int, val rowOffset: Int, val colOffset: Int)

private fun Compiler.Builder.matrixIndexVars(indexEl: XmlElement): Pair<Int, Int> {
    val idxTokens = indexEl.textContent.splitWhitespace()
    if (idxTokens.size != 2) throw UnsupportedXcsp3Exception("element: matrix needs a 2-D <index>")
    return singleTermVar(idxTokens[0]) to singleTermVar(idxTokens[1])
}

internal fun Compiler.Builder.elementMatrix(e: XmlElement, matrix: XmlElement) {
    requireAnySelectionRank(e)
    val (rowOffset, colOffset) = matrixAxisOffsets(e, matrix)
    val indexEl = e.child("index")
    val v = singleTermVar(requireNotNull(e.child("value")).textContent)
    val explicitIndex = indexEl != null

    val constRows = constMatrixRows(matrix.textContent)
    if (constRows != null) {
        if (constRows.isEmpty()) throw UnsupportedXcsp3Exception("element: empty <matrix>")
        val index = if (indexEl != null) {
            val (i, j) = matrixIndexVars(indexEl)
            MatrixIndex(i, j, rowOffset, colOffset)
        } else {
            val maxCols = constRows.maxOf { it.size }
            if (maxCols == 0) {
                factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
                return
            }
            MatrixIndex(newAuxVar(0L, (constRows.size - 1).toLong()), newAuxVar(0L, (maxCols - 1).toLong()), 0, 0)
        }
        elementConstantMatrix(constRows, index.row, index.col, v, index.rowOffset, index.colOffset)
        if (explicitIndex && constRows.any { it.isNotEmpty() }) definedVars.add(v)
        return
    }
    val rows = matrixRows(matrix.textContent)
    if (rows.isEmpty()) throw UnsupportedXcsp3Exception("element: empty <matrix>")
    val index = if (indexEl != null) {
        val (i, j) = matrixIndexVars(indexEl)
        MatrixIndex(i, j, rowOffset, colOffset)
    } else {
        val nCols = rows[0].size
        require(nCols > 0 && rows.all { it.size == nCols }) { "element: empty or ragged <matrix>" }
        MatrixIndex(newAuxVar(0L, (rows.size - 1).toLong()), newAuxVar(0L, (nCols - 1).toLong()), 0, 0)
    }
    elementVarMatrix(rows, index.row, index.col, v, index.rowOffset, index.colOffset)
    if (explicitIndex) definedVars.add(v)
}

// Null for an array reference or a matrix with variable entries.
internal fun Compiler.Builder.constMatrixRows(text: String): List<IntArray>? {
    if ('(' !in text) return null
    return tupleRows(text) { it.toIntOrNull() ?: return null }
}

// Separate axis bounds prevent an out-of-range column from aliasing a valid flattened cell.
internal fun Compiler.Builder.elementVarMatrix(
    rows: List<IntArray>,
    i: Int,
    j: Int,
    v: Int,
    rowOff: Int,
    colOff: Int,
) {
    val nCols = rows[0].size
    require(nCols > 0 && rows.all { it.size == nCols }) { "element: empty or ragged <matrix>" }
    val cells = rows.size.toLong() * nCols
    require(cells <= Int.MAX_VALUE) { "element: matrix is too large" }
    if (domains[i].min < rowOff) factors.add(Linear(longArrayOf(1L), intArrayOf(i), LinearOp.GE, rowOff.toLong()))
    if (domains[i].max > rowOff.toLong() + rows.size - 1L) {
        factors.add(Linear(longArrayOf(1L), intArrayOf(i), LinearOp.LE, rowOff.toLong() + rows.size - 1L))
    }
    if (domains[j].min < colOff) factors.add(Linear(longArrayOf(1L), intArrayOf(j), LinearOp.GE, colOff.toLong()))
    if (domains[j].max > colOff.toLong() + nCols - 1L) {
        factors.add(Linear(longArrayOf(1L), intArrayOf(j), LinearOp.LE, colOff.toLong() + nCols - 1L))
    }
    val index = newAuxVar(0L, cells - 1L)
    definedVars.add(index)
    factors.add(
        Linear(
            longArrayOf(nCols.toLong(), 1L, -1L), intArrayOf(i, j, index),
            LinearOp.EQ, nCols.toLong() * rowOff + colOff,
        ),
    )
    factors.add(
        Element(
            idx = index, result = v,
            arr = LongArray(cells.toInt()) { rows[it / nCols][it % nCols].toLong() },
            arrIsVars = true, indexOffset = 0,
        ),
    )
}

internal fun Compiler.Builder.channel(e: XmlElement) {
    val lists = e.children.filter { it.tag == "list" }
    val valueEl = e.child("value")
    if (valueEl != null) {
        require(lists.size == 1) { "channel: <value> needs exactly one <list>" }
        val start = selectionOffset(e)
        return channelValue(refList(lists[0].textContent), singleTermVar(valueEl.textContent), start)
    }
    when {
        lists.isEmpty() && e.children.isEmpty() && e.textContent.isNotBlank() -> {
            val f = refList(e.textContent)
            val start = selectionOffset(e)
            factors.add(Inverse(f = f, g = f, fOffset = start, gOffset = start))
        }

        lists.size == 1 -> {
            val f = refList(lists[0].textContent)
            val start = selectionOffset(e)
            factors.add(Inverse(f = f, g = f, fOffset = start, gOffset = start))
        }

        lists.size == 2 -> {
            val f = refList(lists[0].textContent)
            val g = refList(lists[1].textContent)
            val fStart = lists[0].attr("startIndex").ifBlank { "0" }.toInt()
            val gStart = lists[1].attr("startIndex").ifBlank { "0" }.toInt()
            // Equal lengths are a bijection (Semantics 31); with |X| < |Y| it is a one-way implication (Semantics 32).
            when {
                f.size == g.size -> factors.add(Inverse(f = f, g = g, fOffset = fStart, gOffset = gStart))
                f.size < g.size -> channelPartial(f, g, fStart, gStart)
                else -> throw UnsupportedXcsp3Exception("channel: first list longer violates |X|<|Y|")
            }
        }

        else -> throw UnsupportedXcsp3Exception("channel: only 1- or 2-list forms supported")
    }
}

// XCSP3 Semantics 33: each `xs[i]` is 0/1, with `xs[i] = 1 ⇔ v = i + start` and `v ∈ start..start + |xs| - 1`.
internal fun Compiler.Builder.channelValue(xs: IntArray, v: Int, start: Int) {
    if (xs.isEmpty()) {
        factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        return
    }
    val lo = start.toLong()
    val hi = lo + xs.size - 1L
    if (domains[v].min < lo) factors.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.GE, lo))
    if (domains[v].max > hi) factors.add(Linear(longArrayOf(1L), intArrayOf(v), LinearOp.LE, hi))
    for (i in xs.indices) {
        val dom = domains[xs[i]]
        if (dom.min < 0L) factors.add(Linear(longArrayOf(1L), intArrayOf(xs[i]), LinearOp.GE, 0L))
        if (dom.max > 1L) factors.add(Linear(longArrayOf(1L), intArrayOf(xs[i]), LinearOp.LE, 1L))
        val selected = reifyLinear(longArrayOf(1L), intArrayOf(v), LinearOp.EQ, i.toLong() + start)
        val one = reifyLinear(intArrayOf(1), intArrayOf(xs[i]), LinearOp.EQ, 1)
        factors.add(Clause(intArrayOf(Lit.negate(selected), one)))
        factors.add(Clause(intArrayOf(selected, Lit.negate(one))))
    }
    factors.add(Linear(IntArray(xs.size) { 1 }, xs, LinearOp.EQ, 1))
}

// XCSP3 Semantics 32: `∀i: x[i] ∈ yStart..yStart + |Y| - 1 ∧ y[x[i] - yStart] = i + xStart`;
// a `y[j]` whose `j` no `x[i]` takes is unconstrained.
internal fun Compiler.Builder.channelPartial(x: IntArray, y: IntArray, xStart: Int, yStart: Int) {
    val cells = y.widenToLong()
    for (i in x.indices) {
        factors.add(
            Element(
                idx = x[i],
                result = constVar(i.toLong() + xStart),
                arr = cells,
                arrIsVars = true,
                indexOffset = yStart,
            ),
        )
    }
}

internal fun Compiler.Builder.cumulative(e: XmlElement) {
    val starts = refList(requireNotNull(e.child("origins")).textContent)
    val (durations, durationVars) = taskDims(requireNotNull(e.child("lengths")).textContent)
    val (resources, resourceVars) = taskDims(requireNotNull(e.child("heights")).textContent)
    require(durations.size == starts.size && resources.size == starts.size) {
        "cumulative: <origins>/<lengths>/<heights> length mismatch"
    }
    require(durations.all { it >= 0L }) { "cumulative: negative length" }
    require(resources.all { it >= 0L }) { "cumulative: negative height" }
    val condEl = e.child("condition")
        ?: throw UnsupportedXcsp3Exception("cumulative: unsupported form (no single <condition>)")
    val (op, cap, capVar) = sumCondition(condEl.textContent.trim())
    if (op != LinearOp.LE) {
        throw UnsupportedXcsp3Exception("cumulative: only (le, capacity) and (lt, capacity) conditions supported")
    }
    when {
        capVar == null && cap < 0L ->
            // Nonnegative heights keep usage >= 0 at every time point, so a negative upper bound is infeasible.
            factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))

        capVar != null && domains[capVar].max < -cap ->
            // Effective capacity `capVar + cap` must stay >= 0, so a capacity domain below `-cap` is infeasible.
            factors.add(Linear(longArrayOf(1L), intArrayOf(capVar), LinearOp.GE, -cap))

        else -> {
            val (effectiveCap, effectiveCapVar) = when {
                capVar == null -> cap to -1
                cap == 0L -> {
                    if (domains[capVar].min < 0L) {
                        factors.add(Linear(longArrayOf(1L), intArrayOf(capVar), LinearOp.GE, 0L))
                    }
                    domains[capVar].max to capVar
                }
                else -> {
                    val dom = domains[capVar]
                    val lo = if (dom.min > 0L) dom.min + cap else 0L
                    val hi = dom.max + cap
                    val adjusted = newAuxVar(lo, hi)
                    val coeffs = longArrayOf(1L, -1L)
                    val vars = intArrayOf(adjusted, capVar)
                    factors.add(Linear(coeffs, vars, LinearOp.EQ, cap))
                    defineLinear(adjusted, coeffs, vars, cap)
                    hi to adjusted
                }
            }
            factors.add(
                Cumulative(
                    starts = starts,
                    durations = durations,
                    resources = resources,
                    capacity = effectiveCap,
                    durationVars = durationVars,
                    resourceVars = resourceVars,
                    capacityVar = effectiveCapVar,
                ),
            )
        }
    }
    e.child("ends")?.let { endsEl ->
        val ends = refList(endsEl.textContent)
        require(ends.size == starts.size) { "cumulative: <ends>/<origins> length mismatch" }
        for (i in starts.indices) {
            if (durationVars.isEmpty()) {
                val vars = intArrayOf(starts[i], ends[i])
                factors.add(Linear(longArrayOf(1, -1), vars, LinearOp.EQ, -durations[i]))
            } else {
                val vars = intArrayOf(starts[i], durationVars[i], ends[i])
                factors.add(Linear(intArrayOf(1, 1, -1), vars, LinearOp.EQ, 0))
            }
        }
    }
}

// For variable entries the constant array holds each domain's upper bound, which sizes the horizon.
internal fun Compiler.Builder.taskDims(text: String): Pair<LongArray, IntArray> {
    parseInts(text)?.let { return it.widenToLong() to IntArray(0) }
    val vars = refList(text)
    return LongArray(vars.size) { domains[vars[it]].max } to vars
}

internal fun Compiler.Builder.circuit(e: XmlElement) {
    val offset = selectionOffset(e)
    val rawSucc = refList(listText(e))
    val sizeEl = e.child("size")
    // XCSP3 `circuit` (Semantics 46) requires a single cycle of size > 1.
    if (rawSucc.size < 2) {
        sizeEl?.let { singleTermVar(it.textContent.trim()) }
        factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        return
    }
    val succ = if (offset == 0) {
        rawSucc
    } else {
        IntArray(rawSucc.size) { i ->
            val shifted = newAuxVar(0L, (rawSucc.size - 1).toLong())
            val coeffs = longArrayOf(1L, -1L)
            val vars = intArrayOf(shifted, rawSucc[i])
            factors.add(Linear(coeffs, vars, LinearOp.EQ, -offset.toLong()))
            defineLinear(shifted, coeffs, vars, -offset.toLong())
            shifted
        }
    }
    // A subcircuit Circuit also admits the empty assignment, so at least one node must have succ(i) ≠ i
    // (which with the rejection of a lone included node gives size ≥ 2), even when `<size>` is supplied.
    factors.add(Circuit(succ = succ, subcircuit = true))
    val included = IntArray(succ.size) { reifyLinear(intArrayOf(1), intArrayOf(succ[it]), LinearOp.NE, it) }
    factors.add(Clause(included))
    if (sizeEl != null) {
        val sizeVar = singleTermVar(sizeEl.textContent.trim())
        factors.add(Linear(intArrayOf(1), intArrayOf(sizeVar), LinearOp.GE, 2))
        val chans = IntArray(included.size) { litTo01(included[it]) }
        val coeffs = IntArray(chans.size + 1) { if (it < chans.size) 1 else -1 }
        factors.add(Linear(coeffs, chans + sizeVar, LinearOp.EQ, 0))
    }
}

internal fun Compiler.Builder.lex(e: XmlElement) {
    val (strict, swap) = lexOp(e)
    val matrixEl = e.children.firstOrNull { it.tag == "matrix" }
    if (matrixEl != null) {
        // lex-matrix / lex2 (Semantics 99): both rows and columns are lexicographically ordered.
        val rows = matrixRows(matrixEl.textContent)
        if (rows.size < 2) throw UnsupportedXcsp3Exception("lex: matrix needs at least two rows")
        val width = rows[0].size
        require(rows.all { it.size == width }) { "lex: ragged <matrix>" }
        postLexChain(rows, strict, swap)
        val cols = List(width) { j -> IntArray(rows.size) { i -> rows[i][j] } }
        postLexChain(cols, strict, swap)
        return
    }
    val lists = e.children.filter { it.tag == "list" }.map { refList(it.textContent) }
    if (lists.size < 2) throw UnsupportedXcsp3Exception("lex: needs at least two lists")
    postLexChain(lists, strict, swap)
}

// `gt`/`ge` swap the pair so `a ⊙ b` becomes the equivalent `b </≤ a`.
internal fun Compiler.Builder.lexOp(e: XmlElement): Pair<Boolean, Boolean> {
    val opText = (e.child("operator")?.textContent?.trim() ?: e.attr("operator")).ifBlank { "lt" }
    return when (opText) {
        "lt" -> true to false
        "le" -> false to false
        "gt" -> true to true
        "ge" -> false to true
        else -> throw UnsupportedXcsp3Exception("lex operator '$opText'")
    }
}

internal fun Compiler.Builder.postLexChain(vectors: List<IntArray>, strict: Boolean, swap: Boolean) {
    for (i in 0 until vectors.size - 1) {
        val a = vectors[i]
        val b = vectors[i + 1]
        if (swap) factors.add(LexLess(b, a, strict)) else factors.add(LexLess(a, b, strict))
    }
}

// A 2-D array reference (`x[][]`, `g[1..8][8..15]`) is reshaped from its index axes and each cell is referenced
// by index, so no structure is recovered from generated names.
internal fun Compiler.Builder.matrixRows(text: String): List<IntArray> {
    val t = text.trim()
    if ('(' in t) return tupleRows(t) { singleTermVar(it) }
    val open = t.indexOf('[')
    require(open > 0) { "<matrix> '$t' is neither tuples nor an array reference" }
    val base = t.substring(0, open)
    val specs = ArrayList<String>()
    var i = open
    while (i < t.length && t[i] == '[') {
        val close = t.indexOf(']', i)
        require(close > i) { "<matrix> reference '$t' has an unclosed bracket" }
        specs.add(t.substring(i + 1, close).trim())
        i = close + 1
    }
    require(specs.size == 2 && t.substring(i).isBlank()) {
        "<matrix> reference '$t' must be a single 2-D array reference"
    }
    val shape = arrayShapes[base]
    val rowIdx = matrixAxis(base, specs[0], shape?.dims?.getOrNull(0), shape?.startIndex ?: 0)
    val colIdx = matrixAxis(base, specs[1], shape?.dims?.getOrNull(1), shape?.startIndex ?: 0)
    return rowIdx.map { r -> IntArray(colIdx.size) { j -> ref("$base[$r][${colIdx[j]}]") } }
}

private fun matrixAxis(base: String, spec: String, dimSize: Int?, startIndex: Int): IntArray = when {
    spec.isEmpty() -> {
        val n = dimSize ?: throw UnsupportedXcsp3Exception("<matrix>: array '$base' has no declared shape")
        IntArray(n) { startIndex + it }
    }

    ".." in spec -> {
        val separator = spec.indexOf("..")
        require(spec.indexOf("..", separator + 2) < 0) { "<matrix> index range '$spec'" }
        val from = spec.substring(0, separator).trim().toInt()
        val to = spec.substring(separator + 2).trim().toInt()
        require(from <= to) { "<matrix> index range '$spec'" }
        IntArray(to - from + 1) { from + it }
    }

    else -> intArrayOf(spec.toInt())
}

internal fun Compiler.Builder.instantiation(e: XmlElement) {
    val vars = listVars(e)
    val vals = parseInts(e.child("values")?.textContent)
        ?: throw UnsupportedXcsp3Exception("instantiation: non-constant <values>")
    require(vars.size == vals.size) { "instantiation: <list>/<values> length mismatch" }
    vars.forEachIndexed { i, v -> factors.add(Linear(intArrayOf(1), intArrayOf(v), LinearOp.EQ, vals[i])) }
}

// namedComparison encodes the row as `x[i] − x[i+1] ⟨op⟩ delta`, so `ge`/`gt` are the ascending chain over the reversed
// sequence. `eq` and `ne` are not chains.
private fun orderedChain(vars: IntArray, op: LinearOp, delta: Int): Increasing? {
    if (vars.size < 2) return null
    return when {
        op == LinearOp.LE && delta == 0 -> Increasing(vars, strict = false)
        op == LinearOp.LE && delta == -1 -> Increasing(vars, strict = true)
        op == LinearOp.GE && delta == 0 -> Increasing(vars.reversedCopy(), strict = false)
        op == LinearOp.GE && delta == 1 -> Increasing(vars.reversedCopy(), strict = true)
        else -> null
    }
}

private fun IntArray.reversedCopy(): IntArray = IntArray(size) { this[size - 1 - it] }

internal fun Compiler.Builder.ordered(e: XmlElement) {
    val vars = listVars(e)
    val opText = (e.child("operator")?.textContent?.trim() ?: e.attr("operator")).ifBlank { "le" }
    val (op, delta) = namedComparison(opText) ?: throw UnsupportedXcsp3Exception("ordered operator '$opText'")
    val lengthsEl = e.child("lengths")
    if (lengthsEl == null) {
        // The chain reasons over prefix minima and suffix maxima of the whole sequence, which pairwise rows cannot.
        val chain = orderedChain(vars, op, delta)
        if (chain != null) {
            factors.add(chain)
            return
        }
        for (i in 0 until vars.size - 1) {
            factors.add(Linear(intArrayOf(1, -1), intArrayOf(vars[i], vars[i + 1]), op, delta))
        }
        return
    }
    val constLens = parseInts(lengthsEl.textContent)
    if (constLens != null) {
        require(constLens.size == vars.size - 1) { "ordered: <lengths> size != list size - 1" }
        for (i in 0 until vars.size - 1) {
            // vars[i] + length[i] ⟨op⟩ vars[i+1] ≡ vars[i] − vars[i+1] ⟨op⟩ delta − length[i]
            factors.add(Linear(intArrayOf(1, -1), intArrayOf(vars[i], vars[i + 1]), op, delta - constLens[i]))
        }
    } else {
        val lenVars = refList(lengthsEl.textContent)
        require(lenVars.size == vars.size - 1) { "ordered: <lengths> size != list size - 1" }
        for (i in 0 until vars.size - 1) {
            // vars[i] + length[i] − vars[i+1] ⟨op⟩ delta
            factors.add(Linear(intArrayOf(1, 1, -1), intArrayOf(vars[i], lenVars[i], vars[i + 1]), op, delta))
        }
    }
}

internal fun Compiler.Builder.allEqual(e: XmlElement) {
    // <except> weakens the constraint (listed values are exempt); dropping it would be unsound.
    if (e.child("except") != null) throw UnsupportedXcsp3Exception("allEqual with <except>")
    val vars = refList(listText(e))
    for (i in 0 until vars.size - 1) {
        factors.add(Linear(intArrayOf(1, -1), intArrayOf(vars[i], vars[i + 1]), LinearOp.EQ, 0))
    }
}

internal fun Compiler.Builder.minMax(e: XmlElement, max: Boolean) {
    val vars = requireNotNull(e.child("list")).textContent.splitWhitespace()
        .flatMap { tok -> expandNames(tok).map { termVar(it) } }.toIntArray()
    requireAnySelectionRank(e)
    val index = e.child("index")
    val condition = e.child("condition")?.textContent?.trim()
    if (condition == null && index == null) throw UnsupportedXcsp3Exception("extremum: missing <condition> or <index>")
    // Posting onto an `(eq, v)` target avoids an alias row that presolve could collapse onto the auxiliary,
    // dropping the result's definition.
    val target = condition?.let { equalityTarget(it) }?.takeIf { it !in vars }
    val m = target ?: newAuxVar(domainMin(vars), domainMin(vars) + domainSpan(vars) - 1)
    factors.add(ArrayMinMax(result = m, xs = vars, max = max))
    definedVars.add(m)
    defineExtreme(m, vars, max)
    if (index != null) {
        factors.add(Element(singleTermVar(index.textContent), m, vars.widenToLong(),
            arrIsVars = true, indexOffset = selectionOffset(e)))
    }
    if (condition != null && target == null) postCondition(intArrayOf(1), intArrayOf(m), condition)
}

internal fun Compiler.Builder.equalityTarget(condText: String): Int? {
    val (opTok, rhs) = splitCondition(condText)
    return if (opTok == "eq" && rhs.toLongOrNull() == null) ref(rhs) else null
}

internal fun Compiler.Builder.cardinality(e: XmlElement) {
    val vars = listVars(e)
    val valuesEl = requireNotNull(e.child("values"))
    val values = (
        parseInts(valuesEl.textContent)
            ?: throw UnsupportedXcsp3Exception("cardinality: non-constant <values>")
        ).widenToLong()
    // XCSP3 defaults `closed` to true, forbidding values outside <values> unless closed="false".
    val closed = cardinalityClosed(e, valuesEl)
    val occursText = requireNotNull(e.child("occurs")).textContent.trim()
    val occTokens = occursText.splitWhitespace()
    val exact = parseInts(occursText)
    when {
        occTokens.any { ".." in it } -> {
            require(occTokens.size == values.size) { "cardinality: <values>/<occurs> length mismatch" }
            val lo = IntArray(occTokens.size) { occTokens[it].substringBefore("..").toInt() }
            val hi = IntArray(occTokens.size) { occTokens[it].substringAfter("..").toInt() }
            factors.add(
                GlobalCardinality(xs = vars, cover = values, countLow = lo, countHigh = hi, closed = closed),
            )
        }

        exact != null -> {
            require(exact.size == values.size) { "cardinality: <values>/<occurs> length mismatch" }
            factors.add(
                GlobalCardinality(
                    xs = vars,
                    cover = values,
                    countLow = exact,
                    countHigh = exact,
                    closed = closed,
                ),
            )
        }

        // A `<list>` or array reference, possibly a wildcard like `g[]`.
        else -> {
            val occVars = refList(occursText)
            require(occVars.size == values.size) { "cardinality: <values>/<occurs> length mismatch" }
            factors.add(GlobalCardinality(xs = vars, cover = values, countVars = occVars, closed = closed))
        }
    }
}

// Shared by every occurrence of the pair.
internal fun Compiler.Builder.eqValue01(x: Int, value: Long): Int {
    val byValue = valueIndicators.getOrPut(x) { MutableLongIntMap() }
    val existing = byValue.getOrDefault(value, -1)
    if (existing >= 0) return existing.also { classes.define(it, factors.size) }
    val start = factors.size
    val eq = newBool()
    factors.add(Linear.reified(Lit.make(eq, true), longArrayOf(1), intArrayOf(x), LinearOp.EQ, value))
    val literal = Lit.make(eq, true)
    val indicator = litTo01(literal)
    // Typed like FlatZinc's `int_eq_reif`/`bool2int`, so local search maintains the indicator from its variable
    // without depending on the factor-shape inference recognising the reified rows.
    definitionHints.add(DefinitionHint.Comparison(
        eq, longArrayOf(1), arrayOf(DefinitionHint.Operand.Variable(x)), value, LinearOp.EQ,
    ))
    definitionHints.add(DefinitionHint.BooleanValue(indicator, literal))
    classes.define(indicator, start)
    return indicator.also { byValue.put(value, it) }
}

@Suppress("ThrowsCount") // one guard per unsupported shape across the loads/limits/condition forms
internal fun Compiler.Builder.binPacking(e: XmlElement) {
    val items = listVars(e)
    val sizes = parseInts(e.child("sizes")?.textContent)
        ?: throw UnsupportedXcsp3Exception("binPacking: non-constant <sizes>")
    require(sizes.size == items.size) { "binPacking: <list>/<sizes> length mismatch" }
    val offset = e.attr("startIndex").ifBlank { "0" }.toInt()
    val loadsEl = e.child("loads")
    val condEl = e.child("condition")
    when {
        // `Σ size[i]·[list[i]=b] = loads[b]`
        loadsEl != null -> {
            val loadNames = loadsEl.textContent.splitWhitespace().flatMap { expandNames(it) }
            val loadVars = IntArray(loadNames.size) { termVar(loadNames[it]) }
            val coefficients = LongArray(sizes.size + 1) { if (it < sizes.size) sizes[it].toLong() else -1L }
            for (b in loadVars.indices) {
                val ind = IntArray(items.size) { i -> eqValue01(items[i], b.toLong() + offset) }
                val terms = ind + loadVars[b]
                factors.add(Linear(sizes + -1, terms, LinearOp.EQ, 0))
                // A materialized load expression already has its own definer; only a declared load is oriented.
                if (varIds[loadNames[b]] == loadVars[b]) defineLinear(loadVars[b], coefficients, terms, 0L)
            }
        }

        // `Σ size[i]·[list[i]=b] ≤ limits[b]`
        e.child("limits") != null -> {
            val limits = parseInts(e.child("limits")?.textContent)
                ?: throw UnsupportedXcsp3Exception("binPacking: non-constant <limits>")
            if (limits.any { it < 0 } && sizes.all { it >= 0 }) {
                factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
                return
            }
            val binStart = offset.toLong()
            val binEnd = binStart + limits.size.toLong() - 1L
            val uniformLimit = limits.firstOrNull()?.takeIf { cap -> limits.all { it == cap } }
            val allInRange = uniformLimit != null && items.all {
                val dom = domains[it]
                dom.min >= binStart && dom.max <= binEnd
            }
            if (uniformLimit != null && uniformLimit >= 0 && sizes.all { it >= 0 } && allInRange) {
                if (items.isNotEmpty()) {
                    factors.add(BinPacking(items, LongArray(sizes.size) { sizes[it].toLong() }, uniformLimit.toLong()))
                }
            } else {
                for (b in limits.indices) {
                    val ind = IntArray(items.size) { i -> eqValue01(items[i], b.toLong() + offset) }
                    factors.add(Linear(sizes.copyOf(), ind, LinearOp.LE, limits[b]))
                }
            }
        }

        // The spec quantifies only over used bins. Applying the condition to every bin is sound only for `le`/`lt`,
        // since an empty bin's total 0 satisfies `≤ k`; other operators would bind empty bins, so they are rejected.
        condEl != null -> {
            val condText = condEl.textContent.trim()
            val (op, cap) = condition(condText)
            if (op != LinearOp.LE) {
                throw UnsupportedXcsp3Exception("binPacking: only a (le/lt, k) <condition> is supported")
            }
            if (items.isEmpty()) return
            for (s in sizes) {
                if (s < 0) throw UnsupportedXcsp3Exception("binPacking: negative sizes are unsupported")
            }
            if (cap < 0L) {
                factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
                return
            }
            factors.add(BinPacking(items, LongArray(sizes.size) { sizes[it].toLong() }, cap))
        }

        else -> throw UnsupportedXcsp3Exception("binPacking: neither <condition> nor <loads>")
    }
}

internal fun Compiler.Builder.knapsack(e: XmlElement) {
    val items = listVars(e)
    val weights = parseInts(e.child("weights")?.textContent)
        ?: throw UnsupportedXcsp3Exception("knapsack: non-constant <weights>")
    val profits = parseInts(e.child("profits")?.textContent)
        ?: throw UnsupportedXcsp3Exception("knapsack: non-constant <profits>")
    require(weights.size == items.size && profits.size == items.size) { "knapsack: length mismatch" }
    val conditions = e.children.filter { it.tag == "condition" }
    require(conditions.size == 2) { "knapsack: expected weight and profit conditions" }
    postCondition(weights, items, conditions[0].textContent.trim())
    postCondition(profits, items, conditions[1].textContent.trim())
}

internal fun Compiler.Builder.nValues(e: XmlElement) {
    val vars = listVars(e)
    val condText = requireNotNull(e.child("condition")).textContent.trim()
    val except = e.child("except")?.let {
        (parseInts(it.textContent) ?: throw UnsupportedXcsp3Exception("nValues: non-constant <except>")).toSet()
    }.orEmpty()
    val cnt = distinctCountVar(vars, except)
    postCondition(intArrayOf(1), intArrayOf(cnt), condText)
}

internal fun Compiler.Builder.distinctCountVar(vars: IntArray, except: Set<Int> = emptySet()): Int {
    val cnt = newAuxVar(0L, vars.size.toLong())
    if (vars.isNotEmpty()) {
        factors.add(NValue(n = cnt, xs = vars, exceptSet = except.map { it.toLong() }.toLongArray()))
    }
    return cnt
}

// With no `<values>`, the chain runs over the sorted union of the variables' domain values.
internal fun Compiler.Builder.precedence(e: XmlElement) {
    val valuesEl = e.child("values")
    val covered = precedenceCovered(e, valuesEl)
    // The list may be a <list> child or, in the symmetry-breaking shorthand, direct content.
    val vars = refList(listText(e))
    val values = parseInts(valuesEl?.textContent)
    if (valuesEl != null && values == null) {
        throw UnsupportedXcsp3Exception("precedence: non-integer <values>")
    }
    if (values == null) {
        if (covered) throw UnsupportedXcsp3Exception("precedence: covered requires <values>")
        factors.postValuePrecedence(vars, domains)
        return
    }
    val chain = values.widenToLong()
    factors.postValuePrecedence(vars, chain)
    if (covered && chain.isNotEmpty()) {
        if (vars.isEmpty()) {
            factors.add(Clause(intArrayOf(Lit.negate(trueLit()))))
        } else {
            val last = chain.last()
            val eqLast = IntArray(vars.size) { reifyLinear(longArrayOf(1L), intArrayOf(vars[it]), LinearOp.EQ, last) }
            factors.add(Clause(eqLast))
        }
    }
}

private fun cardinalityClosed(element: XmlElement, valuesEl: XmlElement): Boolean {
    val standard = parseBooleanAttr(valuesEl.attr("closed"), "cardinality", "closed")
    val legacy = parseBooleanAttr(element.attr("closed"), "cardinality", "closed")
    if (standard != null && legacy != null && standard != legacy) {
        throw UnsupportedXcsp3Exception("cardinality: conflicting closed attributes")
    }
    return standard ?: legacy ?: true
}

private fun precedenceCovered(element: XmlElement, valuesEl: XmlElement?): Boolean {
    val standard = parseBooleanAttr(valuesEl?.attr("covered"), "precedence", "covered")
    val legacy = parseBooleanAttr(element.attr("covered"), "precedence", "covered")
    if (standard != null && legacy != null && standard != legacy) {
        throw UnsupportedXcsp3Exception("precedence: conflicting covered attributes")
    }
    return standard ?: legacy ?: false
}

private fun parseBooleanAttr(raw: String?, constraint: String, attribute: String): Boolean? {
    val text = raw.orEmpty().trim()
    if (text.isEmpty()) return null
    return when {
        text.equals("true", ignoreCase = true) -> true
        text.equals("false", ignoreCase = true) -> false
        else -> throw UnsupportedXcsp3Exception("$constraint: invalid $attribute '$text'")
    }
}

// A Cumulative with unit heights and capacity 1.
@Suppress("ThrowsCount") // one guard per unsupported noOverlap shape
internal fun Compiler.Builder.noOverlap(e: XmlElement) {
    val originsText = requireNotNull(e.child("origins")).textContent
    if ('(' in originsText) return noOverlapMulti(e, originsText)
    val starts = refList(originsText)
    val durations = parseInts(e.child("lengths")?.textContent)
        ?: throw UnsupportedXcsp3Exception("noOverlap: non-constant <lengths>")
    require(durations.size == starts.size) { "noOverlap: <origins>/<lengths> length mismatch" }
    // Cumulative lets a zero-length task sit anywhere, which is zeroIgnored="true"; "false" is not expressible.
    if (e.attr("zeroIgnored").equals("false", ignoreCase = true) && durations.any { it == 0 }) {
        throw UnsupportedXcsp3Exception("noOverlap: zeroIgnored=false with a zero-length task")
    }
    factors.add(
        Cumulative(
            starts = starts,
            durations = durations.widenToLong(),
            resources = LongArray(starts.size) { 1L },
            capacity = 1L,
        ),
    )
}

// XCSP3 Semantics 37. `zeroIgnored="false"` is not expressible and is rejected.
internal fun Compiler.Builder.noOverlapMulti(e: XmlElement, originsText: String) {
    if (e.attr("zeroIgnored").equals("false", ignoreCase = true)) {
        throw UnsupportedXcsp3Exception("noOverlap: zeroIgnored=false not supported for boxes")
    }
    val origins = tupleRows(originsText) { ref(it) }
    val lengthTokens = tupleTokenRows(requireNotNull(e.child("lengths")).textContent)
    require(origins.size == lengthTokens.size) { "noOverlap: <origins>/<lengths> box count mismatch" }
    if (origins.isEmpty()) return
    val nDim = origins[0].size
    require(origins.all { it.size == nDim } && lengthTokens.all { it.size == nDim }) {
        "noOverlap: inconsistent box dimensionality"
    }
    if (nDim == 2) {
        val constWidths = parseConstAxis(lengthTokens, axis = 0)
        val constHeights = parseConstAxis(lengthTokens, axis = 1)
        // Diffn reasons over both axes together, where each pairwise separation clause sees only one pair.
        factors.add(
            Diffn(
                xs = IntArray(origins.size) { origins[it][0] },
                ys = IntArray(origins.size) { origins[it][1] },
                widths = constWidths ?: emptyLongArray(),
                heights = constHeights ?: emptyLongArray(),
                widthVars = if (constWidths != null) null else IntArray(lengthTokens.size) {
                    singleTermVar(lengthTokens[it][0])
                },
                heightVars = if (constHeights != null) null else IntArray(lengthTokens.size) {
                    singleTermVar(lengthTokens[it][1])
                },
                nonStrict = true,
            ),
        )
        return
    }
    val lengths = lengthTokens.map { row -> IntArray(nDim) { singleTermVar(row[it]) } }
    // A zero length exempts the entire box, even when it lies strictly inside another box.
    val zeroLengths = lengths.map { sides ->
        sides.filter { 0L in domains[it] }.map { reifyLinear(intArrayOf(1), intArrayOf(it), LinearOp.EQ, 0) }
    }
    for (i in origins.indices) {
        for (j in i + 1 until origins.size) {
            val seps = ArrayList<Int>(2 * nDim + zeroLengths[i].size + zeroLengths[j].size)
            seps.addAll(zeroLengths[i])
            seps.addAll(zeroLengths[j])
            for (k in 0 until nDim) {
                // box i entirely before box j in dim k: x[i,k] + len[i,k] ≤ x[j,k]
                seps.add(reifyLe3(origins[i][k], lengths[i][k], origins[j][k]))
                seps.add(reifyLe3(origins[j][k], lengths[j][k], origins[i][k]))
            }
            factors.add(Clause(seps.toIntArray()))
        }
    }
}

internal fun Compiler.Builder.reifyLe3(a: Int, b: Int, c: Int): Int =
    reifyLinear(intArrayOf(1, 1, -1), intArrayOf(a, b, c), LinearOp.LE, 0)

private inline fun tupleRows(text: String, resolve: (String) -> Int): List<IntArray> {
    val rows = ArrayList<IntArray>()
    val cur = IntArrayList()
    forEachTuple(
        text,
        cell = { cur.add(resolve(it)) },
        endRow = {
            rows.add(cur.toIntArray())
            cur.clear()
        },
    )
    return rows
}

private fun tupleTokenRows(text: String): List<List<String>> {
    val rows = ArrayList<List<String>>()
    val cur = ArrayList<String>()
    forEachTuple(
        text,
        cell = { cur.add(it) },
        endRow = {
            rows.add(cur.toList())
            cur.clear()
        },
    )
    return rows
}

private fun parseConstAxis(lengthTokens: List<List<String>>, axis: Int): LongArray? {
    val values = LongArray(lengthTokens.size)
    for (i in lengthTokens.indices) {
        values[i] = lengthTokens[i][axis].toLongOrNull() ?: return null
    }
    return values
}

@Suppress("ThrowsCount") // one guard per malformed/unsupported shape (matrix, except, empty list)
internal fun Compiler.Builder.allDifferent(e: XmlElement) {
    // `<matrix>` form: distinct per row and per column, not over the whole matrix.
    e.child("matrix")?.let { m ->
        if (e.child("except") != null) throw UnsupportedXcsp3Exception("allDifferent: <matrix> with <except>")
        val rows = matrixRows(m.textContent)
        if (rows.isEmpty()) throw UnsupportedXcsp3Exception("allDifferent: empty <matrix>")
        val width = rows[0].size
        require(rows.all { it.size == width }) { "allDifferent: ragged <matrix>" }
        for (row in rows) postAllDifferent(row)
        for (j in 0 until width) postAllDifferent(IntArray(rows.size) { i -> rows[i][j] })
        return
    }
    val lists = e.children.filter { it.tag == "list" }
    if (lists.size > 1) {
        if (e.child("except") != null) throw UnsupportedXcsp3Exception("allDifferent: <list>s with <except>")
        if (listOf("reifiedBy", "hreifiedFrom", "hreifiedTo").any { e.attr(it).isNotEmpty() }) {
            throw UnsupportedXcsp3Exception("allDifferent: reified <list>s")
        }
        return allDifferentLists(lists.map { refList(it.textContent) })
    }
    val vars = refList(listText(e))
    if (vars.isEmpty()) throw UnsupportedXcsp3Exception("allDifferent: empty list")
    // <except> weakens the constraint: variables taking an exempt value may repeat.
    e.child("except")?.let { exceptEl ->
        val except = parseInts(exceptEl.textContent)
            ?: throw UnsupportedXcsp3Exception("allDifferent: non-constant <except>")
        if (except.isNotEmpty()) return allDifferentExcept(vars, except)
    }
    postAllDifferent(vars)
}

internal fun Compiler.Builder.postAllDifferent(vars: IntArray) {
    if (vars.size >= 2) factors.add(AllDifferent(vars))
}

// The lists, read as tuples, are pairwise distinct; values may repeat within and across lists.
internal fun Compiler.Builder.allDifferentLists(lists: List<IntArray>) {
    factors.add(AllDifferentTuples(lists))
}

internal fun Compiler.Builder.allDifferentExcept(vars: IntArray, except: IntArray) {
    if (vars.size >= 2) factors.add(AllDifferent(vars, exceptSet = except.widenToLong()))
}
