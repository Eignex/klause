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
import com.eignex.klause.factor.scheduling.BoxPacking
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.splitWhitespace
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.holds
import com.eignex.klause.lowering.namedComparison
import com.eignex.klause.lowering.postEquivalence
import com.eignex.klause.lowering.postValuePrecedence
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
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
        postFalse()
        return
    }
    // Omitting `<index>` makes the position existential (XCSP3 element membership). Encoding directly
    // avoids an unconstrained hidden index variable that would duplicate solutions under enumeration.
    if (indexEl == null) {
        postElementMembership(constArr, vars, condEl, valueText)
    } else {
        val idx = singleTermVar(indexEl.textContent)
        val selectionKey = ElementSelectionKey(idx, constArr == null, offset, arr.toList())
        if (condEl != null) {
            val selected = selectElementConditionVar(idx, offset, constArr, vars, arr, selectionKey)
            postCondition(intArrayOf(1), intArrayOf(selected), condEl.textContent.trim())
        } else {
            val result = singleTermVar(requireNotNull(valueText))
            postElementValue(idx, offset, arr, constArr == null, result, selectionKey)
        }
    }
}

private fun Compiler.Builder.postElementMembership(
    constArr: LongArray?,
    vars: IntArray?,
    condEl: XmlElement?,
    valueText: String?,
) {
    if (condEl != null) {
        postElementMembershipCondition(constArr, vars, condEl.textContent.trim())
    } else {
        postElementMembershipValue(constArr, vars, singleTermVar(requireNotNull(valueText)))
    }
}

private fun distinctSortedLongs(values: LongArray): LongArray {
    val seen = LongHashSet(values.size)
    val out = LongArrayList(values.size)
    for (v in values) if (seen.add(v)) out.add(v)
    return out.toLongArray().also { it.sort() }
}

private fun Compiler.Builder.postValueInConstants(variable: Int, values: LongArray) {
    val distinct = distinctSortedLongs(values)
    val dom = domains[variable]
    when {
        distinct.isEmpty() -> postFalse()
        dom.min == dom.max -> if (distinct.none { it == dom.min }) postFalse()
        distinct.size == 1 -> factors.add(Linear(longArrayOf(1L), intArrayOf(variable), LinearOp.EQ, distinct[0]))
        else -> factors.add(Table(intArrayOf(variable), distinct))
    }
}

private fun Compiler.Builder.postElementMembershipValue(constArr: LongArray?, vars: IntArray?, result: Int) {
    if (constArr != null) {
        postValueInConstants(result, constArr)
        return
    }
    val unique = requireNotNull(vars).distinct()
    if (result in unique) return
    val fixedResult = domains[result].takeIf { it.min == it.max }?.min
    if (fixedResult != null) {
        postElementMembershipFixedValue(unique, fixedResult)
    } else if (unique.size == 1) {
        factors.add(Linear(intArrayOf(1, -1), intArrayOf(unique[0], result), LinearOp.EQ, 0))
    } else {
        val lits = IntArray(unique.size) { i ->
            reifyLinear(intArrayOf(1, -1), intArrayOf(unique[i], result), LinearOp.EQ, 0)
        }
        factors.add(Clause(lits))
    }
}

private fun Compiler.Builder.postElementMembershipFixedValue(unique: List<Int>, fixedResult: Long) {
    val candidates = IntArrayList(unique.size)
    for (x in unique) {
        val dom = domains[x]
        if (dom.min == fixedResult && dom.max == fixedResult) return
        if (fixedResult in dom) candidates.add(x)
    }
    when (candidates.size) {
        0 -> postFalse()
        1 -> factors.add(Linear(longArrayOf(1L), intArrayOf(candidates[0]), LinearOp.EQ, fixedResult))
        else -> {
            val lits = IntArray(candidates.size) { i ->
                reifyLinear(longArrayOf(1L), intArrayOf(candidates[i]), LinearOp.EQ, fixedResult)
            }
            factors.add(Clause(lits))
        }
    }
}

private fun Compiler.Builder.postElementMembershipCondition(constArr: LongArray?, vars: IntArray?, condText: String) {
    val (opTok, operand) = splitCondition(condText)
    if (opTok == "in" || opTok == "notin") {
        postElementMembershipSetCondition(constArr, vars, operand, negated = opTok == "notin", condText = condText)
        return
    }
    val (op, k, rhsVar) = sumCondition(condText)
    if (constArr != null) {
        postConstElementMembershipComparison(constArr, op, k, rhsVar)
    } else {
        postVarElementMembershipComparison(requireNotNull(vars).distinct(), op, k, rhsVar)
    }
}

private fun Compiler.Builder.postVarElementMembershipComparison(
    unique: List<Int>,
    op: LinearOp,
    k: Long,
    rhsVar: Int?,
) {
    if (rhsVar == null) {
        if (unique.size == 1) {
            factors.add(Linear(longArrayOf(1L), intArrayOf(unique[0]), op, k))
        } else {
            val lits = IntArray(unique.size) { i -> reifyLinear(longArrayOf(1L), intArrayOf(unique[i]), op, k) }
            factors.add(Clause(lits))
        }
        return
    }
    val candidates = IntArrayList(unique.size)
    for (x in unique) {
        if (x == rhsVar) {
            if (op.holds(0L, k)) return
        } else {
            candidates.add(x)
        }
    }
    when (candidates.size) {
        0 -> postFalse()
        1 -> factors.add(Linear(longArrayOf(1L, -1L), intArrayOf(candidates[0], rhsVar), op, k))
        else -> {
            val lits = IntArray(candidates.size) { i ->
                reifyLinear(longArrayOf(1L, -1L), intArrayOf(candidates[i], rhsVar), op, k)
            }
            factors.add(Clause(lits))
        }
    }
}

private fun Compiler.Builder.postConstElementMembershipComparison(
    constArr: LongArray,
    op: LinearOp,
    k: Long,
    rhsVar: Int?,
) {
    val distinct = distinctSortedLongs(constArr)
    if (rhsVar == null) {
        if (distinct.none { op.holds(it, k) }) postFalse()
        return
    }
    when (op) {
        LinearOp.GE -> factors.add(Linear(longArrayOf(-1L), intArrayOf(rhsVar), LinearOp.GE, k - distinct.last()))
        LinearOp.LE -> factors.add(Linear(longArrayOf(-1L), intArrayOf(rhsVar), LinearOp.LE, k - distinct.first()))
        LinearOp.EQ -> postValueInConstants(rhsVar, LongArray(distinct.size) { distinct[it] - k })
        LinearOp.NE -> if (distinct.size == 1) {
            factors.add(Linear(longArrayOf(-1L), intArrayOf(rhsVar), LinearOp.NE, k - distinct[0]))
        }
    }
}

private fun Compiler.Builder.postElementMembershipSetCondition(
    constArr: LongArray?,
    vars: IntArray?,
    operand: String,
    negated: Boolean,
    condText: String,
) {
    val intervals = when {
        operand.startsWith("{") && operand.endsWith("}") ->
            normalizeSetIntervals(parseSetIntervals(operand.substring(1, operand.lastIndex)))

        ".." in operand -> listOf(parseSetInterval(operand))
        else -> throw UnsupportedXcsp3Exception("invalid set condition operand '$operand'")
    }
    if (constArr != null) {
        val holds = constArr.any { c -> intervals.any { c in it.first.toLong()..it.last.toLong() } != negated }
        if (!holds) postFalse()
    } else if (intervals.isEmpty()) {
        if (!negated) postFalse()
    } else {
        postVarSetMembership(requireNotNull(vars).distinct(), intervals, negated, condText)
    }
}

private fun Compiler.Builder.postVarSetMembership(
    unique: List<Int>,
    intervals: List<IntRange>,
    negated: Boolean,
    condText: String,
) {
    if (unique.size == 1) {
        postCondition(intArrayOf(1), intArrayOf(unique[0]), condText, allowDefined = false)
        return
    }
    fun memberLiterals(x: Int): List<Int> = intervals.map { interval ->
        val lo = interval.first.toLong()
        val hi = interval.last.toLong()
        if (lo == hi) {
            reifyLinear(longArrayOf(1L), intArrayOf(x), LinearOp.EQ, lo)
        } else {
            val lower = reifyLinear(longArrayOf(1L), intArrayOf(x), LinearOp.GE, lo)
            val upper = reifyLinear(longArrayOf(1L), intArrayOf(x), LinearOp.LE, hi)
            tseitinAnd(listOf(lower, upper))
        }
    }
    if (!negated) {
        val allMembers = IntArrayList()
        for (x in unique) for (lit in memberLiterals(x)) allMembers.add(lit)
        factors.add(Clause(allMembers.toIntArray()))
    } else {
        val lits = IntArray(unique.size) { i ->
            val members = memberLiterals(unique[i])
            if (members.size == 1) Lit.negate(members[0]) else tseitinAnd(members.map(Lit::negate))
        }
        factors.add(Clause(lits))
    }
}

internal class ElementSelection(val result: Int, val factor: Int)

private fun Compiler.Builder.postElementValue(
    idx: Int,
    offset: Int,
    arr: LongArray,
    arrIsVars: Boolean,
    result: Int,
    selectionKey: ElementSelectionKey?,
) {
    val selected = selectElement(selectionKey, idx, offset, arr, arrIsVars) { result }
    if (selected != result) {
        factors.add(Linear(intArrayOf(1, -1), intArrayOf(result, selected), LinearOp.EQ, 0))
    }
}

private fun Compiler.Builder.selectElementConditionVar(
    idx: Int,
    offset: Int,
    constArr: LongArray?,
    vars: IntArray?,
    arr: LongArray,
    selectionKey: ElementSelectionKey?,
): Int = selectElement(selectionKey, idx, offset, arr, constArr == null) {
    val fresh = if (constArr != null) {
        newAuxVar(constArr.min(), constArr.max())
    } else {
        val v = requireNotNull(vars)
        val lo = domainMin(v)
        newAuxVar(lo, lo + domainSpan(v) - 1)
    }
    if (selectionKey == null) definedVars.add(fresh)
    fresh
}

private inline fun Compiler.Builder.selectElement(
    key: ElementSelectionKey?,
    index: Int,
    offset: Int,
    entries: LongArray,
    variables: Boolean,
    result: () -> Int,
): Int {
    val existing = key?.let { elementSelections[it] }
    if (existing != null) {
        classes.useFactor(existing.factor)
        return existing.result
    }
    val output = result()
    if (key != null) {
        elementSelections[key] = ElementSelection(output, factors.size)
        definedVars.add(output)
    }
    factors.add(Element(index, output, entries, variables, offset))
    return output
}

private fun Compiler.Builder.matrixIndexVars(indexEl: XmlElement): Pair<Int, Int> {
    val idxTokens = indexEl.textContent.splitWhitespace()
    if (idxTokens.size != 2) throw UnsupportedXcsp3Exception("element: matrix needs a 2-D <index>")
    return singleTermVar(idxTokens[0]) to singleTermVar(idxTokens[1])
}

@Suppress("ThrowsCount") // one guard per missing value, empty matrix, or unsupported indexed condition
internal fun Compiler.Builder.elementMatrix(e: XmlElement, matrix: XmlElement) {
    requireAnySelectionRank(e)
    val (rowOffset, colOffset) = matrixAxisOffsets(e, matrix)
    val indexEl = e.child("index")
    val condEl = e.child("condition")
    val valueEl = if (condEl == null) {
        e.child("value") ?: throw UnsupportedXcsp3Exception("element: missing <value> or <condition>")
    } else {
        null
    }
    val constRows = constMatrixRows(matrix.textContent)
    val rows = constRows ?: matrixRows(matrix.textContent)
    if (rows.isEmpty()) throw UnsupportedXcsp3Exception("element: empty <matrix>")
    if (indexEl == null) {
        postElementMatrixMembership(constRows, rows, condEl, valueEl)
        return
    }
    if (condEl != null) {
        throw UnsupportedXcsp3Exception("element: indexed <matrix> with <condition> is unsupported")
    }
    val v = singleTermVar(requireNotNull(valueEl).textContent)
    val (i, j) = matrixIndexVars(indexEl)
    if (constRows != null) {
        elementConstantMatrix(rows, i, j, v, rowOffset, colOffset)
    } else {
        elementVarMatrix(rows, i, j, v, rowOffset, colOffset)
    }
    if (rows.any { it.isNotEmpty() }) definedVars.add(v)
}

private fun Compiler.Builder.postElementMatrixMembership(
    constRows: List<IntArray>?,
    rows: List<IntArray>,
    condEl: XmlElement?,
    valueEl: XmlElement?,
) {
    val nCols = rows.maxOf { it.size }
    require(constRows != null || (nCols > 0 && rows.all { it.size == nCols })) {
        "element: empty or ragged <matrix>"
    }
    val flatConst = constRows?.let { r ->
        LongArrayList().also { out -> for (row in r) for (cell in row) out.add(cell.toLong()) }.toLongArray()
    }
    val flatVars = if (constRows == null) {
        IntArrayList().also { out -> for (row in rows) for (cell in row) out.add(cell) }.toIntArray()
    } else {
        null
    }
    if ((flatConst != null && flatConst.isEmpty()) || (flatVars != null && flatVars.isEmpty())) {
        valueEl?.let { singleTermVar(it.textContent) }
        postFalse()
        return
    }
    postElementMembership(flatConst, flatVars, condEl, valueEl?.textContent?.trim())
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
    restrict(i, rowOff.toLong(), rowOff.toLong() + rows.size - 1L)
    restrict(j, colOff.toLong(), colOff.toLong() + nCols - 1L)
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
        lists.size == 1 || (e.children.isEmpty() && e.textContent.isNotBlank()) -> {
            val f = refList(listText(e))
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
        postFalse()
        return
    }
    restrict(v, start.toLong(), start.toLong() + xs.size - 1L)
    for (i in xs.indices) {
        restrict(xs[i], 0L, 1L)
        val selected = reifyLinear(longArrayOf(1L), intArrayOf(v), LinearOp.EQ, i.toLong() + start)
        val one = reifyLinear(intArrayOf(1), intArrayOf(xs[i]), LinearOp.EQ, 1)
        postEquivalence(selected, one)
    }
    factors.add(Linear(IntArray(xs.size) { 1 }, xs, LinearOp.EQ, 1))
}

// XCSP3 Semantics 32: `∀i: x[i] ∈ yStart..yStart + |Y| - 1 ∧ y[x[i] - yStart] = i + xStart`;
// a `y[j]` whose `j` no `x[i]` takes is unconstrained.
internal fun Compiler.Builder.channelPartial(x: IntArray, y: IntArray, xStart: Int, yStart: Int) {
    // Two positions choosing the same cell would force it to two different indices.
    if (x.toSet().size != x.size) return postFalse()
    classes.within("redundantConstraints") { postAllDifferent(x) }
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
    requireNonNegativeDims("length", durations, durationVars)
    requireNonNegativeDims("height", resources, resourceVars)
    val condEl = e.child("condition")
        ?: throw UnsupportedXcsp3Exception("cumulative: unsupported form (no single <condition>)")
    val (op, cap, capVar) = sumCondition(condEl.textContent.trim())
    if (op != LinearOp.LE) {
        throw UnsupportedXcsp3Exception("cumulative: only (le, capacity) and (lt, capacity) conditions supported")
    }
    when {
        capVar == null && cap < 0L ->
            // Nonnegative heights keep usage >= 0 at every time point, so a negative upper bound is infeasible.
            postFalse()

        capVar != null && domains[capVar].max < -cap ->
            // Effective capacity `capVar + cap` must stay >= 0, so a capacity domain below `-cap` is infeasible.
            factors.add(Linear(longArrayOf(1L), intArrayOf(capVar), LinearOp.GE, -cap))

        else -> {
            val (effectiveCap, effectiveCapVar) = when {
                capVar == null -> cap to -1
                cap == 0L -> {
                    restrict(capVar, 0L, Long.MAX_VALUE)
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

private fun Compiler.Builder.requireNonNegativeDims(label: String, values: LongArray, vars: IntArray) {
    require(values.all { it >= 0L }) { "cumulative: negative $label" }
    if (vars.any { domains[it].min < 0L }) {
        throw UnsupportedXcsp3Exception("cumulative: negative $label")
    }
}

internal fun Compiler.Builder.circuit(e: XmlElement) {
    val offset = selectionOffset(e)
    val rawSucc = refList(listText(e))
    val sizeEl = e.child("size")
    // XCSP3 `circuit` (Semantics 46) requires a single cycle of size > 1.
    if (rawSucc.size < 2) {
        sizeEl?.let { singleTermVar(it.textContent.trim()) }
        postFalse()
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

    else -> parseSetInterval(spec).let { axis -> IntArray(axis.last - axis.first + 1) { axis.first + it } }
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
    val lengthsEl = e.child("lengths")
    val lists = e.children.count { it.tag == "list" }
    val matrices = e.children.count { it.tag == "matrix" }
    val case = e.attributes["case"]
    if (matrices > 0 || lists > 1) {
        require(matrices == 0 || (matrices == 1 && lists == 0)) { "ordered: expected lists or a single matrix" }
        require(lengthsEl == null && case == null) { "ordered: lengths and case require a scalar list" }
        return lex(e)
    }
    val operator = e.child("operator")?.textContent?.trim() ?: e.attr("operator")
    if (case != null) {
        require(lengthsEl == null && operator.isBlank()) { "ordered case '$case' excludes lengths and operator" }
    }
    val opText = when (case) {
        null -> operator.ifBlank { "le" }
        "increasing" -> "le"
        "strictlyIncreasing" -> "lt"
        "decreasing" -> "ge"
        "strictlyDecreasing" -> "gt"
        else -> throw UnsupportedXcsp3Exception("ordered case '$case'")
    }
    val vars = if (case == null) listVars(e) else refList(listText(e))
    val (op, delta) = namedComparison(opText) ?: throw UnsupportedXcsp3Exception("ordered operator '$opText'")
    if (lengthsEl == null) {
        // The chain reasons over prefix minima and suffix maxima of the whole sequence, which pairwise rows cannot.
        orderedChain(vars, op, delta)?.let {
            factors.add(it)
            return
        }
    }
    val constLens = parseInts(lengthsEl?.textContent)
    if (lengthsEl == null || constLens != null) {
        require(constLens == null || constLens.size == vars.size - 1) { "ordered: <lengths> size != list size - 1" }
        for (i in 0 until vars.size - 1) {
            // vars[i] + length[i] ⟨op⟩ vars[i+1] ≡ vars[i] − vars[i+1] ⟨op⟩ delta − length[i]
            val bound = delta.toLong() - (constLens?.get(i) ?: 0)
            factors.add(Linear(longArrayOf(1, -1), intArrayOf(vars[i], vars[i + 1]), op, bound))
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
    val unsupported = e.children.firstOrNull { it.tag != "list" && it.tag != "except" }
    if (unsupported != null) throw UnsupportedXcsp3Exception("allEqual: unsupported <${unsupported.tag}>")
    // <except> weakens the constraint (listed values are exempt); dropping it would be unsound.
    if (e.child("except") != null) throw UnsupportedXcsp3Exception("allEqual with <except>")
    val lists = e.children.filter { it.tag == "list" }
    if (lists.size > 1) {
        val tuples = lists.map { refList(it.textContent) }
        val width = tuples[0].size
        require(tuples.all { it.size == width }) { "allEqual: <list> length mismatch" }
        for (i in 0 until tuples.size - 1) {
            for (j in 0 until width) {
                if (tuples[i][j] != tuples[i + 1][j]) {
                    factors.add(Linear(intArrayOf(1, -1), intArrayOf(tuples[i][j], tuples[i + 1][j]), LinearOp.EQ, 0))
                }
            }
        }
        return
    }
    val vars = refList(if (lists.size == 1) lists[0].textContent else e.textContent)
    for (i in 0 until vars.size - 1) {
        factors.add(Linear(intArrayOf(1, -1), intArrayOf(vars[i], vars[i + 1]), LinearOp.EQ, 0))
    }
}

internal fun Compiler.Builder.minMax(e: XmlElement, max: Boolean) {
    val vars = listVars(e)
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

internal fun Compiler.Builder.equalityTarget(condText: String): Int? = equalityTargetName(condText)?.let { ref(it) }

internal fun Compiler.Builder.cardinality(e: XmlElement) {
    val vars = listVars(e)
    val valuesEl = requireNotNull(e.child("values"))
    val values = (
        parseInts(valuesEl.textContent)
            ?: throw UnsupportedXcsp3Exception("cardinality: non-constant <values>")
        ).widenToLong()
    // XCSP3 defaults `closed` to false, permitting values outside <values> unless closed="true".
    val closed = statedBoolean(e, valuesEl, "cardinality", "closed") ?: false
    val occursText = requireNotNull(e.child("occurs")).textContent.trim()
    val occTokens = occursText.splitWhitespace()
    val counts = if (occTokens.any { ".." in it }) {
        IntArray(occTokens.size) { occTokens[it].substringBefore("..").toInt() } to
            IntArray(occTokens.size) { occTokens[it].substringAfter("..").toInt() }
    } else {
        parseInts(occursText)?.let { it to it }
    }
    if (counts != null) {
        val (low, high) = counts
        require(low.size == values.size) { "cardinality: <values>/<occurs> length mismatch" }
        factors.add(GlobalCardinality(xs = vars, cover = values, countLow = low, countHigh = high, closed = closed))
    } else {
        // A `<list>` or array reference, possibly a wildcard like `g[]`.
        val occVars = refList(occursText)
        require(occVars.size == values.size) { "cardinality: <values>/<occurs> length mismatch" }
        factors.add(GlobalCardinality(xs = vars, cover = values, countVars = occVars, closed = closed))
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

// Bucket positions, not variable ids: two occurrences of the same item contribute both sizes.
// The successor operation skips holes without enumerating values outside the listed bins.
private fun Compiler.Builder.reachableItems(items: IntArray, offset: Int, bins: Int): Array<IntArrayList> {
    val positions = Array(bins) { IntArrayList() }
    val end = offset.toLong() + bins
    for (i in items.indices) {
        val domain = domains[items[i]]
        var value = domain.ceilingOrNull(offset.toLong()) ?: continue
        while (value < end) {
            positions[(value - offset).toInt()].add(i)
            if (value == domain.max) break
            value = domain.higher(value)
        }
    }
    return positions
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
            val loadNames = listNames(loadsEl.textContent)
            val loadVars = IntArray(loadNames.size) { termVar(loadNames[it]) }
            val positions = reachableItems(items, offset, loadVars.size)
            for (b in loadVars.indices) {
                val row = positions[b]
                val coefficients = LongArray(row.size + 1) { if (it == row.size) -1L else sizes[row[it]].toLong() }
                val terms = IntArray(row.size + 1) {
                    if (it == row.size) loadVars[b] else eqValue01(items[row[it]], b.toLong() + offset)
                }
                factors.add(Linear(coefficients, terms, LinearOp.EQ, 0L))
                // A materialized load expression already has its own definer; only a declared load is oriented.
                if (varIds[loadNames[b]] == loadVars[b]) defineLinear(loadVars[b], coefficients, terms, 0L)
            }
        }

        // `Σ size[i]·[list[i]=b] ≤ limits[b]`
        e.child("limits") != null -> {
            val limits = parseInts(e.child("limits")?.textContent)
                ?: throw UnsupportedXcsp3Exception("binPacking: non-constant <limits>")
            if (limits.any { it < 0 } && sizes.all { it >= 0 }) {
                postFalse()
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
                val positions = reachableItems(items, offset, limits.size)
                for (b in limits.indices) {
                    val row = positions[b]
                    if (row.isEmpty()) {
                        if (limits[b] < 0) return postFalse()
                        continue
                    }
                    val ind = IntArray(row.size) { eqValue01(items[row[it]], b.toLong() + offset) }
                    factors.add(Linear(IntArray(row.size) { sizes[row[it]] }, ind, LinearOp.LE, limits[b]))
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
                postFalse()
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

@Suppress("ThrowsCount")
internal fun Compiler.Builder.nValues(e: XmlElement) {
    val unsupported = e.children.firstOrNull { it.tag != "list" && it.tag != "except" && it.tag != "condition" }
    if (unsupported != null) throw UnsupportedXcsp3Exception("nValues: unsupported <${unsupported.tag}>")
    val lists = e.children.filter { it.tag == "list" }
    if (lists.size != 1) throw UnsupportedXcsp3Exception("nValues: expected a single <list>, got ${lists.size}")
    val vars = refList(lists[0].textContent)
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
    val covered = statedBoolean(e, valuesEl, "precedence", "covered") ?: false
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
    factors.postValuePrecedence(vars, chain, covered = covered)
}

private fun statedBoolean(element: XmlElement, child: XmlElement?, constraint: String, attribute: String): Boolean? =
    statedAttribute(element, child, constraint, attribute) { text ->
        when {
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

internal fun Compiler.Builder.noOverlapMulti(e: XmlElement, originsText: String) {
    val ignoreZero = statedBoolean(e, null, "noOverlap", "zeroIgnored") ?: true
    val origins = tupleRows(originsText) { ref(it) }
    val lengthTokens = tupleTokenRows(requireNotNull(e.child("lengths")).textContent)
    require(origins.size == lengthTokens.size) { "noOverlap: <origins>/<lengths> box count mismatch" }
    if (origins.isEmpty()) return
    val nDim = origins[0].size
    require(nDim > 0 && origins.all { it.size == nDim } && lengthTokens.all { it.size == nDim }) {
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
                nonStrict = ignoreZero,
            ),
        )
        return
    }
    val cells = origins.size * nDim
    factors.add(
        BoxPacking(
            nDim,
            IntArray(cells) { origins[it / nDim][it % nDim] },
            IntArray(cells) { singleTermVar(lengthTokens[it / nDim][it % nDim]) },
            nonStrict = ignoreZero,
        ),
    )
}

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

@Suppress("ReturnCount", "ThrowsCount") // guards per malformed or unsupported shape
internal fun Compiler.Builder.allDifferent(e: XmlElement) {
    val unsupported = e.children.firstOrNull { it.tag != "list" && it.tag != "matrix" && it.tag != "except" }
    if (unsupported != null) throw UnsupportedXcsp3Exception("allDifferent: unsupported <${unsupported.tag}>")
    // `<matrix>` form: distinct per row and per column, not over the whole matrix.
    val matrices = e.children.filter { it.tag == "matrix" }
    if (matrices.isNotEmpty()) {
        if (matrices.size > 1 || e.child("list") != null) {
            throw UnsupportedXcsp3Exception("allDifferent: expected a single <matrix>")
        }
        if (e.child("except") != null) throw UnsupportedXcsp3Exception("allDifferent: <matrix> with <except>")
        val rows = matrixRows(matrices[0].textContent)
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
    if (lists.isEmpty() && e.children.isNotEmpty()) {
        throw UnsupportedXcsp3Exception("allDifferent: <except> requires <list>")
    }
    val vars = refList(if (lists.size == 1) lists[0].textContent else e.textContent)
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
