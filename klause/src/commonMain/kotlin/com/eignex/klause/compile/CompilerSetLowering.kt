package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolLiteral
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.Not
import com.eignex.klause.model.Or
import com.eignex.klause.model.SetCard
import com.eignex.klause.model.SetDiff
import com.eignex.klause.model.SetDisjoint
import com.eignex.klause.model.SetEq
import com.eignex.klause.model.SetExpr
import com.eignex.klause.model.SetIn
import com.eignex.klause.model.SetIntersect
import com.eignex.klause.model.SetLiteral
import com.eignex.klause.model.SetNominalIn
import com.eignex.klause.model.SetNominalLiteral
import com.eignex.klause.model.SetRef
import com.eignex.klause.model.SetSubsetOf
import com.eignex.klause.model.SetUnion
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

private enum class SetSort {
    INT,
    NOMINAL,
}

private class MaterializedSet(val layout: SetLayout, val sort: SetSort)

private fun requireSameSort(left: MaterializedSet, right: MaterializedSet) {
    require(left.sort == right.sort) { "cannot mix integer and nominal sets" }
}

// Binary operations use the union universe, except difference, which uses the left operand universe.
private fun Lowering.materializeSet(expr: SetExpr): MaterializedSet = when (expr) {
    is SetRef -> {
        val layout = setLayouts[expr.name]
            ?: error("Unknown set variable '${expr.name}'")
        val sort = if (expr.name in setLabelOrder) SetSort.NOMINAL else SetSort.INT
        MaterializedSet(layout, sort)
    }

    is SetLiteral -> {
        val sorted = expr.elements.distinct().sorted()
        val ids = IntArray(sorted.size) { newBoolVar() }
        for (id in ids) factors += Clause(intArrayOf(Lit.make(id, positive = true)))
        MaterializedSet(SetLayout(sorted.toIntArray(), ids), SetSort.INT)
    }

    is SetNominalLiteral -> {
        val sorted = expr.labels.distinct().map(::nominalLabelId).sorted()
        val ids = IntArray(sorted.size) { newBoolVar() }
        for (id in ids) factors += Clause(intArrayOf(Lit.make(id, positive = true)))
        MaterializedSet(SetLayout(sorted.toIntArray(), ids), SetSort.NOMINAL)
    }

    // out ↔ (left(v) ∨ right(v)).
    is SetUnion -> materializeSetBinary(expr.left, expr.right, fullUnion = true) { outLit, ll, rl ->
        when {
            ll != null && rl != null -> {
                factors += Clause(intArrayOf(Lit.negate(ll), outLit))
                factors += Clause(intArrayOf(Lit.negate(rl), outLit))
                factors += Clause(intArrayOf(Lit.negate(outLit), ll, rl))
            }

            ll != null -> {
                factors += Clause(intArrayOf(Lit.negate(ll), outLit))
                factors += Clause(intArrayOf(Lit.negate(outLit), ll))
            }

            rl != null -> {
                factors += Clause(intArrayOf(Lit.negate(rl), outLit))
                factors += Clause(intArrayOf(Lit.negate(outLit), rl))
            }

            else -> factors += Clause(intArrayOf(Lit.negate(outLit))) // unreachable: universe ⊆ l ∪ r
        }
    }

    // out ↔ (left(v) ∧ right(v)); elements in only one universe can never be in the intersection.
    is SetIntersect -> materializeSetBinary(expr.left, expr.right, fullUnion = true) { outLit, ll, rl ->
        if (ll != null && rl != null) {
            factors += Clause(intArrayOf(Lit.negate(outLit), ll))
            factors += Clause(intArrayOf(Lit.negate(outLit), rl))
            factors += Clause(intArrayOf(outLit, Lit.negate(ll), Lit.negate(rl)))
        } else {
            factors += Clause(intArrayOf(Lit.negate(outLit)))
        }
    }

    // out ↔ (left(v) ∧ ¬right(v)); the result universe is the left one, so `ll` is always present.
    is SetDiff -> materializeSetBinary(expr.left, expr.right, fullUnion = false) { outLit, ll, rl ->
        requireNotNull(ll) { "set diff: left indicator missing for a result-universe element" }
        if (rl != null) {
            factors += Clause(intArrayOf(Lit.negate(outLit), ll))
            factors += Clause(intArrayOf(Lit.negate(outLit), Lit.negate(rl)))
            factors += Clause(intArrayOf(outLit, Lit.negate(ll), rl))
        } else {
            factors += Clause(intArrayOf(Lit.negate(outLit), ll))
            factors += Clause(intArrayOf(outLit, Lit.negate(ll)))
        }
    }
}

// emit receives `null` operand indicators for elements outside that operand's universe.
private fun Lowering.materializeSetBinary(
    left: SetExpr,
    right: SetExpr,
    fullUnion: Boolean,
    emit: (outLit: Int, ll: Int?, rl: Int?) -> Unit,
): MaterializedSet {
    val l = materializeSet(left)
    val r = materializeSet(right)
    requireSameSort(l, r)
    val universe = if (fullUnion) unionUniverse(l.layout.universe, r.layout.universe) else l.layout.universe.copyOf()
    val ids = IntArray(universe.size) { newBoolVar() }
    for (i in universe.indices) {
        val v = universe[i]
        val li = l.layout.indexOf(v)
        val ri = r.layout.indexOf(v)
        val ll = if (li >= 0) Lit.make(l.layout.indicatorBoolIds[li], positive = true) else null
        val rl = if (ri >= 0) Lit.make(r.layout.indicatorBoolIds[ri], positive = true) else null
        emit(Lit.make(ids[i], positive = true), ll, rl)
    }
    return MaterializedSet(SetLayout(universe, ids), l.sort)
}

private fun unionUniverse(a: IntArray, b: IntArray): IntArray {
    val merged = LinkedHashSet<Int>(a.size + b.size)
    for (v in a) merged.add(v)
    for (v in b) merged.add(v)
    val out = merged.toIntArray()
    out.sort()
    return out
}

private fun Lowering.layoutsOfOneSort(left: SetExpr, right: SetExpr): Pair<SetLayout, SetLayout> {
    val l = materializeSet(left)
    val r = materializeSet(right)
    requireSameSort(l, r)
    return l.layout to r.layout
}

// The indicator of the label, or null when a computed set cannot hold it.
private fun Lowering.nominalMembership(expr: SetNominalIn): Int? {
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.NOMINAL) {
        "label membership requires a nominal set; use `intVar inSet ...` for integer sets"
    }
    val labelId = nominalSetLabelIds[expr.label]
    val idx = if (labelId != null) set.layout.indexOf(labelId) else -1
    if (idx >= 0) return Lit.make(set.layout.indicatorBoolIds[idx], positive = true)
    val target = expr.set
    if (target is SetRef) {
        throw IllegalArgumentException("label '${expr.label}' not in nominal-set '${target.name}'")
    }
    return null
}

@Suppress("ReturnCount")
private fun Lowering.assertSetInLiteral(elem: IntExpr, set: SetLiteral) {
    val sorted = set.elements.distinct().sorted()
    val lifted = lift(elem)
    if (lifted is IntLit) {
        if (lifted.value !in sorted) factors.postContradiction(newBoolVar())
        return
    }
    if (sorted.isEmpty()) {
        factors.postContradiction(newBoolVar())
        return
    }
    if (!canMaterializeFiniteIntTerm(lifted)) {
        assertExpr(orOf(sorted.map { IntCompare(lifted, IntCmpOp.EQ, IntLit(it)) }))
        return
    }
    val x = materializeIntVar(lifted)
    val dom = intDomains[x]
    val live = LongArrayList()
    for (v in sorted) {
        val lv = v.toLong()
        if (lv in dom) live.add(lv)
    }
    if (live.isEmpty()) {
        factors.postContradiction(newBoolVar())
        return
    }
    val lo = live[0]
    val hi = live[live.size - 1]
    if (live.size == 1) {
        factors += Linear(longArrayOf(1L), intArrayOf(x), LinearOp.EQ, lo)
        return
    }
    if (hi - lo == (live.size - 1).toLong()) {
        if (dom.min < lo) factors += Linear(longArrayOf(1L), intArrayOf(x), LinearOp.GE, lo)
        if (dom.max > hi) factors += Linear(longArrayOf(1L), intArrayOf(x), LinearOp.LE, hi)
        return
    }
    factors += Table(intArrayOf(x), live.toLongArray())
}

// Emits `x ∈ S` via native Element (plus a dense Table for non-contiguous universes) instead of
// exploding into one reified equality and conjunction per universe element.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun Lowering.assertSetIn(expr: SetIn) {
    if (expr.set is SetLiteral) {
        assertSetInLiteral(expr.elem, expr.set)
        return
    }
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.INT) {
        "integer membership requires an integer set; use `label inSet ...` for nominal sets"
    }
    val layout = set.layout
    if (layout.size == 0) {
        factors.postContradiction(newBoolVar())
        return
    }
    val lifted = lift(expr.elem)
    if (lifted is IntLit) {
        val idx = layout.indexOf(lifted.value)
        if (idx < 0) factors.postContradiction(newBoolVar())
        else factors += Clause(intArrayOf(Lit.make(layout.indicatorBoolIds[idx], positive = true)))
        return
    }
    if (!canMaterializeFiniteIntTerm(lifted)) {
        assertExpr(membershipDisjunction(lifted, layout))
        return
    }
    val x = materializeIntVar(lifted)
    val dom = intDomains[x]
    val liveValues = LongArrayList()
    val liveBoolIds = IntArrayList()
    for (i in layout.universe.indices) {
        val v = layout.universe[i].toLong()
        if (v in dom) {
            liveValues.add(v)
            liveBoolIds.add(layout.indicatorBoolIds[i])
        }
    }
    val k = liveValues.size
    if (k == 0) {
        factors.postContradiction(newBoolVar())
        return
    }
    if (k == 1) {
        factors += Linear(longArrayOf(1L), intArrayOf(x), LinearOp.EQ, liveValues[0])
        factors += Clause(intArrayOf(Lit.make(liveBoolIds[0], positive = true)))
        return
    }
    val arr = LongArray(k) { setIndicatorIntVar(liveBoolIds[it]).toLong() }
    val one = constIntVar(1L)
    val first = liveValues[0]
    val last = liveValues[k - 1]
    if (last - first == (k - 1).toLong()) {
        factors += Element(idx = x, result = one, arr = arr, arrIsVars = true, indexOffset = first.toInt())
        return
    }
    val pos = newIntVar(IntDomain(0L, (k - 1).toLong()))
    val tuples = LongArray(k * 2)
    for (i in 0 until k) {
        tuples[i * 2] = liveValues[i]
        tuples[i * 2 + 1] = i.toLong()
    }
    factors += Table(intArrayOf(x, pos), tuples)
    factors += Element(idx = pos, result = one, arr = arr, arrIsVars = true, indexOffset = 0)
}

internal fun Lowering.assertSetNominalIn(expr: SetNominalIn) {
    nominalMembership(expr)?.let { factors += Clause(intArrayOf(it)) } ?: factors.postContradiction(newBoolVar())
}

// ∀ e ∈ universe(L): if e ∈ universe(R) then L(e) → R(e), else L(e) = false.
private fun Lowering.subsetPieces(expr: SetSubsetOf): List<BoolExpr> {
    val (l, r) = layoutsOfOneSort(expr.left, expr.right)
    return l.universe.indices.map { i ->
        val absent = Not(indicatorBoolExpr(l.indicatorBoolIds[i]))
        val ri = r.indexOf(l.universe[i])
        if (ri >= 0) Or(listOf(absent, indicatorBoolExpr(r.indicatorBoolIds[ri]))) else absent
    }
}

// ∀ e ∈ universe(L) ∩ universe(R): ¬(L(e) ∧ R(e)).
private fun Lowering.disjointPieces(expr: SetDisjoint): List<BoolExpr> {
    val (l, r) = layoutsOfOneSort(expr.left, expr.right)
    return l.universe.indices.mapNotNull { i ->
        val ri = r.indexOf(l.universe[i])
        if (ri < 0) return@mapNotNull null
        Or(listOf(Not(indicatorBoolExpr(l.indicatorBoolIds[i])), Not(indicatorBoolExpr(r.indicatorBoolIds[ri]))))
    }
}

// ∀ e ∈ universe(L) ∪ universe(R): L(e) ↔ R(e), where a side without e is false.
private fun Lowering.equalityPieces(expr: SetEq): List<BoolExpr> {
    val (l, r) = layoutsOfOneSort(expr.left, expr.right)
    return unionUniverse(l.universe, r.universe).map { v ->
        val li = l.indexOf(v)
        val ri = r.indexOf(v)
        when {
            ri < 0 -> Not(indicatorBoolExpr(l.indicatorBoolIds[li]))
            li < 0 -> Not(indicatorBoolExpr(r.indicatorBoolIds[ri]))
            else -> Iff(indicatorBoolExpr(l.indicatorBoolIds[li]), indicatorBoolExpr(r.indicatorBoolIds[ri]))
        }
    }
}

internal fun Lowering.assertSetSubsetOf(expr: SetSubsetOf) = subsetPieces(expr).forEach { assertExpr(it) }

internal fun Lowering.assertSetDisjoint(expr: SetDisjoint) = disjointPieces(expr).forEach { assertExpr(it) }

internal fun Lowering.assertSetEq(expr: SetEq) = equalityPieces(expr).forEach { assertExpr(it) }

@Suppress("ReturnCount")
private fun Lowering.reifySetInLiteral(elem: IntExpr, set: SetLiteral): Int {
    val sorted = set.elements.distinct().sorted()
    val lifted = lift(elem)
    if (lifted is IntLit) return if (lifted.value in sorted) trueLit() else falseLit()
    if (sorted.isEmpty()) return falseLit()
    if (!canMaterializeFiniteIntTerm(lifted)) {
        return lowerToLit(orOf(sorted.map { IntCompare(lifted, IntCmpOp.EQ, IntLit(it)) }))
    }
    val x = materializeIntVar(lifted)
    val dom = intDomains[x]
    val live = LongArrayList()
    for (v in sorted) {
        val lv = v.toLong()
        if (lv in dom) live.add(lv)
    }
    if (live.isEmpty()) return falseLit()
    val runLits = ArrayList<Int>()
    var i = 0
    while (i < live.size) {
        val lo = live[i]
        var hi = lo
        while (i + 1 < live.size && live[i + 1] == hi + 1L) {
            i++
            hi = live[i]
        }
        val runLit = when {
            dom.min >= lo && dom.max <= hi -> return trueLit()
            lo == hi -> reifySingleVar(x, 1, LinearOp.EQ, lo)
            dom.min >= lo -> reifySingleVar(x, 1, LinearOp.LE, hi)
            dom.max <= hi -> reifySingleVar(x, 1, LinearOp.GE, lo)
            else -> tseitinAnd(
                listOf(reifySingleVar(x, 1, LinearOp.GE, lo), reifySingleVar(x, 1, LinearOp.LE, hi)),
            )
        }
        runLits.add(runLit)
        i++
    }
    return if (runLits.size == 1) runLits[0] else tseitinOr(runLits)
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun Lowering.reifySetIn(expr: SetIn): Int {
    if (expr.set is SetLiteral) return reifySetInLiteral(expr.elem, expr.set)
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.INT) {
        "integer membership requires an integer set; use `label inSet ...` for nominal sets"
    }
    val layout = set.layout
    if (layout.size == 0) return falseLit()
    val lifted = lift(expr.elem)
    if (lifted is IntLit) {
        val idx = layout.indexOf(lifted.value)
        return if (idx < 0) falseLit() else Lit.make(layout.indicatorBoolIds[idx], positive = true)
    }
    if (!canMaterializeFiniteIntTerm(lifted)) return lowerToLit(membershipDisjunction(lifted, layout))
    val x = materializeIntVar(lifted)
    val dom = intDomains[x]
    val liveValues = LongArrayList()
    val liveBoolIds = IntArrayList()
    for (i in layout.universe.indices) {
        val v = layout.universe[i].toLong()
        if (v in dom) {
            liveValues.add(v)
            liveBoolIds.add(layout.indicatorBoolIds[i])
        }
    }
    val k = liveValues.size
    if (k == 0) return falseLit()
    if (k == 1) {
        val v = liveValues[0]
        val indLit = Lit.make(liveBoolIds[0], positive = true)
        if (dom.min == v && dom.max == v) return indLit
        return tseitinAnd(listOf(reifySingleVar(x, 1, LinearOp.EQ, v), indLit))
    }
    val first = liveValues[0]
    val last = liveValues[k - 1]
    // Element requires `idx` inside the array range, so use it only when `x`'s domain is already covered.
    if (last - first == (k - 1).toLong() && dom.min >= first && dom.max <= last) {
        val arr = LongArray(k) { setIndicatorIntVar(liveBoolIds[it]).toLong() }
        val resultVar = newIntVar(IntDomain(0L, 1L))
        val resultBool = newBoolVar()
        channelBoolTo01(factors, resultBool, resultVar, whenTrue = true)
        factors += Element(idx = x, result = resultVar, arr = arr, arrIsVars = true, indexOffset = first.toInt())
        return Lit.make(resultBool, positive = true)
    }
    val branchLits = List(k) { i ->
        tseitinAnd(
            listOf(
                reifySingleVar(x, 1, LinearOp.EQ, liveValues[i]),
                Lit.make(liveBoolIds[i], positive = true),
            ),
        )
    }
    return tseitinOr(branchLits)
}

internal fun Lowering.reifySetNominalIn(expr: SetNominalIn): Int = nominalMembership(expr) ?: falseLit()

internal fun Lowering.reifySetSubsetOf(expr: SetSubsetOf): Int = reifyAll(subsetPieces(expr))

internal fun Lowering.reifySetDisjoint(expr: SetDisjoint): Int = reifyAll(disjointPieces(expr))

internal fun Lowering.reifySetEq(expr: SetEq): Int = reifyAll(equalityPieces(expr))

internal fun Lowering.liftSetCard(expr: SetCard): IntColumn {
    val layout = materializeSet(expr.set).layout
    val n = layout.size
    val aux = newIntVar(IntDomain(0, n.toLong()))
    // A PB factor cannot equate to an int var, so each indicator is channeled to a 0/1 int first.
    val indicatorIntVars = IntArray(n) { i -> setIndicatorIntVar(layout.indicatorBoolIds[i]) }
    val coeffs = IntArray(n + 1) { if (it < n) 1 else -1 }
    val vars = IntArray(n + 1) { if (it < n) indicatorIntVars[it] else aux }
    factors += Linear(coeffs, vars, LinearOp.EQ, 0)
    return IntColumn(aux)
}

private fun indicatorBoolExpr(boolId: Int): BoolExpr = BoolLiteral(Lit.make(boolId, positive = true))

private fun Lowering.reifyAll(pieces: List<BoolExpr>): Int = when (pieces.size) {
    0 -> trueLit()
    1 -> lowerToLit(pieces[0])
    else -> lowerToLit(And(pieces))
}

private fun membershipDisjunction(elem: IntExpr, layout: SetLayout): BoolExpr = orOf(
    layout.universe.indices.map { i ->
        And(
            listOf(
                IntCompare(elem, IntCmpOp.EQ, IntLit(layout.universe[i])),
                indicatorBoolExpr(layout.indicatorBoolIds[i]),
            ),
        )
    },
)

private fun orOf(pieces: List<BoolExpr>): BoolExpr = if (pieces.size == 1) pieces[0] else Or(pieces)
