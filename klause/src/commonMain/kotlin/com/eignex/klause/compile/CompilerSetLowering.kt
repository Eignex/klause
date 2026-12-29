package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.assertDifference
import com.eignex.klause.lowering.assertDisjoint
import com.eignex.klause.lowering.assertInInterval
import com.eignex.klause.lowering.assertIntersection
import com.eignex.klause.lowering.assertSetEquality
import com.eignex.klause.lowering.assertSubset
import com.eignex.klause.lowering.assertUnion
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.lowering.postSetMembership
import com.eignex.klause.lowering.reifyDisjoint
import com.eignex.klause.lowering.reifyInInterval
import com.eignex.klause.lowering.reifySetEquality
import com.eignex.klause.lowering.reifySubset
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolLiteral
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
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
import com.eignex.util.collections.LongArrayList

private enum class SetSort {
    INT,
    NOMINAL,
}

private class MaterializedSet(val layout: SetLayout, val sort: SetSort)

private fun requireSameSort(left: MaterializedSet, right: MaterializedSet) {
    require(left.sort == right.sort) { "cannot mix integer and nominal sets" }
}

private fun Lowering.materializeSet(expr: SetExpr): MaterializedSet = when (expr) {
    is SetRef -> {
        val layout = setLayouts[expr.name]
            ?: error("Unknown set variable '${expr.name}'")
        val sort = if (expr.name in setLabelOrder) SetSort.NOMINAL else SetSort.INT
        MaterializedSet(layout, sort)
    }

    is SetLiteral -> MaterializedSet(pinnedSetLayout(expr.elements), SetSort.INT)

    is SetNominalLiteral -> MaterializedSet(pinnedSetLayout(expr.labels.map(::nominalLabelId)), SetSort.NOMINAL)

    is SetUnion -> combineSets(expr.left, expr.right) { l, r, universe ->
        newSetLayout(universe).also { assertUnion(l, r, it) }
    }

    is SetIntersect -> combineSets(expr.left, expr.right) { l, r, universe ->
        newSetLayout(universe).also { assertIntersection(l, r, it) }
    }

    is SetDiff -> combineSets(expr.left, expr.right) { l, r, _ ->
        newSetLayout(l.universe).also { assertDifference(l, r, it) }
    }
}

internal fun Lowering.newSetLayout(universe: IntArray): SetLayout =
    SetLayout(universe, IntArray(universe.size) { newBoolVar() })

private fun Lowering.pinnedSetLayout(members: List<Int>): SetLayout =
    newSetLayout(members.distinct().sorted().toIntArray()).also { layout ->
        for (id in layout.indicatorBoolIds) factors += Clause(intArrayOf(Lit.make(id, positive = true)))
    }

private inline fun Lowering.combineSets(
    left: SetExpr,
    right: SetExpr,
    combine: (left: SetLayout, right: SetLayout, universe: IntArray) -> SetLayout,
): MaterializedSet {
    val l = materializeSet(left)
    val r = materializeSet(right)
    requireSameSort(l, r)
    return MaterializedSet(combine(l.layout, r.layout, unionUniverse(l.layout.universe, r.layout.universe)), l.sort)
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

private fun liveValues(members: List<Int>, domain: IntDomain): LongArrayList {
    val live = LongArrayList()
    for (member in members) if (member.toLong() in domain) live.add(member.toLong())
    return live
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
    val live = liveValues(sorted, dom)
    if (live.isEmpty()) {
        factors.postContradiction(newBoolVar())
        return
    }
    val lo = live[0]
    val hi = live[live.size - 1]
    if (hi - lo == (live.size - 1).toLong()) {
        assertInInterval(x, dom, lo, hi)
        return
    }
    factors += Table(intArrayOf(x), live.toLongArray())
}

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
    postMembership(materializeIntVar(lifted), layout, null)
}

private fun Lowering.postMembership(x: Int, layout: SetLayout, target: Int?) {
    postSetMembership(
        x, intDomains[x], layout, target,
        view = { setIndicatorIntVar(Lit.variable(it)) },
        column = { lo, hi -> if (lo == hi) constIntVar(lo) else newIntVar(IntDomain(lo, hi)) },
    )
}

internal fun Lowering.assertSetNominalIn(expr: SetNominalIn) {
    nominalMembership(expr)?.let { factors += Clause(intArrayOf(it)) } ?: factors.postContradiction(newBoolVar())
}

internal fun Lowering.assertSetSubsetOf(expr: SetSubsetOf) {
    val (l, r) = layoutsOfOneSort(expr.left, expr.right)
    assertSubset(l, r)
}

internal fun Lowering.assertSetDisjoint(expr: SetDisjoint) {
    val (l, r) = layoutsOfOneSort(expr.left, expr.right)
    assertDisjoint(l, r)
}

internal fun Lowering.assertSetEq(expr: SetEq) {
    val (l, r) = layoutsOfOneSort(expr.left, expr.right)
    assertSetEquality(l, r)
}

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
    val live = liveValues(sorted, dom)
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
        if (dom.min >= lo && dom.max <= hi) return trueLit()
        runLits.add(reifyInInterval(x, dom, lo, hi))
        i++
    }
    return if (runLits.size == 1) runLits[0] else tseitinOr(runLits)
}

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
    val target = Lit.make(newBoolVar(), true)
    postMembership(materializeIntVar(lifted), layout, target)
    return target
}

internal fun Lowering.reifySetNominalIn(expr: SetNominalIn): Int = nominalMembership(expr) ?: falseLit()

internal fun Lowering.reifySetSubsetOf(expr: SetSubsetOf): Int = reifyRelation(expr.left, expr.right) { l, r, holds ->
    reifySubset(l, r, holds)
}

internal fun Lowering.reifySetDisjoint(expr: SetDisjoint): Int = reifyRelation(expr.left, expr.right) { l, r, holds ->
    reifyDisjoint(l, r, holds)
}

internal fun Lowering.reifySetEq(expr: SetEq): Int = reifyRelation(expr.left, expr.right) { l, r, holds ->
    reifySetEquality(l, r, holds)
}

private inline fun Lowering.reifyRelation(
    left: SetExpr,
    right: SetExpr,
    reify: (left: SetLayout, right: SetLayout, holds: Int) -> Unit,
): Int {
    val (l, r) = layoutsOfOneSort(left, right)
    return Lit.make(newBoolVar(), positive = true).also { reify(l, r, it) }
}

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
