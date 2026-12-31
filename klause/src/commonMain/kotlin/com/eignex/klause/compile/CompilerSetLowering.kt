package com.eignex.klause.compile

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.assertDifference
import com.eignex.klause.lowering.assertInInterval
import com.eignex.klause.lowering.postSetMembership
import com.eignex.klause.lowering.reifyAndOfLits
import com.eignex.klause.lowering.reifyInInterval
import com.eignex.klause.lowering.reifyOrOfLits
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolLiteral
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.Or
import com.eignex.klause.model.SetDiff
import com.eignex.klause.model.SetExpr
import com.eignex.klause.model.SetIn
import com.eignex.klause.model.SetIntersect
import com.eignex.klause.model.SetLiteral
import com.eignex.klause.model.SetNominalIn
import com.eignex.klause.model.SetNominalLiteral
import com.eignex.klause.model.SetRef
import com.eignex.klause.model.SetUnion
import com.eignex.klause.util.IdentityKey
import com.eignex.util.collections.LongArrayList

internal enum class SetSort {
    INT,
    NOMINAL,
}

internal data class SetMembership(val intersection: Boolean, val indicators: List<Int>)

internal class MaterializedSet(val layout: SetLayout, val sort: SetSort)

private fun requireSameSort(left: MaterializedSet, right: MaterializedSet) {
    require(left.sort == right.sort) { "cannot mix integer and nominal sets" }
}

internal fun Lowering.materializeSet(expr: SetExpr): MaterializedSet =
    materializedSets.getOrPut(IdentityKey(expr)) { defineSet(expr) }

private fun Lowering.defineSet(expr: SetExpr): MaterializedSet = when (expr) {
    is SetRef -> {
        val layout = setLayouts[expr.name]
            ?: error("Unknown set variable '${expr.name}'")
        val sort = if (expr.name in setLabelOrder) SetSort.NOMINAL else SetSort.INT
        MaterializedSet(layout, sort)
    }

    is SetLiteral -> MaterializedSet(pinnedSetLayout(expr.elements), SetSort.INT)

    is SetNominalLiteral -> MaterializedSet(pinnedSetLayout(expr.labels.map(::nominalLabelId)), SetSort.NOMINAL)

    is SetUnion, is SetIntersect -> combineSets(expr)

    is SetDiff -> {
        val left = materializeSet(expr.left)
        val right = materializeSet(expr.right)
        requireSameSort(left, right)
        val layout = newSetLayout(left.layout.universe)
        assertDifference(left.layout, right.layout, layout)
        MaterializedSet(layout, left.sort)
    }
}

internal fun Lowering.newSetLayout(universe: IntArray): SetLayout =
    SetLayout(universe, IntArray(universe.size) { newBool() })

private fun Lowering.pinnedSetLayout(members: List<Int>): SetLayout =
    newSetLayout(members.distinct().sorted().toIntArray()).also { layout ->
        for (id in layout.indicatorBoolIds) factors += Clause(intArrayOf(Lit.make(id, positive = true)))
    }

private fun Lowering.combineSets(root: SetExpr): MaterializedSet {
    val intersection = root is SetIntersect
    val operands = setOperands(root, intersection)
    val first = operands.first()
    val members = HashMap<Int, MutableList<Int>>()
    for (operand in operands) {
        requireSameSort(first, operand)
        val layout = operand.layout
        for (i in layout.universe.indices) {
            members.getOrPut(layout.universe[i]) { mutableListOf() }.add(layout.indicatorBoolIds[i])
        }
    }

    // Every layout has unique members. Count operands before collapsing aliases of the same indicator.
    val universe = members.keys.filter { !intersection || members.getValue(it).size == operands.size }.toIntArray()
    universe.sort()
    val indicators = IntArray(universe.size) { i ->
        val inputs = members.getValue(universe[i])
        if (inputs.size == 1) inputs.single() else combineMembership(inputs.distinct(), intersection)
    }
    return MaterializedSet(SetLayout(universe, indicators), first.sort)
}

private fun Lowering.setOperands(root: SetExpr, intersection: Boolean): List<MaterializedSet> {
    val operands = mutableListOf<MaterializedSet>()
    val pending = ArrayDeque<SetExpr>()
    val seen = HashSet<IdentityKey>()
    pending.addLast(root)
    while (pending.isNotEmpty()) {
        val node = pending.removeLast()
        val key = IdentityKey(node)
        if (!seen.add(key)) continue
        val cached = materializedSets[key]
        when {
            cached != null -> operands.add(cached)
            intersection && node is SetIntersect -> {
                pending.addLast(node.right)
                pending.addLast(node.left)
            }
            !intersection && node is SetUnion -> {
                pending.addLast(node.right)
                pending.addLast(node.left)
            }
            else -> operands.add(materializeSet(node))
        }
    }
    return operands
}

private fun Lowering.combineMembership(inputs: List<Int>, intersection: Boolean): Int {
    if (inputs.size == 1) return inputs.single()
    return setMemberships.getOrPut(SetMembership(intersection, inputs)) {
        val lits = IntArray(inputs.size) { Lit.make(inputs[it], true) }
        val id = newBool()
        val result = Lit.make(id, true)
        if (intersection) reifyAndOfLits(lits, result) else reifyOrOfLits(lits, result)
        id
    }
}

internal fun Lowering.layoutsOfOneSort(left: SetExpr, right: SetExpr): Pair<SetLayout, SetLayout> {
    val l = materializeSet(left)
    val r = materializeSet(right)
    requireSameSort(l, r)
    return l.layout to r.layout
}

// The indicator of the label, or null when a computed set cannot hold it.
internal fun Lowering.nominalMembership(expr: SetNominalIn): Int? {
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

private fun Lowering.lowerLiteralMembership(elem: IntExpr, set: SetLiteral, reified: Boolean): Int {
    val sorted = set.elements.distinct().sorted()
    val lifted = lift(elem)
    if (lifted is IntLit) return lowerTruth(lifted.value in sorted, reified)
    if (sorted.isEmpty()) return lowerTruth(false, reified)
    if (!canMaterializeFiniteIntTerm(lifted)) {
        return lowerExpanded(orOf(sorted.map { IntCompare(lifted, IntCmpOp.EQ, IntLit(it)) }), reified)
    }
    val x = materializeIntVar(lifted)
    val dom = intDomains[x]
    val live = liveValues(sorted, dom)
    if (live.isEmpty()) return lowerTruth(false, reified)
    if (reified) return reifyRuns(x, dom, live)
    val lo = live[0]
    val hi = live[live.size - 1]
    if (hi - lo == (live.size - 1).toLong()) {
        assertInInterval(x, dom, lo, hi)
    } else {
        factors += Table(intArrayOf(x), live.toLongArray())
    }
    return Lit.NONE
}

private fun Lowering.reifyRuns(x: Int, dom: IntDomain, live: LongArrayList): Int {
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

internal fun Lowering.lowerSetIn(expr: SetIn, reified: Boolean): Int {
    if (expr.set is SetLiteral) return lowerLiteralMembership(expr.elem, expr.set, reified)
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.INT) {
        "integer membership requires an integer set; use `label inSet ...` for nominal sets"
    }
    val layout = set.layout
    if (layout.size == 0) return lowerTruth(false, reified)
    val lifted = lift(expr.elem)
    if (lifted is IntLit) {
        val idx = layout.indexOf(lifted.value)
        if (idx < 0) return lowerTruth(false, reified)
        return Lit.make(layout.indicatorBoolIds[idx], positive = true)
    }
    if (!canMaterializeFiniteIntTerm(lifted)) return lowerExpanded(membershipDisjunction(lifted, layout), reified)
    val target = if (reified) Lit.make(newBool(), true) else null
    val x = materializeIntVar(lifted)
    postSetMembership(
        x, intDomains[x], layout, target,
        view = { setIndicatorIntVar(Lit.variable(it)) },
        column = { lo, hi -> if (lo == hi) constIntVar(lo) else newIntVar(IntDomain(lo, hi)) },
    )
    return target ?: Lit.NONE
}

internal inline fun Lowering.lowerSetRelation(
    left: SetExpr,
    right: SetExpr,
    reified: Boolean,
    assertRelation: (SetLayout, SetLayout) -> Unit,
    reify: (SetLayout, SetLayout, Int) -> Unit,
): Int {
    val (l, r) = layoutsOfOneSort(left, right)
    if (reified) return Lit.make(newBool(), true).also { reify(l, r, it) }
    assertRelation(l, r)
    return Lit.NONE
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
