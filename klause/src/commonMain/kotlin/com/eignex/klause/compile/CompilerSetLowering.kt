package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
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

internal fun Lowering.assertSetIn(expr: SetIn) {
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.INT) {
        "integer membership requires an integer set; use `label inSet ...` for nominal sets"
    }
    val layout = set.layout
    if (layout.size == 0) {
        factors += Clause(intArrayOf())
        return
    }
    // x ∈ S  ≡  ∨_{e ∈ universe(S)} (x = e ∧ S(e))
    val pieces = mutableListOf<BoolExpr>()
    for (i in layout.universe.indices) {
        val e = layout.universe[i]
        val bId = layout.indicatorBoolIds[i]
        pieces += And(
            listOf(
                IntCompare(expr.elem, IntCmpOp.EQ, IntLit(e)),
                indicatorBoolExpr(bId),
            ),
        )
    }
    assertExpr(orOf(pieces))
}

internal fun Lowering.assertSetNominalIn(expr: SetNominalIn) {
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.NOMINAL) {
        "label membership requires a nominal set; use `intVar inSet ...` for integer sets"
    }
    val labelId = nominalSetLabelIds[expr.label]
    val idx = if (labelId != null) set.layout.indexOf(labelId) else -1
    if (idx < 0) {
        val target = expr.set
        if (target is SetRef) {
            throw IllegalArgumentException("label '${expr.label}' not in nominal-set '${target.name}'")
        }
        factors += Clause(intArrayOf())
        return
    }
    factors += Clause(intArrayOf(Lit.make(set.layout.indicatorBoolIds[idx], positive = true)))
}

internal fun Lowering.assertSetSubsetOf(expr: SetSubsetOf) {
    val left = materializeSet(expr.left)
    val right = materializeSet(expr.right)
    requireSameSort(left, right)
    val l = left.layout
    val r = right.layout
    // ∀ e ∈ universe(L): if e ∈ universe(R) then L(e) → R(e), else L(e) = false.
    for (i in l.universe.indices) {
        val v = l.universe[i]
        val ll = Lit.make(l.indicatorBoolIds[i], positive = true)
        val ri = r.indexOf(v)
        if (ri >= 0) {
            val rl = Lit.make(r.indicatorBoolIds[ri], positive = true)
            factors += Clause(intArrayOf(Lit.negate(ll), rl))
        } else {
            factors += Clause(intArrayOf(Lit.negate(ll)))
        }
    }
}

internal fun Lowering.assertSetDisjoint(expr: SetDisjoint) {
    val left = materializeSet(expr.left)
    val right = materializeSet(expr.right)
    requireSameSort(left, right)
    val l = left.layout
    val r = right.layout
    // ∀ e ∈ universe(L) ∩ universe(R): ¬(L(e) ∧ R(e)).
    for (i in l.universe.indices) {
        val v = l.universe[i]
        val ri = r.indexOf(v)
        if (ri < 0) continue
        val ll = Lit.make(l.indicatorBoolIds[i], positive = true)
        val rl = Lit.make(r.indicatorBoolIds[ri], positive = true)
        factors += Clause(intArrayOf(Lit.negate(ll), Lit.negate(rl)))
    }
}

internal fun Lowering.assertSetEq(expr: SetEq) {
    val left = materializeSet(expr.left)
    val right = materializeSet(expr.right)
    requireSameSort(left, right)
    val l = left.layout
    val r = right.layout
    val union = unionUniverse(l.universe, r.universe)
    for (v in union) {
        val li = l.indexOf(v)
        val ri = r.indexOf(v)
        when {
            li >= 0 && ri >= 0 -> {
                val ll = Lit.make(l.indicatorBoolIds[li], positive = true)
                val rl = Lit.make(r.indicatorBoolIds[ri], positive = true)
                factors += Clause(intArrayOf(Lit.negate(ll), rl))
                factors += Clause(intArrayOf(Lit.negate(rl), ll))
            }

            li >= 0 -> {
                factors += Clause(intArrayOf(Lit.negate(Lit.make(l.indicatorBoolIds[li], positive = true))))
            }

            ri >= 0 -> {
                factors += Clause(intArrayOf(Lit.negate(Lit.make(r.indicatorBoolIds[ri], positive = true))))
            }
        }
    }
}

internal fun Lowering.reifySetIn(expr: SetIn): Int {
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.INT) {
        "integer membership requires an integer set; use `label inSet ...` for nominal sets"
    }
    val layout = set.layout
    if (layout.size == 0) return falseLit()
    val pieces = mutableListOf<BoolExpr>()
    for (i in layout.universe.indices) {
        pieces += And(
            listOf(
                IntCompare(expr.elem, IntCmpOp.EQ, IntLit(layout.universe[i])),
                indicatorBoolExpr(layout.indicatorBoolIds[i]),
            ),
        )
    }
    return lowerToLit(orOf(pieces))
}

internal fun Lowering.reifySetNominalIn(expr: SetNominalIn): Int {
    val set = materializeSet(expr.set)
    require(set.sort == SetSort.NOMINAL) {
        "label membership requires a nominal set; use `intVar inSet ...` for integer sets"
    }
    val labelId = nominalSetLabelIds[expr.label]
    val idx = if (labelId != null) set.layout.indexOf(labelId) else -1
    if (idx < 0) {
        val target = expr.set
        if (target is SetRef) {
            throw IllegalArgumentException("label '${expr.label}' not in nominal-set '${target.name}'")
        }
        return falseLit()
    }
    return Lit.make(set.layout.indicatorBoolIds[idx], positive = true)
}

internal fun Lowering.reifySetSubsetOf(expr: SetSubsetOf): Int {
    val left = materializeSet(expr.left)
    val right = materializeSet(expr.right)
    requireSameSort(left, right)
    val l = left.layout
    val r = right.layout
    val pieces = mutableListOf<BoolExpr>()
    for (i in l.universe.indices) {
        val v = l.universe[i]
        val ll = indicatorBoolExpr(l.indicatorBoolIds[i])
        val ri = r.indexOf(v)
        pieces += if (ri >= 0) {
            Or(listOf(Not(ll), indicatorBoolExpr(r.indicatorBoolIds[ri])))
        } else {
            Not(ll)
        }
    }
    return if (pieces.isEmpty()) trueLit() else lowerToLit(andOf(pieces))
}

internal fun Lowering.reifySetDisjoint(expr: SetDisjoint): Int {
    val left = materializeSet(expr.left)
    val right = materializeSet(expr.right)
    requireSameSort(left, right)
    val l = left.layout
    val r = right.layout
    val pieces = mutableListOf<BoolExpr>()
    for (i in l.universe.indices) {
        val v = l.universe[i]
        val ri = r.indexOf(v)
        if (ri < 0) continue
        val ll = indicatorBoolExpr(l.indicatorBoolIds[i])
        val rl = indicatorBoolExpr(r.indicatorBoolIds[ri])
        pieces += Or(listOf(Not(ll), Not(rl)))
    }
    return if (pieces.isEmpty()) {
        trueLit()
    } else {
        lowerToLit(andOf(pieces))
    }
}

internal fun Lowering.reifySetEq(expr: SetEq): Int {
    val left = materializeSet(expr.left)
    val right = materializeSet(expr.right)
    requireSameSort(left, right)
    val l = left.layout
    val r = right.layout
    val union = unionUniverse(l.universe, r.universe)
    val pieces = mutableListOf<BoolExpr>()
    for (v in union) {
        val li = l.indexOf(v)
        val ri = r.indexOf(v)
        pieces += when {
            li >= 0 && ri >= 0 -> Iff(
                indicatorBoolExpr(l.indicatorBoolIds[li]),
                indicatorBoolExpr(r.indicatorBoolIds[ri]),
            )

            li >= 0 -> Not(indicatorBoolExpr(l.indicatorBoolIds[li]))

            ri >= 0 -> Not(indicatorBoolExpr(r.indicatorBoolIds[ri]))

            else -> error("impossible")
        }
    }
    return if (pieces.isEmpty()) trueLit() else lowerToLit(andOf(pieces))
}

internal fun Lowering.liftSetCard(expr: SetCard): IntRef {
    val layout = materializeSet(expr.set).layout
    val n = layout.size
    val aux = newAuxIntVar(IntDomain(0, n.toLong()))
    val auxId = intVarOf(aux)
    // A PB factor cannot equate to an int var, so each indicator is channeled to a 0/1 int first.
    val indicatorIntVars = IntArray(n) { i ->
        val intName = newAuxIntVar(IntDomain(0, 1))
        val id = intVarOf(intName)
        val boolId = layout.indicatorBoolIds[i]
        val auxBool = newBoolVar()
        factors += Linear.reified(
            Lit.make(auxBool, true),
            intArrayOf(1),
            intArrayOf(id),
            LinearOp.EQ,
            1,
        )
        val auxLit = Lit.make(auxBool, positive = true)
        val indLit = Lit.make(boolId, positive = true)
        factors += Clause(intArrayOf(Lit.negate(auxLit), indLit))
        factors += Clause(intArrayOf(Lit.negate(indLit), auxLit))
        id
    }
    val coeffs = IntArray(n + 1) { if (it < n) 1 else -1 }
    val vars = IntArray(n + 1) { if (it < n) indicatorIntVars[it] else auxId }
    factors += Linear(coeffs, vars, LinearOp.EQ, 0)
    return IntRef(aux)
}

// BoolRef resolves by name, so an unnamed indicator gets a synthetic name registered on demand.
private fun Lowering.indicatorBoolExpr(boolId: Int): BoolExpr {
    val name = idToBoolName[boolId]
        ?: run {
            val synth = "__set_ind_$boolId"
            bindBoolName(synth, boolId)
            synth
        }
    return BoolRef(name)
}

private fun andOf(pieces: List<BoolExpr>): BoolExpr = if (pieces.size == 1) pieces[0] else And(pieces)

private fun orOf(pieces: List<BoolExpr>): BoolExpr = if (pieces.size == 1) pieces[0] else Or(pieces)
