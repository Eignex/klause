package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.addClause
import com.eignex.klause.lowering.forEachMember
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.reifyOrOfLits
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr
import com.eignex.util.collections.IntArrayList

internal fun FlatZincCompiler.emitSetSelection(constraint: FznConstraint, variableArray: Boolean) {
    expectArity(constraint, 3)
    val index = resolveIntVar(constraint.args[0])
    val rows = selectionRows(constraint.args[1], variableArray)
    val constantResult = tryResolveCompactSet(constraint.args[2])
    val result = if (constantResult == null) resolveSetVar(constraint.args[2]) else null
    val supports = result?.let { SelectionSupports(it) }
    val choices = IntArrayList()
    for ((i, row) in rows.withIndex()) {
        val constant = if (variableArray) tryResolveCompactSet(row) else resolveCompactSet(row)
        val layout = if (constant == null) resolveSetVar(row) else null
        val position = i + 1
        if (position.toLong() !in intDomains[index]) continue
        if (constantResult != null) {
            if (constant != null && constant != constantResult) continue
            if (layout != null && !constantResult.fits(layout)) continue
        } else if (constant != null && !constant.fits(checkNotNull(result))) {
            continue
        }
        val selected = reifyLinear(intArrayOf(1), intArrayOf(index), LinearOp.EQ, position)
        choices.add(selected)
        when {
            constantResult != null -> layout?.forEachMember { value, member ->
                addClause(Lit.negate(selected), if (value.toLong() in constantResult) member else Lit.negate(member))
            }
            constant != null -> checkNotNull(supports).addConstant(constant, selected)
            else -> checkNotNull(supports).addVariable(this, checkNotNull(layout), selected)
        }
    }
    if (choices.isEmpty()) return postFalseFactor()
    factors.add(Clause(choices.toIntArray()))
    supports?.bind(this)
}

private fun FlatZincCompiler.selectionRows(argument: FznExpr, variableArray: Boolean): List<FznExpr> = when (argument) {
    is FznExpr.ArrayLit -> argument.elements
    is FznExpr.Ident -> {
        val array = arrays[argument.name] ?: failHere("unknown set array `${argument.name}`")
        if (array !is FlatZincArray.IntSetParam && !(variableArray && array is FlatZincArray.SetVars)) {
            failHere("`${argument.name}` is not a compatible set array")
        }
        List(array.length) { FznExpr.ArrayAccess(argument.name, it + 1) }
    }
    else -> failHere("expected an array of sets")
}

// A run fits exactly when both endpoints exist and there are no gaps between their positions.
private fun FlatZincIntSet.fits(layout: SetLayout): Boolean {
    for (i in starts.indices) {
        if (starts[i] < Int.MIN_VALUE || ends[i] > Int.MAX_VALUE) return false
        val first = layout.indexOf(starts[i].toInt())
        val last = layout.indexOf(ends[i].toInt())
        if (first < 0 || last.toLong() - first != ends[i] - starts[i]) return false
    }
    return true
}

private class SelectionSupports(private val result: SetLayout) {
    private val members = arrayOfNulls<MutableList<Int>>(result.size)
    private val starts = mutableMapOf<Int, MutableList<Int>>()
    private val stops = mutableMapOf<Int, MutableList<Int>>()

    private fun add(position: Int, support: Int) {
        val bucket = members[position] ?: ArrayList<Int>().also { members[position] = it }
        bucket.add(support)
    }

    fun addConstant(set: FlatZincIntSet, selected: Int) {
        for (i in set.starts.indices) {
            val first = result.indexOf(set.starts[i].toInt())
            if (set.starts[i] == set.ends[i]) {
                add(first, selected)
            } else {
                val last = result.indexOf(set.ends[i].toInt())
                starts.getOrPut(first) { ArrayList() }.add(selected)
                stops.getOrPut(last + 1) { ArrayList() }.add(selected)
            }
        }
    }

    fun addVariable(compiler: FlatZincCompiler, row: SetLayout, selected: Int) {
        row.forEachMember { value, member ->
            val position = result.indexOf(value)
            if (position < 0) compiler.addClause(Lit.negate(selected), Lit.negate(member))
            else add(position, compiler.tseitinAnd(listOf(selected, member)))
        }
    }

    // Only the selected row can contribute. Its interval stays active until its end event.
    fun bind(compiler: FlatZincCompiler) {
        var active: Int? = null
        for (i in members.indices) {
            val ending = stops[i]
            if (ending != null && active != null) {
                active = compiler.tseitinAnd(listOf(active, Lit.negate(compiler.tseitinOr(ending))))
            }
            val starting = starts[i]
            if (starting != null) {
                if (active != null) starting.add(active)
                active = compiler.tseitinOr(starting)
            }
            if (active != null) add(i, active)
            val target = Lit.make(result.indicatorBoolIds[i], true)
            val sources = members[i]
            if (sources == null) compiler.addClause(Lit.negate(target))
            else compiler.reifyOrOfLits(sources.toIntArray(), target)
        }
    }
}
