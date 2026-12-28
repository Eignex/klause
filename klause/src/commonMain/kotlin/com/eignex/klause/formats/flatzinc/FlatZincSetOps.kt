package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.addClause
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.lowering.forEachMember
import com.eignex.klause.lowering.literal
import com.eignex.klause.model.PbOp
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

internal fun FlatZincCompiler.emitArraySetElement(c: FznConstraint, varArray: Boolean) =
    emitSetSelection(c, varArray)

internal fun FlatZincCompiler.emitAllDisjoint(c: FznConstraint) {
    expectArity(c, 1)
    emitAllDisjoint(resolveSetVarArray(c.args[0]))
}

private fun FlatZincCompiler.emitAllDisjoint(sets: List<SetLayout>) {
    if (sets.size < 2) return
    val bucketByElement = MutableIntIntMap()
    val literalsByElement = ArrayList<IntArrayList>()
    for (set in sets) {
        set.forEachMember { element, lit ->
            val bucket = bucketByElement.getOrDefault(element, -1)
            if (bucket >= 0) {
                literalsByElement[bucket].add(lit)
            } else {
                bucketByElement.put(element, literalsByElement.size)
                literalsByElement.add(IntArrayList().also { it.add(lit) })
            }
        }
    }
    for (literals in literalsByElement) {
        if (literals.size >= 2) {
            factors.add(Cardinality.atMostOne(literals.toIntArray()))
        }
    }
}

// The indicators for [element] in the sets that can hold it.
private fun membershipLiterals(sets: List<SetLayout>, element: Int): IntArray =
    sets.mapNotNull { it.literal(element) }.toIntArray()

internal fun FlatZincCompiler.emitSetPartitionInto(c: FznConstraint) {
    expectArity(c, 2)
    val sets = resolveSetVarArray(c.args[0])
    emitAllDisjoint(sets)
    val uExpr = c.args[1]
    val universe: IntArray = if (uExpr is FznExpr.Ident && setVarsByName.containsKey(uExpr.name)) {
        val u = setVarsByName.getValue(uExpr.name).layout
        u.forEachMember { e, inU ->
            val parts = membershipLiterals(sets, e)
            addClause(Lit.negate(inU), *parts)
            for (part in parts) addClause(Lit.negate(part), inU)
        }
        u.universe
    } else {
        val uniq = resolveSetLiteral(uExpr)
        for (e in uniq) {
            val parts = membershipLiterals(sets, e)
            if (parts.isEmpty()) {
                postFalseFactor()
            } else {
                factors.add(Clause(parts))
            }
        }
        uniq
    }
    for (s in sets) {
        s.forEachMember { e, inS -> if (universe.binarySearchInt(e) < 0) addClause(Lit.negate(inS)) }
    }
}

internal fun FlatZincCompiler.emitSetCard(c: FznConstraint) {
    expectArity(c, 2)
    val s = resolveSetVar(c.args[0])
    when (val nExpr = c.args[1]) {
        is FznExpr.IntLit -> {
            val coeffs = LongArray(s.indicatorBoolIds.size) { 1L }
            val lits = IntArray(s.indicatorBoolIds.size) { Lit.make(s.indicatorBoolIds[it], true) }
            factors.add(
                PseudoBoolean(
                    coeffs,
                    lits,
                    PbOp.EQ,
                    nExpr.value,
                ),
            )
        }

        is FznExpr.Ident -> {
            val nVar = resolveIntVar(nExpr)
            val channels = IntArray(s.indicatorBoolIds.size) { i ->
                val ch = newInt(0L, 1L)
                channelBoolTo01(factors, s.indicatorBoolIds[i], ch)
                ch
            }
            val coefs = IntArray(channels.size + 1) { if (it < channels.size) 1 else -1 }
            val vars = IntArray(channels.size + 1) { if (it < channels.size) channels[it] else nVar }
            factors.add(Linear(coefs, vars, LinearOp.EQ, 0))
        }

        else -> failHere("set_card: second arg must be int var or constant, got ${nExpr::class.simpleName}")
    }
}

internal fun FlatZincCompiler.emitSetOperation(
    c: FznConstraint,
    define: FlatZincCompiler.(left: SetLayout, right: SetLayout, result: SetLayout) -> Unit,
) {
    expectArity(c, 3)
    define(resolveSetVar(c.args[0]), resolveSetVar(c.args[1]), resolveSetVar(c.args[2]))
}
