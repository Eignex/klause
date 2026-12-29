package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.addClause
import com.eignex.klause.lowering.forEachMember
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntArrayList

internal fun FlatZincCompiler.emitArraySetElement(c: FznConstraint, varArray: Boolean) =
    emitSetSelection(c, varArray)

internal fun FlatZincCompiler.emitAllDisjoint(c: FznConstraint) {
    expectArity(c, 1)
    val sets = resolveSetVarArray(c.args[0])
    if (sets.size < 2) return
    for (literals in membershipBuckets(sets).values) {
        if (literals.size >= 2) factors.add(Cardinality.atMostOne(literals.toIntArray()))
    }
}

private fun membershipBuckets(sets: List<SetLayout>): MutableMap<Int, IntArrayList> {
    val buckets = linkedMapOf<Int, IntArrayList>()
    for (set in sets) {
        set.forEachMember { element, lit -> buckets.getOrPut(element) { IntArrayList() }.add(lit) }
    }
    return buckets
}

internal fun FlatZincCompiler.emitSetPartitionInto(c: FznConstraint) {
    expectArity(c, 2)
    val buckets = membershipBuckets(resolveSetVarArray(c.args[0]))
    val constant = tryResolveCompactSet(c.args[1])
    if (constant != null) {
        var covered = 0L
        for ((element, literals) in buckets) {
            if (element.toLong() in constant) {
                factors.add(Cardinality.exactlyOne(literals.toIntArray()))
                covered++
            } else {
                factors.add(Cardinality(literals.toIntArray(), min = 0, max = 0))
            }
        }
        if (constant.sizeOrNull(covered) != covered) postFalseFactor()
        return
    }
    val union = resolveSetVar(c.args[1])
    union.forEachMember { element, inUnion ->
        val parts = buckets.remove(element)
        if (parts == null) {
            addClause(Lit.negate(inUnion))
        } else {
            // Sum(parts) = inUnion, including repeated positions of the same part.
            parts.add(Lit.negate(inUnion))
            factors.add(Cardinality.exactlyOne(parts.toIntArray()))
        }
    }
    for (outside in buckets.values) factors.add(Cardinality(outside.toIntArray(), min = 0, max = 0))
}

internal fun FlatZincCompiler.emitSetCard(c: FznConstraint) {
    expectArity(c, 2)
    val s = resolveSetVar(c.args[0])
    val lits = IntArray(s.indicatorBoolIds.size) { Lit.make(s.indicatorBoolIds[it], true) }
    when (val nExpr = c.args[1]) {
        is FznExpr.IntLit ->
            factors.add(PseudoBoolean(LongArray(lits.size) { 1L }, lits, PbOp.EQ, nExpr.value))

        is FznExpr.Ident -> {
            val nVar = resolveIntVar(nExpr)
            val channels = channelBoolsToInts(lits)
            val coefs = IntArray(channels.size + 1) { if (it < channels.size) 1 else -1 }
            factors.add(Linear(coefs, channels + nVar, LinearOp.EQ, 0))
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
