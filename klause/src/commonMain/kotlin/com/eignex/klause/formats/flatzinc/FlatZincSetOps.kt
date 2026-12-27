package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.channelBoolTo01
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

private fun FlatZincCompiler.emitAllDisjoint(sets: List<SetVarLayout>) {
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

internal inline fun SetVarLayout.forEachMember(action: (element: Int, literal: Int) -> Unit) {
    for (i in elements.indices) action(elements[i], Lit.make(indicatorBoolIds[i], true))
}

// Null when [element] is outside the universe, so never a member.
internal fun SetVarLayout.literal(element: Int): Int? =
    layout.indexOf(element).takeIf { it >= 0 }?.let { Lit.make(indicatorBoolIds[it], true) }

internal fun FlatZincCompiler.addClause(vararg literals: Int) {
    factors.add(Clause(literals))
}

// A null literal is false and drops out. The caller posts no clause that holds because one is false.
internal fun FlatZincCompiler.addKnownClause(vararg literals: Int?) {
    factors.add(Clause(literals.filterNotNull().toIntArray()))
}

// The indicators for [element] in the sets that can hold it.
private fun membershipLiterals(sets: List<SetVarLayout>, element: Int): IntArray =
    sets.mapNotNull { it.literal(element) }.toIntArray()

// left ↔ right.
internal fun FlatZincCompiler.addEquivalence(left: Int, right: Int) {
    addClause(Lit.negate(left), right)
    addClause(left, Lit.negate(right))
}

// Elements of [set] outside [container]'s universe are never selected.
internal fun FlatZincCompiler.excludeOutside(set: SetVarLayout, container: SetVarLayout) {
    set.forEachMember { e, inSet -> if (container.literal(e) == null) addClause(Lit.negate(inSet)) }
}

internal fun FlatZincCompiler.emitSetPartitionInto(c: FznConstraint) {
    expectArity(c, 2)
    val sets = resolveSetVarArray(c.args[0])
    emitAllDisjoint(sets)
    val uExpr = c.args[1]
    val universe: IntArray = if (uExpr is FznExpr.Ident && setVarsByName.containsKey(uExpr.name)) {
        val u = setVarsByName.getValue(uExpr.name)
        u.forEachMember { e, inU ->
            val parts = membershipLiterals(sets, e)
            addClause(Lit.negate(inU), *parts)
            for (part in parts) addClause(Lit.negate(part), inU)
        }
        u.elements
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

// r ↔ (S = T).
internal fun FlatZincCompiler.emitSetEqChannel(s: SetVarLayout, t: SetVarLayout, r: Int) {
    val auxes = IntArrayList()
    fun newAux() = Lit.make(newBool(), true).also { auxes.add(it) }
    s.forEachMember { e, inS ->
        val inT = t.literal(e)
        val aux = newAux()
        if (inT == null) {
            addEquivalence(aux, Lit.negate(inS))
        } else {
            addClause(inS, inT, aux)
            addClause(inS, Lit.negate(inT), Lit.negate(aux))
            addClause(Lit.negate(inS), inT, Lit.negate(aux))
            addClause(Lit.negate(inS), Lit.negate(inT), aux)
        }
    }
    t.forEachMember { e, inT -> if (s.literal(e) == null) addEquivalence(newAux(), Lit.negate(inT)) }
    reifyAndOfLits(auxes.toIntArray(), r)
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

internal fun FlatZincCompiler.emitSetUnion(c: FznConstraint) {
    expectArity(c, 3)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val u = resolveSetVar(c.args[2])
    val inputs = listOf(s, t)
    u.forEachMember { e, inU ->
        val parts = membershipLiterals(inputs, e)
        when (parts.size) {
            0 -> addClause(Lit.negate(inU))

            1 -> addEquivalence(parts[0], inU)

            else -> {
                for (part in parts) addClause(Lit.negate(part), inU)
                addClause(Lit.negate(inU), *parts)
            }
        }
    }
    excludeOutside(s, u)
    excludeOutside(t, u)
}

internal fun FlatZincCompiler.emitSetIntersect(c: FznConstraint) {
    expectArity(c, 3)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val u = resolveSetVar(c.args[2])
    u.forEachMember { e, inU ->
        val inS = s.literal(e)
        val inT = t.literal(e)
        if (inS != null && inT != null) {
            addClause(Lit.negate(inU), inS)
            addClause(Lit.negate(inU), inT)
            addClause(Lit.negate(inS), Lit.negate(inT), inU)
        } else {
            addClause(Lit.negate(inU))
        }
    }
    s.forEachMember { e, inS ->
        val inT = t.literal(e)
        if (inT != null && u.literal(e) == null) addClause(Lit.negate(inS), Lit.negate(inT))
    }
}

internal fun FlatZincCompiler.emitSetDiff(c: FznConstraint) {
    expectArity(c, 3)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val u = resolveSetVar(c.args[2])
    u.forEachMember { e, inU ->
        val inS = s.literal(e)
        val inT = t.literal(e)
        when {
            inS == null -> addClause(Lit.negate(inU))

            inT == null -> addEquivalence(inS, inU)

            else -> {
                addClause(Lit.negate(inU), inS)
                addClause(Lit.negate(inU), Lit.negate(inT))
                addClause(Lit.negate(inS), inT, inU)
            }
        }
    }
    s.forEachMember { e, inS -> if (u.literal(e) == null) addKnownClause(Lit.negate(inS), t.literal(e)) }
}
