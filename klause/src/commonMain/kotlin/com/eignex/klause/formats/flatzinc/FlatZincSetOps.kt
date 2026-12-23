package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.model.PbOp
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList

internal fun FlatZincCompiler.emitArraySetElement(c: FznConstraint, varArray: Boolean) =
    emitSetSelection(c, varArray)

internal fun FlatZincCompiler.emitAllDisjoint(c: FznConstraint) {
    expectArity(c, 1)
    val sets = resolveSetVarArray(c.args[0])
    for (i in sets.indices) {
        for (j in i + 1 until sets.size) {
            val a = sets[i]
            val b = sets[j]
            for (ai in a.elements.indices) {
                val bi = b.layout.indexOf(a.elements[ai])
                if (bi >= 0) addClause(Lit.make(a.indicatorBoolIds[ai], false), Lit.make(b.indicatorBoolIds[bi], false))
            }
        }
    }
}

private fun FlatZincCompiler.addClause(vararg literals: Int) {
    factors.add(Clause(literals))
}

// The indicators for [element] in the sets that can hold it.
private fun membershipLiterals(sets: List<SetVarLayout>, element: Int): IntArray {
    val literals = IntArrayList()
    for (s in sets) {
        val index = s.layout.indexOf(element)
        if (index >= 0) literals.add(Lit.make(s.indicatorBoolIds[index], true))
    }
    return literals.toIntArray()
}

// left ↔ right.
private fun FlatZincCompiler.addEquivalence(left: Int, right: Int) {
    addClause(Lit.negate(left), right)
    addClause(left, Lit.negate(right))
}

// Elements of [set] outside [container]'s universe are never selected.
private fun FlatZincCompiler.excludeOutside(set: SetVarLayout, container: SetVarLayout) {
    for (i in set.elements.indices) {
        if (container.layout.indexOf(set.elements[i]) < 0) addClause(Lit.make(set.indicatorBoolIds[i], false))
    }
}

internal fun FlatZincCompiler.emitSetPartitionInto(c: FznConstraint) {
    expectArity(c, 2)
    val sets = resolveSetVarArray(c.args[0])
    emitAllDisjoint(FznConstraint("all_disjoint", listOf(c.args[0]), emptyList()))
    val uExpr = c.args[1]
    val universe: IntArray = if (uExpr is FznExpr.Ident && setVarsByName.containsKey(uExpr.name)) {
        val u = setVarsByName.getValue(uExpr.name)
        for (i in u.elements.indices) {
            val uBit = u.indicatorBoolIds[i]
            val parts = membershipLiterals(sets, u.elements[i])
            addClause(Lit.make(uBit, false), *parts)
            for (part in parts) addClause(Lit.negate(part), Lit.make(uBit, true))
        }
        u.elements
    } else {
        val uniq = resolveSetLiteral(uExpr)
        for (e in uniq) {
            val parts = membershipLiterals(sets, e)
            if (parts.isEmpty()) {
                failHere("set_partition_into: element $e in U has no set containing it")
            }
            factors.add(Clause(parts))
        }
        uniq
    }
    for (s in sets) {
        for (i in s.elements.indices) {
            if (universe.binarySearchInt(s.elements[i]) < 0) addClause(Lit.make(s.indicatorBoolIds[i], false))
        }
    }
}

// r ↔ (S = T).
internal fun FlatZincCompiler.emitSetEqChannel(s: SetVarLayout, t: SetVarLayout, r: Int) {
    val auxes = IntArrayList()
    fun newAux() = Lit.make(newBool(), true).also { auxes.add(it) }
    for (i in s.elements.indices) {
        val inS = Lit.make(s.indicatorBoolIds[i], true)
        val tIdx = t.layout.indexOf(s.elements[i])
        val aux = newAux()
        if (tIdx < 0) {
            addEquivalence(aux, Lit.negate(inS))
        } else {
            val inT = Lit.make(t.indicatorBoolIds[tIdx], true)
            addClause(inS, inT, aux)
            addClause(inS, Lit.negate(inT), Lit.negate(aux))
            addClause(Lit.negate(inS), inT, Lit.negate(aux))
            addClause(Lit.negate(inS), Lit.negate(inT), aux)
        }
    }
    for (i in t.elements.indices) {
        if (s.layout.indexOf(t.elements[i]) < 0) addEquivalence(newAux(), Lit.make(t.indicatorBoolIds[i], false))
    }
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
    for (i in u.elements.indices) {
        val inU = Lit.make(u.indicatorBoolIds[i], true)
        val parts = membershipLiterals(inputs, u.elements[i])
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
    for (i in u.elements.indices) {
        val e = u.elements[i]
        val uBit = u.indicatorBoolIds[i]
        val sIdx = s.layout.indexOf(e)
        val tIdx = t.layout.indexOf(e)
        if (sIdx >= 0 && tIdx >= 0) {
            val sBit = s.indicatorBoolIds[sIdx]
            val tBit = t.indicatorBoolIds[tIdx]
            addClause(Lit.make(uBit, false), Lit.make(sBit, true))
            addClause(Lit.make(uBit, false), Lit.make(tBit, true))
            addClause(Lit.make(sBit, false), Lit.make(tBit, false), Lit.make(uBit, true))
        } else {
            addClause(Lit.make(uBit, false))
        }
    }
    for (i in s.elements.indices) {
        val element = s.elements[i]
        if (u.layout.indexOf(element) >= 0) continue
        val tIdx = t.layout.indexOf(element)
        if (tIdx >= 0) addClause(Lit.make(s.indicatorBoolIds[i], false), Lit.make(t.indicatorBoolIds[tIdx], false))
    }
}

internal fun FlatZincCompiler.emitSetDiff(c: FznConstraint) {
    expectArity(c, 3)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val u = resolveSetVar(c.args[2])
    for (i in u.elements.indices) {
        val e = u.elements[i]
        val inU = Lit.make(u.indicatorBoolIds[i], true)
        val sIdx = s.layout.indexOf(e)
        if (sIdx < 0) {
            addClause(Lit.negate(inU))
            continue
        }
        val inS = Lit.make(s.indicatorBoolIds[sIdx], true)
        val tIdx = t.layout.indexOf(e)
        if (tIdx < 0) {
            addEquivalence(inS, inU)
        } else {
            val inT = Lit.make(t.indicatorBoolIds[tIdx], true)
            addClause(Lit.negate(inU), inS)
            addClause(Lit.negate(inU), Lit.negate(inT))
            addClause(Lit.negate(inS), inT, inU)
        }
    }
    for (i in s.elements.indices) {
        val e = s.elements[i]
        if (u.layout.indexOf(e) >= 0) continue
        val notS = Lit.make(s.indicatorBoolIds[i], false)
        val tIdx = t.layout.indexOf(e)
        val lits = if (tIdx >= 0) {
            intArrayOf(notS, Lit.make(t.indicatorBoolIds[tIdx], true))
        } else {
            intArrayOf(notS)
        }
        factors.add(Clause(lits))
    }
}
