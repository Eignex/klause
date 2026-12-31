package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList

@InternalKlauseApi
inline fun SetLayout.forEachMember(action: (element: Int, literal: Int) -> Unit) {
    for (i in universe.indices) action(universe[i], Lit.make(indicatorBoolIds[i], true))
}

// Null when [element] is outside the universe, so never a member.
@InternalKlauseApi
fun SetLayout.literal(element: Int): Int? =
    indexOf(element).takeIf { it >= 0 }?.let { Lit.make(indicatorBoolIds[it], true) }

@InternalKlauseApi
fun CnfLowering.addClause(vararg literals: Int) {
    factors.add(Clause(literals))
}

// A null literal is false and drops out. The caller posts no clause that holds because one is false.
@InternalKlauseApi
fun CnfLowering.addKnownClause(vararg literals: Int?) {
    factors.add(Clause(literals.filterNotNull().toIntArray()))
}

// r ↔ ⋀ lits.
@InternalKlauseApi
fun CnfLowering.reifyAndOfLits(lits: IntArray, r: Int) {
    factors.add(Clause(lits.map { Lit.negate(it) }.toIntArray() + intArrayOf(r)))
    for (l in lits) addClause(Lit.negate(r), l)
}

// r ↔ ⋁ lits.
@InternalKlauseApi
fun CnfLowering.reifyOrOfLits(lits: IntArray, r: Int) {
    addClause(Lit.negate(r), *lits)
    for (l in lits) addClause(Lit.negate(l), r)
}

// Elements of [set] outside [container]'s universe are never selected.
private fun CnfLowering.excludeOutside(set: SetLayout, container: SetLayout) {
    set.forEachMember { e, inSet -> if (container.literal(e) == null) addClause(Lit.negate(inSet)) }
}

@InternalKlauseApi
fun CnfLowering.assertSubset(s: SetLayout, t: SetLayout) {
    s.forEachMember { e, inS -> addKnownClause(Lit.negate(inS), t.literal(e)) }
}

// r ↔ (S ⊆ T).
@InternalKlauseApi
fun CnfLowering.reifySubset(s: SetLayout, t: SetLayout, r: Int) {
    val auxes = IntArrayList(s.size)
    s.forEachMember { e, inS ->
        val inT = t.literal(e)
        val aux = Lit.make(newBool(), true)
        auxes.add(aux)
        if (inT == null) {
            postEquivalence(aux, Lit.negate(inS))
        } else {
            addClause(Lit.negate(aux), Lit.negate(inS), inT)
            addClause(inS, aux)
            addClause(Lit.negate(inT), aux)
        }
    }
    reifyAndOfLits(auxes.toIntArray(), r)
}

@InternalKlauseApi
fun CnfLowering.assertSetEquality(s: SetLayout, t: SetLayout) {
    s.forEachMember { e, inS ->
        val inT = t.literal(e)
        if (inT == null) addClause(Lit.negate(inS)) else postEquivalence(inS, inT)
    }
    excludeOutside(t, s)
}

// r ↔ (S = T).
@InternalKlauseApi
fun CnfLowering.reifySetEquality(s: SetLayout, t: SetLayout, r: Int) {
    val auxes = IntArrayList()
    fun newAux() = Lit.make(newBool(), true).also { auxes.add(it) }
    s.forEachMember { e, inS ->
        val inT = t.literal(e)
        val aux = newAux()
        if (inT == null) {
            postEquivalence(aux, Lit.negate(inS))
        } else {
            addClause(inS, inT, aux)
            addClause(inS, Lit.negate(inT), Lit.negate(aux))
            addClause(Lit.negate(inS), inT, Lit.negate(aux))
            addClause(Lit.negate(inS), Lit.negate(inT), aux)
        }
    }
    t.forEachMember { e, inT -> if (s.literal(e) == null) postEquivalence(newAux(), Lit.negate(inT)) }
    reifyAndOfLits(auxes.toIntArray(), r)
}

@InternalKlauseApi
fun CnfLowering.assertDisjoint(s: SetLayout, t: SetLayout) {
    s.forEachMember { e, inS -> t.literal(e)?.let { addClause(Lit.negate(inS), Lit.negate(it)) } }
}

// r ↔ (S ∩ T = ∅).
@InternalKlauseApi
fun CnfLowering.reifyDisjoint(s: SetLayout, t: SetLayout, r: Int) {
    val shared = IntArrayList()
    s.forEachMember { e, inS -> t.literal(e)?.let { shared.add(tseitinAnd(listOf(inS, it))) } }
    reifyOrOfLits(shared.toIntArray(), Lit.negate(r))
}

// U = S ∪ T.
@InternalKlauseApi
fun CnfLowering.assertUnion(s: SetLayout, t: SetLayout, u: SetLayout) {
    u.forEachMember { e, inU ->
        val inS = s.literal(e)
        val inT = t.literal(e)
        when {
            inS != null && inT != null -> {
                addClause(Lit.negate(inS), inU)
                addClause(Lit.negate(inT), inU)
                addClause(Lit.negate(inU), inS, inT)
            }

            else -> (inS ?: inT)?.let { postEquivalence(it, inU) } ?: addClause(Lit.negate(inU))
        }
    }
    excludeOutside(s, u)
    excludeOutside(t, u)
}

// U = S ∩ T.
@InternalKlauseApi
fun CnfLowering.assertIntersection(s: SetLayout, t: SetLayout, u: SetLayout) {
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

// U = S ∖ T.
@InternalKlauseApi
fun CnfLowering.assertDifference(s: SetLayout, t: SetLayout, u: SetLayout) {
    u.forEachMember { e, inU ->
        val inS = s.literal(e)
        val inT = t.literal(e)
        when {
            inS == null -> addClause(Lit.negate(inU))

            inT == null -> postEquivalence(inS, inU)

            else -> {
                addClause(Lit.negate(inU), inS)
                addClause(Lit.negate(inU), Lit.negate(inT))
                addClause(Lit.negate(inS), inT, inU)
            }
        }
    }
    s.forEachMember { e, inS -> if (u.literal(e) == null) addKnownClause(Lit.negate(inS), t.literal(e)) }
}

// Bounds that [domain] already implies are not posted.
@InternalKlauseApi
fun CnfLowering.assertInInterval(x: Int, domain: IntDomain, lo: Long, hi: Long) {
    if (lo == hi) {
        factors.add(Linear(longArrayOf(1L), intArrayOf(x), LinearOp.EQ, lo))
        return
    }
    if (lo > domain.min) factors.add(Linear(longArrayOf(1L), intArrayOf(x), LinearOp.GE, lo))
    if (hi < domain.max) factors.add(Linear(longArrayOf(1L), intArrayOf(x), LinearOp.LE, hi))
}

@InternalKlauseApi
fun CnfLowering.reifyInInterval(x: Int, domain: IntDomain, lo: Long, hi: Long): Int {
    val (op, bound) = intervalRow(domain, lo, hi) ?: return tseitinAnd(intervalEnds(x, lo, hi))
    return reifyLinear(longArrayOf(1L), intArrayOf(x), op, bound)
}

@InternalKlauseApi
fun CnfLowering.reifyInInterval(x: Int, domain: IntDomain, lo: Long, hi: Long, target: Int) {
    val row = intervalRow(domain, lo, hi)
    if (row == null) tseitinAnd(intervalEnds(x, lo, hi), target)
    else factors.add(Linear.reified(target, longArrayOf(1L), intArrayOf(x), row.first, row.second))
}

// The single row that decides membership of [lo, hi] within [domain], or null when both ends cut it.
private fun intervalRow(domain: IntDomain, lo: Long, hi: Long): Pair<LinearOp, Long>? = when {
    lo == hi -> LinearOp.EQ to lo
    lo <= domain.min -> LinearOp.LE to hi
    hi >= domain.max -> LinearOp.GE to lo
    else -> null
}

private fun CnfLowering.intervalEnds(x: Int, lo: Long, hi: Long): List<Int> = listOf(
    reifyLinear(longArrayOf(1L), intArrayOf(x), LinearOp.GE, lo),
    reifyLinear(longArrayOf(1L), intArrayOf(x), LinearOp.LE, hi),
)
