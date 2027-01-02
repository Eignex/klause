package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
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

// Sorted input may contain repeated values, including Long.MAX_VALUE.
@InternalKlauseApi
inline fun forEachSetRun(size: Int, value: (Int) -> Long, emit: (Long, Long) -> Unit) {
    if (size == 0) return
    var lo = value(0)
    var hi = lo
    for (i in 1 until size) {
        val next = value(i)
        if (next == hi) continue
        if (hi == Long.MAX_VALUE || next != hi + 1L) {
            emit(lo, hi)
            lo = next
        }
        hi = next
    }
    emit(lo, hi)
}

// A domain is available for a materialized variable. An affine term may exceed Long on either side.
@InternalKlauseApi
inline fun assertInterval(lo: Long, hi: Long, domain: IntDomain? = null, post: (LinearOp, Long) -> Unit) {
    if (lo == hi) return post(LinearOp.EQ, lo)
    if (domain == null || lo > domain.min) post(LinearOp.GE, lo)
    if (domain == null || hi < domain.max) post(LinearOp.LE, hi)
}

@InternalKlauseApi
inline fun CnfLowering.intervalLiteral(
    lo: Long,
    hi: Long,
    domain: IntDomain? = null,
    target: Int? = null,
    row: (LinearOp, Long, Int?) -> Int,
): Int = when {
    lo == hi -> row(LinearOp.EQ, lo, target)
    domain != null && lo <= domain.min -> row(LinearOp.LE, hi, target)
    domain != null && hi >= domain.max -> row(LinearOp.GE, lo, target)
    else -> {
        val ends = listOf(row(LinearOp.GE, lo, null), row(LinearOp.LE, hi, null))
        tseitinAnd(ends, target ?: Lit.make(newBool(), true))
    }
}

@InternalKlauseApi
fun CnfLowering.reifyInInterval(x: Int, domain: IntDomain?, lo: Long, hi: Long, target: Int? = null): Int =
    intervalLiteral(lo, hi, domain, target) { op, bound, output ->
        val lit = output ?: Lit.make(newBool(), true)
        factors.add(Linear.reified(lit, longArrayOf(1L), intArrayOf(x), op, bound))
        lit
    }

@InternalKlauseApi
fun CnfLowering.assertInInterval(x: Int, domain: IntDomain, lo: Long, hi: Long) =
    assertInterval(lo, hi, domain) { op, bound -> factors.add(Linear(longArrayOf(1L), intArrayOf(x), op, bound)) }

@InternalKlauseApi
fun ProblemBuilder.postIntervalMembership(x: Int, starts: LongArray, ends: LongArray, target: Int?) {
    val domain = intDomains[x]
    if (starts.size == 1) {
        if (target == null) assertInInterval(x, domain, starts[0], ends[0])
        else reifyInInterval(x, domain, starts[0], ends[0], target)
        return
    }
    val members = IntArray(starts.size) { reifyInInterval(x, domain, starts[it], ends[it]) }
    if (target == null) factors.add(Cardinality.atLeastOne(members)) else reifyOrOfLits(members, target)
}

@InternalKlauseApi
fun CnfLowering.membershipLiteral(members: List<Int>): Int = when (members.size) {
    0 -> Lit.negate(trueLit())
    1 -> members.single()
    else -> tseitinOr(members)
}
