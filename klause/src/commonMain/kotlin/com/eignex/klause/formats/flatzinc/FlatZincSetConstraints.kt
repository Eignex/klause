package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.addClause
import com.eignex.klause.lowering.addKnownClause
import com.eignex.klause.lowering.assertInInterval
import com.eignex.klause.lowering.assertSetEquality
import com.eignex.klause.lowering.assertSubset
import com.eignex.klause.lowering.literal
import com.eignex.klause.lowering.postEquivalence
import com.eignex.klause.lowering.postSetMembership
import com.eignex.klause.lowering.reifyInInterval
import com.eignex.klause.lowering.reifyOrOfLits
import com.eignex.klause.lowering.reifySetEquality
import com.eignex.klause.lowering.reifySubset
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.LongArrayList

internal fun FlatZincCompiler.resolveSetVar(e: FznExpr): SetLayout = when (e) {
    is FznExpr.Ident -> setVarsByName[e.name]?.layout ?: run {
        val members = resolveSetLiteral(e)
        materialisePinnedSetLayout(e.name, members)
    }

    is FznExpr.ArrayAccess -> when (val arr = arrays[e.name]) {
        is FlatZincArray.SetVars -> arr.layouts[arrayOffset(arr.layouts.size, e.index, e.name)].layout

        is FlatZincArray.IntSetParam -> {
            val set = arr.values[arrayOffset(arr.values.size, e.index, e.name)]
            val elemName = "${e.name}[${e.index}]"
            materialisePinnedSetLayout(elemName, materializeSetElements(set, elemName))
        }

        else -> failHere("`${e.name}` is not a set var array")
    }

    is FznExpr.IntSetLit, is FznExpr.IntRangeLit -> {
        val members = resolveSetLiteral(e)
        materialisePinnedSetLayout("{${members.joinToString()}}", members)
    }

    else -> failHere("expected a set var reference, got ${e::class.simpleName}")
}

// `name` is the source text for diagnostics; a constant set declares no variable.
private fun FlatZincCompiler.materialisePinnedSetLayout(name: String, members: IntArray): SetLayout =
    pinnedSetLayout(name, if (members.isEmpty()) intArrayOf(0) else members, members).layout

internal fun FlatZincCompiler.pinnedSetLayout(name: String, universe: IntArray, members: IntArray): SetVarLayout {
    val layout = SetVarLayout(name, universe, IntArray(universe.size) { newBool() })
    for (i in universe.indices) {
        val inSet = members.binarySearchInt(universe[i]) >= 0
        factors.add(Clause(intArrayOf(Lit.make(layout.indicatorBoolIds[i], inSet))))
    }
    return layout
}

internal fun FlatZincCompiler.resolveCompactSet(e: FznExpr): FlatZincIntSet = tryResolveCompactSet(e) ?: when (e) {
    is FznExpr.Ident -> failHere("`${e.name}` is not a set parameter")
    is FznExpr.ArrayAccess -> failHere("`${e.name}` is not a set parameter array")
    else -> failHere("expected a set literal, got ${e::class.simpleName}")
}

internal fun FlatZincIntSet.containsAllRuns(other: FlatZincIntSet): Boolean = other.starts.indices.all { i ->
    val run = partitionPoint(0, intervalCount) { ends[it] < other.starts[i] }
    run < intervalCount && starts[run] <= other.starts[i] && ends[run] >= other.ends[i]
}

internal fun FlatZincCompiler.materializeSetElements(set: FlatZincIntSet, ownerName: String): IntArray {
    if (set.isEmpty) return IntArray(0)
    for (i in 0 until set.intervalCount) {
        if (set.starts[i] !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() ||
            set.ends[i] !in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()
        ) {
            failHere("set `$ownerName` universe must fit in 32-bit integers")
        }
    }
    val values = set.toLongArrayOrNull()
        ?: failHere("set `$ownerName` universe is too large")
    return IntArray(values.size) { values[it].toInt() }
}

internal fun FlatZincCompiler.resolveSetLiteral(e: FznExpr): IntArray {
    val owner = if (e is FznExpr.Ident) e.name else "<literal>"
    return materializeSetElements(resolveCompactSet(e), owner)
}

internal fun FlatZincCompiler.tryResolveCompactSet(e: FznExpr): FlatZincIntSet? = when (e) {
    is FznExpr.IntSetLit -> FlatZincIntSet.ofValues(e.values)

    is FznExpr.IntRangeLit -> FlatZincIntSet.range(e.lo, e.hi)

    is FznExpr.Ident -> (params[e.name] as? FlatZincCompiler.ParamValue.IntSet)?.set

    is FznExpr.ArrayAccess -> (arrays[e.name] as? FlatZincArray.IntSetParam)?.let { arr ->
        arr.values[arrayOffset(arr.values.size, e.index, e.name)]
    }

    else -> null
}

private fun FlatZincCompiler.resolveIntConstOrNull(e: FznExpr): Long? = when (e) {
    is FznExpr.IntLit -> e.value

    is FznExpr.Ident -> (params[e.name] as? FlatZincCompiler.ParamValue.Int)?.value

    is FznExpr.ArrayAccess -> (arrays[e.name] as? FlatZincArray.IntParam)?.let { arr ->
        arr.values[arrayOffset(arr.values.size, e.index, e.name)]
    }

    else -> null
}

internal fun FlatZincCompiler.emitSetIn(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val elem = c.args[0]
    val sExpr = c.args[1]
    val rExpr = if (reified) c.args[2] else null
    val compactSet = tryResolveCompactSet(sExpr)
    if (compactSet != null) {
        emitSetInCompactSet(elem, compactSet, rExpr)
        return
    }
    val layout = resolveSetVar(sExpr)
    val constant = resolveIntConstOrNull(elem)
    if (constant != null) {
        emitSetInConst(constant, layout, rExpr)
        return
    }
    val x = resolveIntVar(elem)
    postSetMembership(
        x, intDomains[x], layout, rExpr?.let { resolveBoolLit(it) },
        view = ::booleanElementView,
        column = { lo, hi -> if (lo == hi) constInt(lo) else newInt(lo, hi) },
    )
}

private fun FlatZincCompiler.emitSetInCompactSet(elem: FznExpr, set: FlatZincIntSet, rExpr: FznExpr?) {
    val constant = resolveIntConstOrNull(elem)
    if (constant != null) {
        emitSetInKnownResult(constant in set, rExpr)
        return
    }
    val xVar = resolveIntVar(elem)
    val dom = intDomains[xVar]
    val reachable = set.restrictedTo(dom)
    if (reachable.isEmpty || reachable.covers(dom)) {
        emitSetInKnownResult(!reachable.isEmpty, rExpr)
    } else {
        emitSetInIntervals(xVar, dom, reachable, rExpr?.let { resolveBoolLit(it) })
    }
}

// Merge runs separated only by holes in the domain, so a covered sparse domain also folds to true.
internal fun FlatZincIntSet.restrictedTo(domain: IntDomain): FlatZincIntSet {
    val first = partitionPoint(0, intervalCount) { ends[it] < domain.min }
    if (first == intervalCount || starts[first] > domain.max) return FlatZincIntSet.EMPTY
    if (starts[first] <= domain.min && ends[first] >= domain.max) {
        return FlatZincIntSet.range(domain.min, domain.max)
    }
    val lows = LongArrayList()
    val highs = LongArrayList()
    var last = 0L
    for (i in first until intervalCount) {
        val lo = maxOf(starts[i], domain.min)
        if (lo > domain.max) break
        val hi = minOf(ends[i], domain.max)
        if (!domain.overlapsRange(lo, hi)) continue
        if (lows.isEmpty()) {
            lows.add(lo)
        } else if (domain.overlapsRange(last + 1, lo - 1)) {
            highs.add(last)
            lows.add(lo)
        }
        last = hi
    }
    if (lows.isEmpty()) return FlatZincIntSet.EMPTY
    highs.add(last)
    return FlatZincIntSet(lows.toLongArray(), highs.toLongArray())
}

internal fun FlatZincIntSet.covers(domain: IntDomain): Boolean =
    intervalCount == 1 && starts[0] <= domain.min && ends[0] >= domain.max

private fun FlatZincCompiler.emitSetInKnownResult(isMember: Boolean, rExpr: FznExpr?) {
    if (rExpr != null) {
        val r = resolveBoolLit(rExpr)
        addClause(if (isMember) r else Lit.negate(r))
    } else if (!isMember) {
        postFalseFactor()
    }
}

internal fun FlatZincCompiler.emitSetInIntervals(
    xVar: Int,
    dom: IntDomain,
    set: FlatZincIntSet,
    target: Int?,
) {
    if (set.intervalCount == 1) {
        if (target == null) {
            assertInInterval(xVar, dom, set.starts[0], set.ends[0])
        } else {
            reifyInInterval(xVar, dom, set.starts[0], set.ends[0], target)
        }
        return
    }
    val intervalLits = IntArray(set.intervalCount) { i -> reifyInInterval(xVar, dom, set.starts[i], set.ends[i]) }
    if (target == null) {
        factors.add(Cardinality.atLeastOne(intervalLits))
    } else {
        reifyOrOfLits(intervalLits, target)
    }
}

private fun FlatZincCompiler.emitSetInConst(xConst: Long, layout: SetLayout, rExpr: FznExpr?) {
    val inRange = xConst in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()
    val member = if (inRange) layout.literal(xConst.toInt()) else null
    if (rExpr == null) {
        if (member == null) postFalseFactor() else addClause(member)
        return
    }
    val r = resolveBoolLit(rExpr)
    if (member == null) addClause(Lit.negate(r)) else postEquivalence(r, member)
}

internal fun FlatZincCompiler.emitSetSubset(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    if (reified) reifySubset(s, t, resolveBoolLit(c.args[2])) else assertSubset(s, t)
}

internal fun FlatZincCompiler.emitSetEq(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    if (reified) reifySetEquality(s, t, resolveBoolLit(c.args[2])) else assertSetEquality(s, t)
}

internal fun FlatZincCompiler.emitSetNe(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val r = if (reified) resolveBoolLit(c.args[2]) else null
    val eqLit = Lit.make(newBool(), true)
    if (r != null) addClause(r, eqLit)
    addKnownClause(r?.let(Lit::negate), Lit.negate(eqLit))
    reifySetEquality(s, t, eqLit)
}

internal fun FlatZincCompiler.resolveSetVarArray(e: FznExpr): List<SetLayout> = when (e) {
    is FznExpr.Ident -> when (val a = arrays[e.name]) {
        is FlatZincArray.SetVars -> a.layouts.map { it.layout }

        is FlatZincArray.IntSetParam -> a.values.mapIndexed { i, set ->
            val elemName = "${e.name}[${i + 1}]"
            materialisePinnedSetLayout(elemName, materializeSetElements(set, elemName))
        }

        else -> failHere("`${e.name}` is not an array of set vars")
    }

    is FznExpr.ArrayLit -> e.elements.map { resolveSetVar(it) }

    else -> failHere("expected an array of set vars, got ${e::class.simpleName}")
}

internal fun FlatZincCompiler.emitSetLex(c: FznConstraint, strict: Boolean, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val universe = (s.universe.toSet() + t.universe.toSet()).sorted().toIntArray()
    if (universe.isEmpty()) {
        if (reified) {
            val r = resolveBoolLit(c.args[2])
            addClause(if (strict) Lit.negate(r) else r)
        } else if (strict) {
            postFalseFactor()
        }
        return
    }
    val last = universe.last()
    var sLater = s.literal(last)
    var tLater = t.literal(last)
    val ordered = IntArray(universe.size) { Lit.make(newBool(), true) }
    postLastElementOrder(sLater, tLater, ordered.last())
    for (i in universe.size - 2 downTo 0) {
        val inS = s.literal(universe[i])
        val inT = t.literal(universe[i])
        val here = ordered[i]
        val next = ordered[i + 1]
        addKnownClause(inS, inT, Lit.negate(here), next)
        addKnownClause(inS, inT, here, Lit.negate(next))
        // At the first difference the smaller element wins, unless the other sequence ended.
        if (inT != null) {
            addKnownClause(inS, Lit.negate(inT), here, sLater)
            if (sLater != null) addKnownClause(inS, Lit.negate(inT), Lit.negate(here), Lit.negate(sLater))
        }
        if (inS != null) {
            addKnownClause(Lit.negate(inS), inT, Lit.negate(here), tLater)
            if (tLater != null) addKnownClause(Lit.negate(inS), inT, here, Lit.negate(tLater))
        }
        if (inS != null && inT != null) {
            addClause(Lit.negate(inS), Lit.negate(inT), Lit.negate(here), next)
            addClause(Lit.negate(inS), Lit.negate(inT), here, Lit.negate(next))
        }
        if (i > 0) {
            sLater = suffixOr(inS, sLater)
            tLater = suffixOr(inT, tLater)
        }
    }
    val holds = if (strict) strictOrder(s, t, ordered[0]) else ordered[0]
    if (reified) {
        val r = resolveBoolLit(c.args[2])
        addClause(r, Lit.negate(holds))
        addClause(Lit.negate(r), holds)
    } else {
        addClause(holds)
    }
}

private fun FlatZincCompiler.suffixOr(here: Int?, later: Int?): Int? = when {
    here == null -> later
    later == null -> here
    else -> tseitinOr(listOf(here, later))
}

// ordered ↔ (inS → inT).
private fun FlatZincCompiler.postLastElementOrder(inS: Int?, inT: Int?, ordered: Int) {
    when {
        inS == null -> addClause(ordered)

        inT == null -> {
            addClause(ordered, inS)
            addClause(Lit.negate(ordered), Lit.negate(inS))
        }

        else -> {
            addClause(Lit.negate(ordered), Lit.negate(inS), inT)
            addClause(ordered, inS)
            addClause(ordered, Lit.negate(inT))
        }
    }
}

private fun FlatZincCompiler.strictOrder(s: SetLayout, t: SetLayout, ordered: Int): Int {
    val equal = Lit.make(newBool(), true)
    reifySetEquality(s, t, equal)
    val strict = Lit.make(newBool(), true)
    addClause(Lit.negate(strict), ordered)
    addClause(Lit.negate(strict), Lit.negate(equal))
    addClause(strict, Lit.negate(ordered), equal)
    return strict
}
