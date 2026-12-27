package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.lowering.reifyLinear
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal fun FlatZincCompiler.resolveSetVar(e: FznExpr): SetVarLayout = when (e) {
    is FznExpr.Ident -> setVarsByName[e.name] ?: run {
        val members = resolveSetLiteral(e)
        materialisePinnedSetLayout(e.name, members)
    }

    is FznExpr.ArrayAccess -> when (val arr = arrays[e.name]) {
        is FlatZincArray.SetVars -> arr.layouts[arrayOffset(arr.layouts.size, e.index, e.name)]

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
private fun FlatZincCompiler.materialisePinnedSetLayout(name: String, members: IntArray): SetVarLayout =
    pinnedSetLayout(name, if (members.isEmpty()) intArrayOf(0) else members, members)

internal fun FlatZincCompiler.pinnedSetLayout(name: String, universe: IntArray, members: IntArray): SetVarLayout {
    val layout = SetVarLayout(name, universe, IntArray(universe.size) { newBool() })
    for (i in universe.indices) {
        val inSet = members.binarySearchInt(universe[i]) >= 0
        factors.add(Clause(intArrayOf(Lit.make(layout.indicatorBoolIds[i], inSet))))
    }
    return layout
}

internal fun FlatZincCompiler.resolveCompactSet(e: FznExpr): FlatZincIntSet = when (e) {
    is FznExpr.IntSetLit -> FlatZincIntSet.ofValues(e.values)

    is FznExpr.IntRangeLit -> FlatZincIntSet.range(e.lo, e.hi)

    is FznExpr.Ident -> {
        val pv = params[e.name] ?: failHere("undefined set parameter `${e.name}`")
        when (pv) {
            is FlatZincCompiler.ParamValue.IntSet -> pv.set
            else -> failHere("`${e.name}` is not a set parameter")
        }
    }

    is FznExpr.ArrayAccess -> {
        val arr = arrays[e.name] as? FlatZincArray.IntSetParam
            ?: failHere("`${e.name}` is not a set parameter array")
        arr.values[arrayOffset(arr.values.size, e.index, e.name)]
    }

    else -> failHere("expected a set literal, got ${e::class.simpleName}")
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

private fun FlatZincCompiler.tryResolveCompactSet(e: FznExpr): FlatZincIntSet? = when (e) {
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
    val xVar = resolveIntVar(elem)
    emitSetInVarInt(xVar, layout, rExpr)
}

private fun FlatZincCompiler.emitSetInCompactSet(elem: FznExpr, set: FlatZincIntSet, rExpr: FznExpr?) {
    val constant = resolveIntConstOrNull(elem)
    if (constant != null) {
        emitSetInKnownResult(constant in set, rExpr)
        return
    }
    val xVar = resolveIntVar(elem)
    val dom = intDomains[xVar]
    val starts = LongArrayList()
    val ends = LongArrayList()
    val first = partitionPoint(0, set.intervalCount) { set.ends[it] < dom.min }
    for (i in first until set.intervalCount) {
        val lo = set.starts[i]
        if (lo > dom.max) break
        val hi = set.ends[i]
        if (lo <= dom.min && hi >= dom.max) {
            emitSetInKnownResult(true, rExpr)
            return
        }
        if (dom.overlapsRange(lo, hi)) {
            starts.add(lo)
            ends.add(hi)
        }
    }
    emitSetInIntervals(xVar, dom, starts, ends, rExpr)
}

private fun FlatZincCompiler.emitSetInKnownResult(isMember: Boolean, rExpr: FznExpr?) {
    if (rExpr != null) {
        val r = resolveBoolLit(rExpr)
        addClause(if (isMember) r else Lit.negate(r))
    } else if (!isMember) {
        postFalseFactor()
    }
}

private fun FlatZincCompiler.emitSetInIntervals(
    xVar: Int,
    dom: IntDomain,
    starts: LongArrayList,
    ends: LongArrayList,
    rExpr: FznExpr?,
) {
    if (starts.isEmpty()) {
        emitSetInKnownResult(false, rExpr)
        return
    }
    if (starts.size == 1) {
        if (rExpr == null) {
            emitInSingleInterval(xVar, dom, starts[0], ends[0])
        } else {
            reifyInInterval(xVar, dom, starts[0], ends[0], resolveBoolLit(rExpr))
        }
        return
    }
    val intervalLits = IntArray(starts.size) { i -> reifyInInterval(xVar, dom, starts[i], ends[i]) }
    if (rExpr == null) {
        factors.add(Cardinality.atLeastOne(intervalLits))
    } else {
        reifyOrOfLits(intervalLits, resolveBoolLit(rExpr))
    }
}

private fun FlatZincCompiler.emitInSingleInterval(xVar: Int, dom: IntDomain, lo: Long, hi: Long) {
    if (lo == hi) {
        factors.add(Linear(longArrayOf(1L), intArrayOf(xVar), LinearOp.EQ, lo))
        return
    }
    if (lo > dom.min) factors.add(Linear(longArrayOf(1L), intArrayOf(xVar), LinearOp.GE, lo))
    if (hi < dom.max) factors.add(Linear(longArrayOf(1L), intArrayOf(xVar), LinearOp.LE, hi))
}

private fun FlatZincCompiler.reifyInInterval(xVar: Int, dom: IntDomain, lo: Long, hi: Long): Int = when {
    lo == hi -> reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.EQ, lo)

    lo <= dom.min -> reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.LE, hi)

    hi >= dom.max -> reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.GE, lo)

    else -> tseitinAnd(
        listOf(
            reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.GE, lo),
            reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.LE, hi),
        ),
    )
}

private fun FlatZincCompiler.reifyInInterval(xVar: Int, dom: IntDomain, lo: Long, hi: Long, target: Int) {
    when {
        lo == hi -> factors.add(Linear.reified(target, longArrayOf(1L), intArrayOf(xVar), LinearOp.EQ, lo))

        lo <= dom.min -> factors.add(Linear.reified(target, longArrayOf(1L), intArrayOf(xVar), LinearOp.LE, hi))

        hi >= dom.max -> factors.add(Linear.reified(target, longArrayOf(1L), intArrayOf(xVar), LinearOp.GE, lo))

        else -> tseitinAnd(
            listOf(
                reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.GE, lo),
                reifyLinear(longArrayOf(1L), intArrayOf(xVar), LinearOp.LE, hi),
            ),
            target,
        )
    }
}

private fun FlatZincCompiler.emitSetInConst(xConst: Long, layout: SetVarLayout, rExpr: FznExpr?) {
    val inRange = xConst in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()
    val member = if (inRange) layout.literal(xConst.toInt()) else null
    if (rExpr == null) {
        if (member == null) postFalseFactor() else addClause(member)
        return
    }
    val r = resolveBoolLit(rExpr)
    if (member == null) addClause(Lit.negate(r)) else addEquivalence(r, member)
}

private fun FlatZincCompiler.emitSetInVarInt(xVar: Int, layout: SetVarLayout, rExpr: FznExpr?) {
    val membershipLits = IntArrayList()
    val domain = intDomains[xVar]
    layout.forEachMember { v, inSet ->
        if (v.toLong() !in domain) return@forEachMember
        val chosen = reifyLinear(intArrayOf(1), intArrayOf(xVar), LinearOp.EQ, v)
        if (rExpr == null) {
            addClause(Lit.negate(chosen), inSet)
            membershipLits.add(chosen)
        } else {
            val aux = Lit.make(newBool(), true)
            addClause(Lit.negate(aux), chosen)
            addClause(Lit.negate(aux), inSet)
            addClause(aux, Lit.negate(chosen), Lit.negate(inSet))
            membershipLits.add(aux)
        }
    }
    if (rExpr == null) {
        if (membershipLits.isEmpty()) postFalseFactor() else factors.add(Clause(membershipLits.toIntArray()))
    } else {
        reifyOrOfLits(membershipLits.toIntArray(), resolveBoolLit(rExpr))
    }
}

internal fun FlatZincCompiler.emitSetSubset(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    if (!reified) {
        s.forEachMember { e, inS -> addKnownClause(Lit.negate(inS), t.literal(e)) }
        return
    }
    val r = resolveBoolLit(c.args[2])
    val auxes = IntArrayList(s.elements.size)
    s.forEachMember { e, inS ->
        val inT = t.literal(e)
        val aux = Lit.make(newBool(), true)
        auxes.add(aux)
        if (inT == null) {
            addEquivalence(aux, Lit.negate(inS))
        } else {
            addClause(Lit.negate(aux), Lit.negate(inS), inT)
            addClause(inS, aux)
            addClause(Lit.negate(inT), aux)
        }
    }
    reifyAndOfLits(auxes.toIntArray(), r)
}

// r ↔ ⋀ lits.
internal fun FlatZincCompiler.reifyAndOfLits(lits: IntArray, r: Int) {
    factors.add(Clause(lits.map { Lit.negate(it) }.toIntArray() + intArrayOf(r)))
    for (l in lits) addClause(Lit.negate(r), l)
}

// r ↔ ⋁ lits.
internal fun FlatZincCompiler.reifyOrOfLits(lits: IntArray, r: Int) {
    addClause(Lit.negate(r), *lits)
    for (l in lits) addClause(Lit.negate(l), r)
}

internal fun FlatZincCompiler.emitSetEq(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    if (!reified) {
        s.forEachMember { e, inS ->
            val inT = t.literal(e)
            if (inT == null) addClause(Lit.negate(inS)) else addEquivalence(inS, inT)
        }
        excludeOutside(t, s)
        return
    }
    emitSetEqChannel(s, t, resolveBoolLit(c.args[2]))
}

internal fun FlatZincCompiler.emitSetNe(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val s = resolveSetVar(c.args[0])
    val t = resolveSetVar(c.args[1])
    val r = if (reified) resolveBoolLit(c.args[2]) else null
    val eqLit = Lit.make(newBool(), true)
    if (r != null) addClause(r, eqLit)
    addKnownClause(r?.let(Lit::negate), Lit.negate(eqLit))
    emitSetEqChannel(s, t, eqLit)
}

internal fun FlatZincCompiler.resolveSetVarArray(e: FznExpr): List<SetVarLayout> = when (e) {
    is FznExpr.Ident -> when (val a = arrays[e.name]) {
        is FlatZincArray.SetVars -> a.layouts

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
    val universe = (s.elements.toSet() + t.elements.toSet()).sorted().toIntArray()
    if (universe.isEmpty()) {
        if (reified) {
            val r = resolveBoolLit(c.args[2])
            addClause(if (strict) Lit.negate(r) else r)
        } else if (strict) {
            postFalseFactor()
        }
        return
    }
    if (universe.first() == Int.MIN_VALUE) {
        unsupportedHere("set ordering requires universe elements greater than ${Int.MIN_VALUE}")
    }
    val lo = universe.first() - 1
    val hi = universe.last()
    val sMax = setMaximum(s, lo, hi)
    val tMax = setMaximum(t, lo, hi)
    // ordered[i]: s ≤ t on the elements from universe[i] up.
    val ordered = IntArray(universe.size) { Lit.make(newBool(), true) }
    postLastElementOrder(s.literal(hi), t.literal(hi), ordered.last())
    for (i in universe.size - 2 downTo 0) {
        val elem = universe[i]
        val inS = s.literal(elem)
        val inT = t.literal(elem)
        val here = ordered[i]
        val next = ordered[i + 1]
        addKnownClause(inS, inT, Lit.negate(here), next)
        addKnownClause(inS, inT, here, Lit.negate(next))
        if (inT != null) {
            val sEnds = reifyLinear(intArrayOf(1), intArrayOf(sMax), LinearOp.LE, elem - 1)
            addKnownClause(inS, Lit.negate(inT), Lit.negate(here), sEnds)
            addKnownClause(inS, Lit.negate(inT), here, Lit.negate(sEnds))
        }
        if (inS != null) {
            val tContinues = reifyLinear(intArrayOf(-1), intArrayOf(tMax), LinearOp.LE, -(elem + 1))
            addKnownClause(Lit.negate(inS), inT, Lit.negate(here), tContinues)
            addKnownClause(Lit.negate(inS), inT, here, Lit.negate(tContinues))
        }
        if (inS != null && inT != null) {
            addClause(Lit.negate(inS), Lit.negate(inT), Lit.negate(here), next)
            addClause(Lit.negate(inS), Lit.negate(inT), here, Lit.negate(next))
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

// `lo`, below every element, stands for the maximum of the empty set.
private fun FlatZincCompiler.setMaximum(set: SetVarLayout, lo: Int, hi: Int): Int {
    val channels = IntArrayList(set.elements.size)
    set.forEachMember { elem, present ->
        val channel = newInt(lo.toLong(), hi.toLong())
        channels.add(channel)
        factors.add(Linear.reified(present, intArrayOf(1), intArrayOf(channel), LinearOp.EQ, elem))
        val absent = Lit.make(newBool(), true)
        addClause(present, absent)
        addClause(Lit.negate(present), Lit.negate(absent))
        factors.add(Linear.reified(absent, intArrayOf(1), intArrayOf(channel), LinearOp.EQ, lo))
    }
    val maximum = newInt(lo.toLong(), hi.toLong())
    if (channels.isEmpty()) {
        factors.add(Linear(intArrayOf(1), intArrayOf(maximum), LinearOp.EQ, lo))
    } else {
        factors.add(ArrayMinMax(maximum, channels.toIntArray(), max = true))
    }
    return maximum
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

private fun FlatZincCompiler.strictOrder(s: SetVarLayout, t: SetVarLayout, ordered: Int): Int {
    val equal = Lit.make(newBool(), true)
    emitSetEqChannel(s, t, equal)
    val strict = Lit.make(newBool(), true)
    addClause(Lit.negate(strict), ordered)
    addClause(Lit.negate(strict), Lit.negate(equal))
    addClause(strict, Lit.negate(ordered), equal)
    return strict
}
