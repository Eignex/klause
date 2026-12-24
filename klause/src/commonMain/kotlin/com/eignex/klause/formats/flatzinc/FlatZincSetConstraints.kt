package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.reifyLinear
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList

internal fun FlatZincCompiler.resolveSetVar(e: FznExpr): SetVarLayout = when (e) {
    is FznExpr.Ident -> setVarsByName[e.name] ?: run {
        val members = resolveSetLiteral(e)
        materialisePinnedSetLayout(e.name, members)
    }

    is FznExpr.ArrayAccess -> {
        val arr = arrays[e.name] as? FlatZincArray.SetVars
            ?: failHere("`${e.name}` is not a set var array")
        arr.layouts[arrayOffset(arr.layouts.size, e.index, e.name)]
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

internal fun FlatZincCompiler.emitSetIn(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val elem = c.args[0]
    val sExpr = c.args[1]
    val rExpr = if (reified) c.args[2] else null
    if (sExpr is FznExpr.IntSetLit || sExpr is FznExpr.IntRangeLit) {
        val values = resolveSetLiteral(sExpr)
        emitSetInLiteral(elem, values, rExpr)
        return
    }
    val layout = resolveSetVar(sExpr)
    if (elem is FznExpr.IntLit) {
        emitSetInConst(elem.value, layout, rExpr)
        return
    }
    val xVar = resolveIntVar(elem)
    emitSetInVarInt(xVar, layout, rExpr)
}

private fun FlatZincCompiler.emitSetInLiteral(elem: FznExpr, values: IntArray, rExpr: FznExpr?) {
    if (elem is FznExpr.IntLit) {
        val v = elem.value
        val isMember = v in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong() && values.binarySearchInt(v.toInt()) >= 0
        if (rExpr != null) {
            val r = resolveBoolLit(rExpr)
            addClause(if (isMember) r else Lit.negate(r))
        } else {
            if (!isMember) postFalseFactor()
        }
        return
    }
    val xVar = resolveIntVar(elem)
    val dom = intDomains[xVar]
    // Skip hole values to avoid dead channels and unnecessary reifications.
    val membershipLits = values.filter { it.toLong() in dom }
        .map { reifyLinear(intArrayOf(1), intArrayOf(xVar), LinearOp.EQ, it) }.toIntArray()
    if (rExpr == null) {
        if (membershipLits.isEmpty()) postFalseFactor() else factors.add(Cardinality.atLeastOne(membershipLits))
        return
    }
    val r = resolveBoolLit(rExpr)
    if (membershipLits.isEmpty()) {
        addClause(Lit.negate(r))
    } else {
        factors.add(ReifiedCardinality(Lit.variable(r), membershipLits, min = 1, max = membershipLits.size))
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
