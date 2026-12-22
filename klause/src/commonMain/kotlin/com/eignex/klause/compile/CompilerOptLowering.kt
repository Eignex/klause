package com.eignex.klause.compile

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.ALL_DIFFERENT_WITNESS_MIN_ARITY
import com.eignex.klause.lowering.allDifferentWindowSize
import com.eignex.klause.lowering.reifyAllDifferentWitness
import com.eignex.klause.model.AllDifferentOpt
import com.eignex.klause.model.And
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.CircuitExpr
import com.eignex.klause.model.CumulativeExpr
import com.eignex.klause.model.CumulativeExprOpt
import com.eignex.klause.model.DisjunctiveExpr
import com.eignex.klause.model.DisjunctiveExprOpt
import com.eignex.klause.model.GccExprOpt
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntIfThenElse
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.NValueExprOpt
import com.eignex.klause.model.NValueMode
import com.eignex.klause.model.Not
import com.eignex.klause.model.Or
import com.eignex.klause.model.SubcircuitExpr
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

/*
 * Reified global constraints return `b ↔ φ` with φ's truth fixed by the source variables in both
 * polarities: either by decomposing φ into [IntCompare], [And], [Or], [IntIfThenElse] and [IntSum], or by
 * a [Reified] wrapper that evaluates the native factor.
 */

private fun indicatorInt(cond: BoolExpr): IntExpr = IntIfThenElse(cond, IntLit(1), IntLit(0))

// The linear-size witness encoding when it applies, else pairwise NE.
internal fun Lowering.reifyAllDifferent(terms: List<IntExpr>): Int {
    witnessAllDifferent(terms)?.let { return it }
    val pairs = mutableListOf<BoolExpr>()
    for (i in terms.indices) {
        for (j in i + 1 until terms.size) {
            pairs += IntCompare(terms[i], IntCmpOp.NE, terms[j])
        }
    }
    return tseitinAnd(pairs)
}

internal fun Lowering.reifyAllDifferentOpt(expr: AllDifferentOpt): Int {
    val terms = expr.terms.map { lift(it) }
    val presentLits = IntArray(expr.presents.size) { lowerToLit(expr.presents[it]) }
    witnessAllDifferentOpt(terms, presentLits)?.let { return it }
    val pairs = mutableListOf<BoolExpr>()
    for (i in terms.indices) {
        for (j in i + 1 until terms.size) {
            pairs += Or(
                listOf(
                    Not(expr.presents[i]),
                    Not(expr.presents[j]),
                    IntCompare(terms[i], IntCmpOp.NE, terms[j]),
                ),
            )
        }
    }
    return tseitinAnd(pairs)
}

// Null unless the operands are distinct bare variables (the matching filter assumes distinct columns) over
// a value window the global can index.
private fun Lowering.witnessAllDifferent(terms: List<IntExpr>): Int? {
    if (terms.size < ALL_DIFFERENT_WITNESS_MIN_ARITY) return null
    if (!terms.all { it is IntRef }) return null
    val ids = IntArray(terms.size) { intVarOf((terms[it] as IntRef).name) }
    if (ids.toHashSet().size != ids.size) return null
    var lo = Long.MAX_VALUE
    var hi = Long.MIN_VALUE
    for (id in ids) {
        val d = intDomains[id]
        if (d.min < lo) lo = d.min
        if (d.max > hi) hi = d.max
    }
    val size = allDifferentWindowSize(lo, hi) ?: return null
    return reifyAllDifferentWitness(ids, lo, size) { min, max -> newIntVar(IntDomain(min, max)) }
}

// Presence folds into the value, since the reification already claims the global's presence literals: an
// absent position takes a position-unique sentinel above the window, so only present positions can collide.
private fun Lowering.witnessAllDifferentOpt(terms: List<IntExpr>, presentLits: IntArray): Int? {
    val n = terms.size
    if (n < ALL_DIFFERENT_WITNESS_MIN_ARITY) return null
    // Sentinels in [hi + 1, hi + n] are IntLit values, so the window must fit in Int.
    val window = affineWindow(terms, Int.MIN_VALUE.toLong(), Int.MAX_VALUE - n.toLong()) ?: return null
    val lo = window.min
    val hi = window.max
    val size = allDifferentWindowSize(lo, hi + n) ?: return null
    val ids = IntArray(n) { i -> presenceSubstituted(terms[i], presentLits[i], lo, hi + n, (hi + 1 + i).toInt()) }
    return reifyAllDifferentWitness(ids, lo, size) { min, max -> newIntVar(IntDomain(min, max)) }
}

// The hull of already lifted terms, or null when some term can leave [least, most].
private fun Lowering.affineWindow(terms: List<IntExpr>, least: Long, most: Long): IntDomain? {
    var lo = bigIntOf(most)
    var hi = bigIntOf(least)
    for (term in terms) {
        val form = affine(term)
        var termLo = bigIntOf(form.constant.toLong())
        var termHi = termLo
        for ((name, coefficient) in form.coeffs) {
            val domain = intDomains[intVarOf(name)]
            val c = bigIntOf(coefficient.toLong())
            termLo += c * bigIntOf(if (coefficient > 0) domain.min else domain.max)
            termHi += c * bigIntOf(if (coefficient > 0) domain.max else domain.min)
        }
        if (termLo < bigIntOf(least) || termHi > bigIntOf(most)) return null
        if (termLo < lo) lo = termLo
        if (termHi > hi) hi = termHi
    }
    return IntDomain(lo.toLongExact(), hi.toLongExact())
}

// Both directions are pinned: a free absent case would let two absent positions fake a duplicate.
private fun Lowering.presenceSubstituted(
    term: IntExpr,
    presentLit: Int,
    windowLo: Long,
    windowHi: Long,
    sentinel: Int,
): Int {
    val name = newAuxIntVar(IntDomain(windowLo, windowHi))
    val ref = IntRef(name)
    val isTerm = reifyIntCompare(IntCompare(ref, IntCmpOp.EQ, term))
    val isSentinel = reifyIntCompare(IntCompare(ref, IntCmpOp.EQ, IntLit(sentinel)))
    factors += Clause(intArrayOf(Lit.negate(presentLit), isTerm))
    factors += Clause(intArrayOf(presentLit, isSentinel))
    return intVarOf(name)
}

// Emits a compact full-width Reified(NValue) factor; budgeted decomposition runs in preparation.
internal fun Lowering.reifyNValueOpt(expr: NValueExprOpt): Int {
    val xsIds = IntArray(expr.xs.size) { varIdOfLifted(expr.xs[it]) }
    val nId = varIdOfLifted(expr.n)
    val presentLits = lowerPresences(expr.presents)
    val factorMode = when (expr.mode) {
        NValueMode.EQ -> NValue.Mode.Eq
        NValueMode.AT_LEAST -> NValue.Mode.AtLeast
        NValueMode.AT_MOST -> NValue.Mode.AtMost
    }
    val aux = newBoolVar()
    factors += Reified(aux, NValue(nId, xsIds, factorMode, presentLits))
    return Lit.make(aux, positive = true)
}

// Per cover value: `low(k) ≤ Σ_i 1{p_i ∧ x_i = cover(k)} ≤ high(k)`.
internal fun Lowering.reifyGccOpt(expr: GccExprOpt): Int {
    val pieces = mutableListOf<BoolExpr>()
    for (k in expr.cover.indices) {
        val coverVal = expr.cover[k]
        val perI = expr.xs.indices.map { i ->
            indicatorInt(And(listOf(expr.presents[i], IntCompare(expr.xs[i], IntCmpOp.EQ, IntLit(coverVal)))))
        }
        val sum: IntExpr = if (perI.size == 1) perI[0] else IntSum(perI)
        pieces += IntCompare(sum, IntCmpOp.GE, IntLit(expr.low[k]))
        pieces += IntCompare(sum, IntCmpOp.LE, IntLit(expr.high[k]))
    }
    if (expr.closed) {
        // p_i → ∨_k x_i = cover(k).
        val coverSet = expr.cover.toSet()
        for (i in expr.xs.indices) {
            val inCover: BoolExpr = if (coverSet.size == 1) {
                IntCompare(expr.xs[i], IntCmpOp.EQ, IntLit(expr.cover[0]))
            } else {
                Or(expr.cover.map { IntCompare(expr.xs[i], IntCmpOp.EQ, IntLit(it)) })
            }
            pieces += Or(listOf(Not(expr.presents[i]), inCover))
        }
    }
    return tseitinAnd(pieces)
}

internal fun Lowering.reifyDisjunctive(expr: DisjunctiveExpr): Int {
    val pieces = mutableListOf<BoolExpr>()
    for (i in expr.starts.indices) {
        for (j in i + 1 until expr.starts.size) {
            val di = expr.durations[i]
            val dj = expr.durations[j]
            if (di == 0 || dj == 0) continue
            pieces += pairwiseNoOverlap(expr.starts[i], di, expr.starts[j], dj)
        }
    }
    return if (pieces.isEmpty()) trueLit() else tseitinAnd(pieces)
}

internal fun Lowering.reifyDisjunctiveOpt(expr: DisjunctiveExprOpt): Int {
    val pieces = mutableListOf<BoolExpr>()
    for (i in expr.starts.indices) {
        for (j in i + 1 until expr.starts.size) {
            val di = expr.durations[i]
            val dj = expr.durations[j]
            if (di == 0 || dj == 0) continue
            val noOverlap = pairwiseNoOverlap(expr.starts[i], di, expr.starts[j], dj)
            pieces += Or(listOf(Not(expr.presents[i]), Not(expr.presents[j]), noOverlap))
        }
    }
    return if (pieces.isEmpty()) trueLit() else tseitinAnd(pieces)
}

private fun pairwiseNoOverlap(si: IntExpr, di: Int, sj: IntExpr, dj: Int): BoolExpr = Or(
    listOf(
        IntCompare(IntSum(listOf(si, IntLit(di))), IntCmpOp.LE, sj),
        IntCompare(IntSum(listOf(sj, IntLit(dj))), IntCmpOp.LE, si),
    ),
)

// Emits a compact full-width Reified(Cumulative) factor; budgeted decomposition runs in preparation.
internal fun Lowering.reifyCumulative(expr: CumulativeExpr): Int =
    reifyCumulativeFactor(expr.starts, expr.durations, expr.resources, expr.capacity, presents = null)

internal fun Lowering.reifyCumulativeOpt(expr: CumulativeExprOpt): Int =
    reifyCumulativeFactor(expr.starts, expr.durations, expr.resources, expr.capacity, presents = expr.presents)

internal fun Lowering.reifyCircuit(expr: CircuitExpr): Int =
    reifyCircuitFactor(expr.succ, expr.valueOffset, sub = false)

internal fun Lowering.reifySubcircuit(expr: SubcircuitExpr): Int =
    reifyCircuitFactor(expr.succ, expr.valueOffset, sub = true)

// The factor decides its truth from the successors alone: auxiliary walk positions would be free under a
// false literal and could fake a violation of a valid cycle.
private fun Lowering.reifyCircuitFactor(succ: List<IntExpr>, valueOffset: Int, sub: Boolean): Int {
    val sources = IntArray(succ.size) { varIdOfLifted(succ[it]) }
    // Two nodes sharing a successor never lie on one cycle, and the factor's scoring needs distinct columns.
    if (sources.toHashSet().size != sources.size) return falseLit()
    val ids = if (valueOffset == 0) {
        sources
    } else {
        IntArray(sources.size) { zeroBasedSuccessor(sources[it], valueOffset) }
    }
    val aux = newBoolVar()
    factors += Reified(aux, Circuit(succ = ids, subcircuit = sub))
    return Lit.make(aux, positive = true)
}

// Keeps the full shifted domain: an out-of-range successor falsifies the relation, not the model.
private fun Lowering.zeroBasedSuccessor(source: Int, valueOffset: Int): Int {
    val domain = intDomains[source]
    val offset = valueOffset.toLong()
    val shifted = newIntVar(IntDomain(subExact(domain.min, offset), subExact(domain.max, offset)))
    factors += Linear(
        coeffs = intArrayOf(1, -1),
        vars = intArrayOf(source, shifted),
        op = LinearOp.EQ,
        bound = valueOffset,
    )
    return shifted
}

private fun Lowering.reifyCumulativeFactor(
    starts: List<IntExpr>,
    durations: List<Int>,
    resources: List<Int>,
    capacity: Int,
    presents: List<BoolExpr>?,
): Int {
    val startIds = IntArray(starts.size) { varIdOfLifted(starts[it]) }
    val presentLits = if (presents == null) emptyIntArray() else lowerPresences(presents)
    val aux = newBoolVar()
    factors += Reified(
        auxBoolVar = aux,
        body = Cumulative(
            starts = startIds,
            durations = LongArray(durations.size) { durations[it].toLong() },
            resources = LongArray(resources.size) { resources[it].toLong() },
            capacity = capacity.toLong(),
            presents = presentLits,
        ),
    )
    return Lit.make(aux, positive = true)
}
