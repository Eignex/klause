package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.arithmetic.internals.ceilDivLong
import com.eignex.klause.factor.arithmetic.internals.floorDivLong
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.intCombDiff
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull

// Single-variable conjunctive relations only; multi-variable fixpoint tightening belongs to budgeted presolve.
// The bounds justify finite auxiliary ranges without imposing bounds on open declarations.
internal fun Compiler.Builder.inferBounds() {
    if (intNames.isEmpty()) return
    val lo = Array<Long?>(nextInt) { v ->
        when (val domain = intDomains[v]) {
            is PresolveDomain.Finite -> domain.domain.min
            is PresolveDomain.Open -> domain.lo
        }
    }
    val hi = Array<Long?>(nextInt) { v ->
        when (val domain = intDomains[v]) {
            is PresolveDomain.Finite -> domain.domain.max
            is PresolveDomain.Open -> domain.hi
        }
    }
    fun tighten(variable: Int, coefficient: Long, op: LinearOp, bound: Long) {
        if (bound == Long.MIN_VALUE && coefficient == -1L) return
        val upperOp = if (coefficient > 0L) LinearOp.LE else LinearOp.GE
        val lowerOp = if (coefficient > 0L) LinearOp.GE else LinearOp.LE
        if (op == LinearOp.EQ || op == upperOp) {
            val upper = floorDivLong(bound, coefficient)
            hi[variable] = minOf(hi[variable] ?: upper, upper)
        }
        if (op == LinearOp.EQ || op == lowerOp) {
            val lower = ceilDivLong(bound, coefficient)
            lo[variable] = maxOf(lo[variable] ?: lower, lower)
        }
    }
    inferringBounds = true
    try {
        for (a in asserts) {
            sourceCancellation.polynomialSourceCheckpoint()
            if (boundCancellation()) break
            if (!collectConjunctiveBounds(a, ::tighten)) break
        }
    } finally {
        inferringBounds = false
    }

    for (v in intNames.values) intDomains[v] = openOrFinite(lo[v], hi[v])
}

internal fun Compiler.Builder.modelIntBounds(): IntBounds {
    val lower = LongArray(nextInt)
    val upper = LongArray(nextInt)
    var openLo: Bits? = null
    var openHi: Bits? = null
    for (v in 0 until nextInt) {
        when (val domain = intDomains[v]) {
            is PresolveDomain.Finite -> {
                lower[v] = domain.domain.min
                upper[v] = domain.domain.max
            }

            is PresolveDomain.Open -> {
                lower[v] = domain.lo ?: 0L
                upper[v] = domain.hi ?: 0L
                if (domain.lo == null) (openLo ?: Bits(nextInt).also { openLo = it }).set(v)
                if (domain.hi == null) (openHi ?: Bits(nextInt).also { openHi = it }).set(v)
            }
        }
    }
    return IntBounds.fromModelBounds(lower, upper, openLo, openHi)
}

// Overflow yields null, read as an infinite bound.
internal fun mulAdd(acc: Long, c: Long, x: Long): Long? {
    val product = mulExactOrNull(c, x) ?: return null
    return addExactOrNull(acc, product)
}

private fun Compiler.Builder.collectConjunctiveBounds(
    top: SExpr,
    accept: (Int, Long, LinearOp, Long) -> Unit,
): Boolean {
    val work = ArrayDeque<SExpr>()
    work.addLast(top)
    while (work.isNotEmpty()) {
        sourceCancellation.polynomialSourceCheckpoint()
        if (boundCancellation()) return false
        val t = work.removeLast()
        if (t !is SExpr.SList || t.items.isEmpty()) continue
        val op = (t.items[0] as? SExpr.Atom)?.text ?: continue
        when (op) {
            "and" -> for (i in 1 until t.items.size) work.addLast(t.items[i])

            "or" -> if (!equalityDisjunctionBounds(t, accept)) return false

            "<=", "<", ">=", ">", "=" -> if (t.items.size >= 3 && isArithmeticRelation(t) && !hasSideEffectingTerm(t)) {
                try {
                    val terms = (1 until t.items.size).map { linearTerm(t.items[it]) }
                    val delta = strictDelta(op).toLong()
                    for (i in 1 until terms.size) {
                        val row = directBoundRow(terms[i - 1], terms[i], delta) ?: continue
                        if (row.vars.size == 1) accept(row.vars[0], row.coeffs[0], relLinearOp(op), row.bound)
                    }
                } catch (_: UnsupportedSmtException) { }
            }
        }
    }
    return true
}

// A wide operand can have a narrow difference. Leave its range to the exact source rows
// so later expressions can retain open coordinates for values beyond the signed word.
private fun directBoundRow(a: IntComb, b: IntComb, delta: Long): LinRelation.LongRel? {
    if (a !is IntComb.Narrow || b !is IntComb.Narrow) return null
    return intCombDiff(a, b, delta) as? LinRelation.LongRel
}

// `(or (= x k₁) … (= x kₙ))` bounds `x` by its least and greatest constant; the lowering still posts the
// disjunction for the holes. One disjunct saying anything else leaves it satisfiable outside the set.
private fun Compiler.Builder.equalityDisjunctionBounds(
    t: SExpr.SList,
    accept: (Int, Long, LinearOp, Long) -> Unit,
): Boolean {
    if (t.items.size < 2) return true
    var v = -1
    var min = Long.MAX_VALUE
    var max = Long.MIN_VALUE
    for (i in 1 until t.items.size) {
        sourceCancellation.polynomialSourceCheckpoint()
        if (boundCancellation()) return false
        val d = t.items[i]
        if (d !is SExpr.SList || d.items.size != 3) return true
        if ((d.items[0] as? SExpr.Atom)?.text != "=") return true
        if (!isArithmeticRelation(d) || hasSideEffectingTerm(d)) return true
        val r = try {
            directBoundRow(linearTerm(d.items[1]), linearTerm(d.items[2]), 0L) ?: return true
        } catch (_: UnsupportedSmtException) {
            return true
        }
        if (r.vars.size != 1 || r.coeffs[0] != 1L) return true
        if (v == -1) {
            v = r.vars[0]
        } else if (v != r.vars[0]) {
            return true
        }
        if (r.bound < min) min = r.bound
        if (r.bound > max) max = r.bound
    }
    if (v == -1) return true
    accept(v, 1L, LinearOp.GE, min)
    accept(v, 1L, LinearOp.LE, max)
    return true
}

// Lowering such a subterm allocates variables, which the bound arrays of the read-only inference are not sized
// for. A `define-fun` body may contain any of them.
private fun Compiler.Builder.hasSideEffectingTerm(t: SExpr): Boolean {
    val work = ArrayDeque<SExpr>()
    work.addLast(t)
    while (work.isNotEmpty()) {
        sourceCancellation.polynomialSourceCheckpoint()
        val n = work.removeLast()
        when (n) {
            is SExpr.Atom -> if (macros.containsKey(n.text)) return true

            is SExpr.SList -> {
                val head = (n.items.firstOrNull() as? SExpr.Atom)?.text
                if (head == "ite" || head == "abs" || head == "div" || head == "mod" || head == "to_int" ||
                    (head != null && macros.containsKey(head))
                ) {
                    return true
                }
                for (c in n.items) work.addLast(c)
            }
        }
    }
    return false
}
