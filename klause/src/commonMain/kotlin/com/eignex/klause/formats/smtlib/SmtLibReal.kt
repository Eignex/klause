package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.holds
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.WideLinComb
import com.eignex.klause.lowering.constantLit
import com.eignex.klause.lowering.isConstant
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.trueLit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TEN
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

// Source rows retain arbitrary-precision rational coefficients. Numerical consumers choose their
// own representable projections; strictness and Boolean equivalence remain exact source data.

internal fun RealComb.toLinCombOrNull(): LinComb? {
    if (realCoeffs.isNotEmpty()) return null
    val coeffs = HashMap<Int, Long>()
    for ((v, c) in intCoeffs) coeffs[v] = c.toExactLongOrNull() ?: return null
    val const = constant.toExactLongOrNull() ?: return null
    return LinComb(coeffs, const)
}

internal fun LinComb.toRealComb(): RealComb = RealComb(
    coeffs.mapValues { BigFraction.ofLong(it.value) },
    emptyMap(),
    BigFraction.ofLong(constant),
)

internal fun IntComb.toRealComb(): RealComb = when (this) {
    is IntComb.Narrow -> lin.toRealComb()
    is IntComb.Wide -> lin.toRealComb()
}

internal fun WideLinComb.toRealComb(): RealComb = RealComb(
    coeffs.mapValues { BigFraction.of(it.value, BIG_ONE) },
    emptyMap(),
    BigFraction.of(constant, BIG_ONE),
)

// Worklist-driven so a deeply nested arithmetic chain cannot overflow the call stack.
internal fun Compiler.Builder.isRealExpr(t: SExpr): Boolean {
    val work = ArrayDeque<Pair<SExpr, LetExprScope?>>()
    val visited = HashSet<LetExprBinding>()
    work.addLast(t to null)
    while (work.isNotEmpty()) {
        sourceCancellation.polynomialSourceCheckpoint(1)
        val (node, local) = work.removeLast()
        when (node) {
            is SExpr.Atom -> {
                val localBinding = local?.lookup(node.text)
                if (localBinding != null) {
                    if (visited.add(localBinding)) work.addLast(localBinding.expr to localBinding.scope)
                    continue
                }
                val binding = lookup(node.text)
                if (binding != null) {
                    if (binding.isReal) return true
                } else if (node.text in realNames || macros[node.text]?.isReal == true ||
                    (node.text !in intNames && node.text !in boolNames && node.text !in macros &&
                        isRealLiteral(node.text))
                ) {
                    return true
                }
            }

            is SExpr.SList -> when (val head = node.headText) {
                "to_real", "/" -> return true

                "to_int" -> Unit

                "+", "-", "*", "abs" -> for (i in 1 until node.items.size) work.addLast(node.items[i] to local)

                "^" -> work.addLast(node.argAt(1, "power base") to local)

                // Either branch decides the ite's sort: a real may hide in the else-branch alone.
                "ite" -> {
                    work.addLast(node.argAt(2, "ite then branch") to local)
                    work.addLast(node.argAt(3, "ite else branch") to local)
                }

                "let" -> {
                    val nextScope = extendLetExprScope(node.argAt(1, "let bindings"), local)
                    work.addLast(node.argAt(2, "let body") to nextScope)
                }

                else -> if (macros[head]?.isReal == true) return true
            }
        }
    }
    return false
}

// Either side suffices: mixed comparisons arrive through `to_real` on whichever side carries it.
internal fun Compiler.Builder.isRealRelation(node: SExpr.SList): Boolean {
    for (i in 1 until node.items.size) if (isRealExpr(node.items[i])) return true
    return false
}

internal fun parseRealLiteral(s: String): BigFraction? {
    val negative = s.startsWith('-')
    val body = if (negative) s.substring(1) else s
    if (body.isEmpty()) return null
    val dot = body.indexOf('.')
    val digits = if (dot < 0) body else body.substring(0, dot) + body.substring(dot + 1)
    if (digits.isEmpty() || digits.any { it !in '0'..'9' }) return null
    var num = parseBigInt(digits)
    if (negative) num = -num
    var den = BIG_ONE
    val ten = BIG_TEN
    if (dot >= 0) repeat(body.length - dot - 1) { den *= ten }
    return BigFraction.of(num, den)
}

// Strictness rides through to the delta-rational deciders.
internal fun Compiler.Builder.assertRealLinear(node: SExpr.SList) {
    val op = node.atomAt(0, "relation operator")
    requireChainableRelation(node, op)
    val terms = (1 until node.items.size).map { realTerm(node.items[it]) }
    for (i in 0 until terms.size - 1) assertRealRelation(op, terms[i], terms[i + 1])
}

// The operator of a real relation, with its strictness.
private fun realRelation(op: String): Pair<LinearOp, Boolean> = when (op) {
    "<=" -> LinearOp.LE to false
    ">=" -> LinearOp.GE to false
    "<" -> LinearOp.LE to true
    ">" -> LinearOp.GE to true
    "=" -> LinearOp.EQ to false
    else -> smtUnsupported("real relation '$op'")
}

private fun Compiler.Builder.assertRealRelation(op: String, a: RealComb, b: RealComb) {
    val (linOp, strict) = realRelation(op)
    val d = a.plus(b.scaled(BigFraction.MINUS_ONE))
    if (d.isConstant) {
        if (!linOp.holds(d.constant.signum(), strict)) forceTrue(Lit.negate(trueLit()))
        return
    }
    factors.add(realRow(d, linOp, strict))
}

internal fun realRow(
    d: RealComb,
    op: LinearOp,
    strict: Boolean = false,
    reification: Linear.Reification = Linear.Reification.NONE,
    activatorLit: Int = Lit.NONE,
): Linear = Linear.exact(
    (d.intCoeffs.keys.map(Term::ofIntVar) + d.realCoeffs.keys.map(Term::ofRealVar)).toIntArray(),
    d.intCoeffs.values.toList() + d.realCoeffs.values.toList(),
    op,
    d.constant.negated(),
    strict,
    reification,
    activatorLit,
)

internal fun impliedRealRow(d: RealComb, op: LinearOp, activatorLit: Int): Linear =
    realRow(d, op, reification = Linear.Reification.IMPLIED, activatorLit = activatorLit)

// An equality is the conjunction of its two inequality atoms, since its complement is a disjunction no single
// row expresses. Integer-only rows retain exact lattice thresholds.
internal fun Compiler.Builder.reifyRealRel(op: String, a: RealComb, b: RealComb): Int {
    val d = a.plus(b.scaled(BigFraction.MINUS_ONE))
    if (op == "=") {
        return reifyAnd(
            listOf(reifyRealAtom(d, LinearOp.LE, strict = false), reifyRealAtom(d, LinearOp.GE, strict = false)),
        )
    }
    val (linOp, strict) = realRelation(op)
    return reifyRealAtom(d, linOp, strict)
}

private fun Compiler.Builder.reifyRealAtom(d: RealComb, linOp: LinearOp, strict: Boolean): Int {
    if (d.isConstant) {
        return constantLit(linOp.holds(d.constant.signum(), strict))
    }
    return realPredicates.literal(d, linOp, strict) {
        val lit = Lit.make(newBool(), true)
        factors.add(realRow(d, linOp, strict, Linear.Reification.EQUIVALENT, lit))
        lit
    }
}

internal class SmtRealPredicates(private val cancellation: ExecutionControl, private val maxEntries: Int = 65_536) {
    private data class Predicate(
        val integers: Map<Int, BigFraction>,
        val reals: Map<Int, BigFraction>,
        val constant: BigFraction,
        val relation: LinearOp,
        val strict: Boolean,
    )

    private val literals = HashMap<Predicate, Int>()
    private var retainedEntries = 0

    init {
        require(maxEntries >= 0)
    }

    fun literal(term: RealComb, relation: LinearOp, strict: Boolean, create: () -> Int): Int {
        val entries = term.intCoeffs.size.toLong() + term.realCoeffs.size + 1L
        cancellation.charge(entries)
        if (cancellation()) throw PolynomialSourceInterrupted()
        if (entries > maxEntries) return create()
        val key = Predicate(
            term.intCoeffs.filterValues { !it.isZero },
            term.realCoeffs.filterValues { !it.isZero },
            term.constant, relation, strict,
        )
        literals[key]?.let { return it }
        val literal = create()
        if (entries <= maxEntries - retainedEntries) {
            literals[key] = literal
            retainedEntries += entries.toInt()
        }
        return literal
    }
}

internal fun Compiler.Builder.realAbs(x: RealComb): RealComb = if (x.isConstant) {
    RealComb(emptyMap(), emptyMap(), if (x.constant.signum() < 0) x.constant.negated() else x.constant)
} else {
    val nonNeg = reifyRealRel(">=", x, RealComb(emptyMap(), emptyMap(), BigFraction.ZERO))
    realSelection(nonNeg, x, x.scaled(BigFraction.MINUS_ONE))
}

// `n ≤ r < n + 1` over a fresh unbounded integer; the strict half rides the delta-rational deciders.
internal fun Compiler.Builder.realFloor(r: RealComb): LinComb {
    val n = newInt(null, null)
    val nReal = LinComb(mapOf(n to 1), 0).toRealComb()
    factors.add(realRow(nReal.plus(r.scaled(BigFraction.MINUS_ONE)), LinearOp.LE))
    val fracGap = r.plus(nReal.scaled(BigFraction.MINUS_ONE))
        .plus(RealComb(emptyMap(), emptyMap(), BigFraction.MINUS_ONE))
    factors.add(realRow(fracGap, LinearOp.LE, strict = true))
    return LinComb(mapOf(n to 1), 0)
}

internal fun Compiler.Builder.realTerm(t: SExpr): RealComb = (evalTerm(t, Sort.REAL) as Res.R).comb

// Rejects a rational coefficient a double cannot carry exactly rather than mis-reporting the optimum.
internal fun Compiler.Builder.realObjective(t: SExpr, negate: Boolean): LinearObjectiveSpec {
    val comb0 = realTerm(t)
    val comb = if (negate) comb0.scaled(BigFraction.MINUS_ONE) else comb0
    val intCoeffs = LongArray(nextInt)
    for ((v, c) in comb.intCoeffs) {
        intCoeffs[v] = c.toExactLongOrNull()
            ?: smtUnsupported("objective coefficient is not an exact integer")
    }
    val realCoeffs = DoubleArray(nextReal)
    for ((v, c) in comb.realCoeffs) {
        realCoeffs[v] = c.toExactDoubleOrNull()
            ?: smtUnsupported("objective coefficient is not exactly representable")
    }
    val const = comb.constant.toExactLongOrNull()
        ?: smtUnsupported("objective constant is not an exact integer")
    return LinearObjectiveSpec(intCoefficients = intCoeffs, constant = const, realCoefficients = realCoeffs)
}

internal fun BigFraction.toExactLongOrNull(): Long? =
    toLongExactOrNull()?.takeIf { it != Long.MIN_VALUE }

private fun BigFraction.toExactDoubleOrNull(): Double? {
    val v = toDouble()
    val back = BigFraction.ofDouble(v) ?: return null
    return if (back == this) v else null
}
