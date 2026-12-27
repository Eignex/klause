package com.eignex.klause.compile

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.absBounds
import com.eignex.klause.lowering.intAbs
import com.eignex.klause.lowering.newIntExpression
import com.eignex.klause.lowering.newIntProduct
import com.eignex.klause.lowering.productBounds
import com.eignex.klause.model.IntAbs
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntDiv
import com.eignex.klause.model.IntElement
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntIfThenElse
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntMax
import com.eignex.klause.model.IntMin
import com.eignex.klause.model.IntMod
import com.eignex.klause.model.IntMul
import com.eignex.klause.model.IntPower
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.SetCard
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

// Replaces every non-affine subexpression with an aux var pinned by auxiliary constraints, so assertion and
// reification see only affine forms.
internal fun Lowering.lift(expr: IntExpr): IntExpr = when (expr) {
    is IntColumn, is IntLit -> expr
    is IntRef -> IntColumn(intVarOf(expr.name))
    is IntScale -> IntScale(expr.coeff, lift(expr.child))
    is IntSum -> IntSum(expr.children.map { lift(it) })
    is IntMin -> liftMinMax(expr.children, isMin = true)
    is IntMax -> liftMinMax(expr.children, isMin = false)
    is IntAbs -> liftAbs(expr.child)
    is IntIfThenElse -> liftIfThenElse(expr.cond, expr.thenE, expr.elseE)
    is IntElement -> liftElement(expr.index, expr.items)
    is IntMul -> liftMul(expr.left, expr.right)
    is IntPower -> liftPower(expr.base, expr.exponent)
    is IntDiv -> liftDivMod(expr.num, expr.den, returnRemainder = false)
    is IntMod -> liftDivMod(expr.num, expr.den, returnRemainder = true)
    is SetCard -> liftSetCard(expr)
}

// Truncated-toward-zero semantics (FlatZinc `int_div`/`int_mod`, as `kotlin.Int.rem`): `r` takes the sign
// of `n`, e.g. `(-7) mod 3 = -1` with `q = -2`. `d ≠ 0` is required up front rather than left to propagation.
internal fun Lowering.liftDivMod(num: IntExpr, den: IntExpr, returnRemainder: Boolean): IntExpr {
    val a = divModOperands.getOrPut(num) { materializeIntVar(lift(num)) }
    val b = divModOperands.getOrPut(den) { materializeIntVar(lift(den)) }
    require(0 !in intDomains[b]) { "div/mod requires denominator domain to exclude 0; got ${intDomains[b]}" }
    val res = divModRelations.retain(
        a,
        b,
        intDomains[a],
        intDomains[b],
        quotient = null,
        remainder = null,
        freshInt = { d -> newIntVar(d) },
        requireQuotient = !returnRemainder,
        freshBool = { newBoolVar() },
    )
    factors += res.factors
    val resultId = if (returnRemainder) res.remainder else res.quotient
    return IntColumn(resultId)
}

internal fun Lowering.liftMul(left: IntExpr, right: IntExpr): IntExpr {
    val l = lift(left)
    val r = lift(right)
    if (l is IntLit) return IntScale(l.value, r)
    if (r is IntLit) return IntScale(r.value, l)
    val a = materializeIntVar(l)
    val b = materializeIntVar(r)
    val aDom = intDomains[a]
    val bDom = intDomains[b]
    val productDomain = productBounds(aDom, bDom) ?: throw CheckedLongOverflowException(
        "IntMul cannot materialize a product outside the signed 64-bit range: $aDom * $bDom",
    )
    require(productDomain.min >= Int.MIN_VALUE && productDomain.max <= Int.MAX_VALUE) {
        "IntMul product domain overflows Int: $aDom * $bDom = [${productDomain.min}, ${productDomain.max}]"
    }
    val result = problemBuilder.newIntProduct(a, b, productDomain) { newIntVar(it) }
    return IntColumn(result)
}

// Force the lifted `expr` into a single column for factors that take raw int var ids, like `Product`.
internal fun Lowering.materializeIntVar(expr: IntExpr): Int = when (expr) {
    is IntColumn -> expr.id

    else -> {
        val d = domainOf(expr)
        val negative = subtract(Affine(emptyMap(), 0), affine(expr))
        val coefficients = HashMap<Int, Long>(negative.coeffs.size)
        for ((id, coefficient) in negative.coeffs) coefficients[id] = -coefficient.toLong()
        val expression = IntComb.Narrow(LinComb(coefficients, -negative.constant.toLong()))
        problemBuilder.newIntExpression(expression, d, freshInt = { newIntVar(it) })
    }
}

internal fun Lowering.liftAbs(child: IntExpr): IntExpr {
    val lifted = lift(child)
    val d = domainOf(lifted)
    val absolute = requireNotNull(absBounds(d)) {
        "IntAbs cannot materialize an absolute value outside the signed 64-bit range: $d"
    }
    val aux = newIntVar(IntDomain(0L, absolute.max))
    problemBuilder.intAbs(materializeIntVar(lifted), aux)
    return IntColumn(aux)
}

// The expression must already be lifted to the affine fragment.
internal fun Lowering.domainOf(expr: IntExpr): IntDomain = when (expr) {
    is IntColumn -> intDomains[expr.id]

    is IntLit -> IntDomain(expr.value.toLong(), expr.value.toLong())

    is IntScale -> {
        val c = expr.coeff.toLong()
        val d = domainOf(expr.child)
        // Fold in Long so a wide coefficient times a wide domain cannot wrap a 32-bit endpoint.
        val lo: Long
        val hi: Long
        if (c >= 0) {
            lo = mulExact(c, d.min)
            hi = mulExact(c, d.max)
        } else {
            lo = mulExact(c, d.max)
            hi = mulExact(c, d.min)
        }
        IntDomain(
            checkedInt(lo) { "IntScale domain min ($c · ${d.min})" }.toLong(),
            checkedInt(hi) { "IntScale domain max ($c · ${d.max})" }.toLong(),
        )
    }

    is IntSum -> {
        var lo = BIG_ZERO
        var hi = BIG_ZERO
        for (ch in expr.children) {
            val d = domainOf(ch)
            lo += bigIntOf(d.min)
            hi += bigIntOf(d.max)
        }
        IntDomain(
            checkedInt(lo.toLongExact()) { "IntSum domain min" }.toLong(),
            checkedInt(hi.toLongExact()) { "IntSum domain max" }.toLong(),
        )
    }

    else -> error("domainOf called on non-affine expression: $expr")
}

internal fun checkedInt(value: Long, what: () -> String): Int {
    require(value in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
        "Compiler lowering overflows Int: ${what()} = $value"
    }
    return value.toInt()
}

// Affine canonical form over column ids: Σ coeffs[id] * id + constant.
internal data class Affine(val coeffs: Map<Int, Int>, val constant: Int)

internal fun Lowering.affine(expr: IntExpr): Affine = when (expr) {
    is IntColumn -> Affine(mapOf(expr.id to 1), 0)

    is IntLit -> Affine(emptyMap(), expr.value)

    is IntScale -> {
        // Accumulate in Long and narrow once, so a wide coefficient cannot wrap the Int product silently.
        val a = affine(expr.child)
        val c = expr.coeff.toLong()
        val coeffs = HashMap<Int, Int>(a.coeffs.size)
        for ((k, v) in a.coeffs) coeffs[k] = checkedInt(v * c) { "affine coeff for '${describeInt(k)}' ($v · $c)" }
        Affine(coeffs, checkedInt(a.constant * c) { "affine constant (${a.constant} · $c)" })
    }

    is IntSum -> {
        val coeffs = HashMap<Int, Long>()
        var constant = 0L
        for (c in expr.children) {
            val a = affine(c)
            constant += a.constant
            for ((k, v) in a.coeffs) coeffs[k] = (coeffs[k] ?: 0L) + v
        }
        Affine(narrowCoeffs(coeffs), checkedInt(constant) { "affine sum constant" })
    }

    else -> error("affine() called on non-affine expression — caller must lift first: $expr")
}

private fun Lowering.narrowCoeffs(coeffs: Map<Int, Long>): Map<Int, Int> {
    val out = HashMap<Int, Int>(coeffs.size)
    for ((k, v) in coeffs) {
        if (v != 0L) out[k] = checkedInt(v) { "affine coeff for '${describeInt(k)}'" }
    }
    return out
}

internal fun Lowering.subtract(left: Affine, right: Affine): Affine {
    val coeffs = HashMap<Int, Long>(left.coeffs.size)
    for ((k, v) in left.coeffs) coeffs[k] = v.toLong()
    for ((k, v) in right.coeffs) coeffs[k] = (coeffs[k] ?: 0L) - v
    return Affine(
        narrowCoeffs(coeffs),
        checkedInt(left.constant.toLong() - right.constant) { "affine subtract constant" },
    )
}

internal data class LinearDifference(val coeffs: Map<Int, Long>, val constant: Long)

// Comparisons lower into Long bounds and coefficients, so keep the difference in Long to avoid
// Int.MIN_VALUE negation overflow.
internal fun subtractForComparison(left: Affine, right: Affine): LinearDifference {
    val coeffs = HashMap<Int, Long>(left.coeffs.size + right.coeffs.size)
    for ((k, v) in left.coeffs) {
        if (v != 0) coeffs[k] = v.toLong()
    }
    for ((k, v) in right.coeffs) {
        val updated = (coeffs[k] ?: 0L) - v.toLong()
        if (updated == 0L) coeffs.remove(k) else coeffs[k] = updated
    }
    return LinearDifference(coeffs, left.constant.toLong() - right.constant.toLong())
}

internal fun coeffsToArrays(coeffs: Map<Int, Long>): Pair<IntArray, LongArray> {
    val varIds = IntArray(coeffs.size)
    val coeffArr = LongArray(coeffs.size)
    var i = 0
    for ((id, c) in coeffs) {
        varIds[i] = id
        coeffArr[i] = c
        i++
    }
    return varIds to coeffArr
}
