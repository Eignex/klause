package com.eignex.klause.compile

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.LinComb
import com.eignex.klause.lowering.LinRelation
import com.eignex.klause.lowering.absBounds
import com.eignex.klause.lowering.columns
import com.eignex.klause.lowering.intAbs
import com.eignex.klause.lowering.intCombDiff
import com.eignex.klause.lowering.intVariableTerm
import com.eignex.klause.lowering.linearDomain
import com.eignex.klause.lowering.newIntExpression
import com.eignex.klause.lowering.newIntProduct
import com.eignex.klause.lowering.productBounds
import com.eignex.klause.lowering.scaleIntComb
import com.eignex.klause.lowering.sumIntCombs
import com.eignex.klause.lowering.withoutZeroTerms
import com.eignex.klause.model.IntAbs
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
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
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.plus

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
    val openDivisor = problemBuilder.isOpen(b)
    val open = problemBuilder.isOpen(a) || openDivisor
    val res = divModRelations.retain(
        a,
        b,
        intDomains[a],
        intDomains[b],
        quotient = null,
        remainder = null,
        freshInt = { d -> newIntVar(d) },
        requireQuotient = !returnRemainder || open,
        openDivisor = openDivisor,
        freshBool = { newBoolVar() },
    )
    if (open) markOpenDivision(a, b, res)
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
    if (problemBuilder.isOpen(a) || problemBuilder.isOpen(b)) return liftOpenProduct(a, b)
    val productDomain = productBounds(aDom, bDom) ?: throw CheckedLongOverflowException(
        "IntMul cannot materialize a product outside the signed 64-bit range: $aDom * $bDom",
    )
    val result = problemBuilder.newIntProduct(a, b, productDomain) { newIntVar(it) }
    return IntColumn(result)
}

// Force the lifted `expr` into a single column for factors that take raw int var ids, like `Product`.
internal fun Lowering.materializeIntVar(expr: IntExpr): Int = when (expr) {
    is IntColumn -> expr.id

    else -> {
        val form = affine(expr).withoutZeroTerms()
        if (form.columns.any(problemBuilder::isOpen)) {
            materializeOpenAffine(form)
        } else {
            problemBuilder.newIntExpression(form, domainOf(form))
        }
    }
}

internal fun Lowering.liftAbs(child: IntExpr): IntExpr {
    val operand = materializeIntVar(lift(child))
    val d = intDomains[operand]
    if (problemBuilder.isOpen(operand)) {
        val result = newIntVar(IntDomain(0L, Long.MAX_VALUE))
        markOpenInt(result, lower = false, upper = true)
        problemBuilder.intAbs(operand, result)
        return IntColumn(result)
    }
    val absolute = requireNotNull(absBounds(d)) {
        "IntAbs cannot materialize an absolute value outside the signed 64-bit range: $d"
    }
    val aux = newIntVar(IntDomain(0L, absolute.max))
    problemBuilder.intAbs(operand, aux)
    return IntColumn(aux)
}

internal fun Lowering.domainOf(form: IntComb): IntDomain = linearDomain(form, intDomains)
    ?: throw CheckedLongOverflowException("An integer expression leaves the signed 64-bit range")

// The expression must already be lifted to the affine fragment.
internal fun affine(expr: IntExpr): IntComb = when (expr) {
    is IntColumn -> intVariableTerm(expr.id)
    is IntLit -> IntComb.Narrow(LinComb(emptyMap(), expr.value.toLong()))
    is IntScale -> scaleIntComb(affine(expr.child), expr.coeff.toLong())
    is IntSum -> sumIntCombs(expr.children.map { affine(it) })
    else -> error("affine() called on non-affine expression — caller must lift first: $expr")
}

// `left - right` against a constant. A strict comparison becomes a non-strict one on the next integer.
internal fun Lowering.comparisonRow(expr: IntCompare): Pair<LinRelation, LinearOp> {
    val (op, delta) = when (expr.op) {
        IntCmpOp.LE -> LinearOp.LE to 0L
        IntCmpOp.LT -> LinearOp.LE to -1L
        IntCmpOp.GE -> LinearOp.GE to 0L
        IntCmpOp.GT -> LinearOp.GE to 1L
        IntCmpOp.EQ -> LinearOp.EQ to 0L
        IntCmpOp.NE -> LinearOp.NE to 0L
    }
    return intCombDiff(affine(lift(expr.left)), affine(lift(expr.right)), delta) to op
}
