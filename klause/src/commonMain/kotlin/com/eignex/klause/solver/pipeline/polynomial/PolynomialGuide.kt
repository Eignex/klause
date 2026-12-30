package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.REAL_EXACT_ROUNDING_TOLERANCE
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.children
import com.eignex.klause.ir.complement
import com.eignex.klause.ir.holds
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.postOrder
import com.eignex.klause.util.powerBySquaring
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs

// The formula of a nonlinear integer problem as a guide. Only the original coordinates enter the source check.
internal class PolynomialGuide(
    private val source: NonlinearIntegerProblem,
    private val columns: SourceColumns,
    private val factors: MutableList<Factor>,
    private val realSteps: MutableList<(Sample, DoubleArray) -> Unit>,
    private val stop: ExecutionControl,
    private val work: WorkMeter?,
) {
    private val variables = HashMap<Int, GuideForm>()
    private val forms = PolynomialGuideTerms(columns, factors, realSteps, variables, ::step)
    private val literals = HashMap<PolynomialRealFormula, Int>()
    private val coordToInt = HashMap<Int, Int>(source.integerCoordinates.size).apply {
        source.integerCoordinates.forEachIndexed { id, coordinate -> put(coordinate, id) }
    }
    private val conjuncts = ArrayList<GuideConjunct>()
    var boolCount = source.boolCount
        private set

    private class GuideConjunct(
        val formula: PolynomialRealFormula,
        val startFactor: Int,
        val endFactor: Int,
    )

    init {
        source.integerCoordinates.forEachIndexed { id, coordinate ->
            variables[coordinate] = columns.wideIntPins[id]?.let { GuideForm(it) } ?: column(Term.ofIntVar(id))
        }
        source.realCoordinates.forEachIndexed { id, coordinate -> variables[coordinate] = column(Term.ofRealVar(id)) }
    }

    private class Interrupted : Exception()

    private fun step() {
        if (stop()) throw Interrupted()
        work?.charge(1L)
    }

    fun lower() {
        try {
            expand()
        } catch (_: Interrupted) {
            // A partial guide may contain dangling auxiliary references. Leave only the source columns.
            factors.clear()
            realSteps.clear()
            conjuncts.clear()
            boolCount = source.boolCount
            val ints = source.integerCoordinates.size
            val reals = source.realCoordinates.size
            columns.intLowers.subList(ints, columns.intLowers.size).clear()
            columns.intUppers.subList(ints, columns.intUppers.size).clear()
            columns.realLowers.subList(reals, columns.realLowers.size).clear()
            columns.realUppers.subList(reals, columns.realUppers.size).clear()
        }
    }

    private fun expand() {
        val pending = ArrayDeque<PolynomialRealFormula>()
        val seen = HashSet<PolynomialRealFormula>()
        pending.addLast(source.formula)
        while (pending.isNotEmpty()) {
            step()
            val formula = pending.removeLast()
            if (!seen.add(formula)) continue
            if (formula is PolynomialRealFormula.And) {
                pending.addAll(formula.operands.asReversed())
                continue
            }
            if (formula is PolynomialRealFormula.Constant) continue
            val startFactor = factors.size
            when (formula) {
                is PolynomialRealFormula.Atom -> assertAtom(formula, formula.relation)
                is PolynomialRealFormula.Not -> {
                    val child = formula.operand
                    if (child is PolynomialRealFormula.Atom) assertAtom(child, child.relation.complement())
                    else assertLiteral(literal(formula))
                }
                is PolynomialRealFormula.Or -> {
                    val clause = formula.operands.map(::literal)
                    if (clause.isNotEmpty()) factors += Clause(clause.toIntArray())
                }
                is PolynomialDistinct -> {
                    val operands = formula.operands.map(forms::expression)
                    for (i in operands.indices) {
                        for (j in 0 until i) compare(operands[i], operands[j], PolynomialRelation.NE)
                    }
                }
                else -> assertLiteral(literal(formula))
            }
            conjuncts += GuideConjunct(formula, startFactor, factors.size)
        }
    }

    // Attributes a refutation of `candidate` to the guide factors of violated source conjuncts. When a violated
    // conjunct had no guide factors (for example, an overflowing high-degree term was dropped), returns empty so
    // the walk engages zero-feedback backoff rather than bumping unrelated weights.
    fun refutingFactors(candidate: Sample, wideIntPins: Map<Int, BigFraction>): IntArray {
        if (conjuncts.isEmpty()) return emptyIntArray()
        val budget = longArrayOf(POLYNOMIAL_GUIDE_REFUTATION_EVAL_BUDGET)
        val violated = IntArrayList()
        val unresolved = IntArrayList()
        var violatedUnmodeled = false
        for (entry in conjuncts) {
            if (budget[0] <= 0L) break
            val holds = evalDiscreteFormula(entry.formula, candidate, coordToInt, wideIntPins, budget)
            when (holds) {
                false -> if (entry.startFactor < entry.endFactor) {
                    for (f in entry.startFactor until entry.endFactor) violated.add(f)
                } else {
                    violatedUnmodeled = true
                }
                null -> if (entry.startFactor < entry.endFactor) {
                    for (f in entry.startFactor until entry.endFactor) unresolved.add(f)
                }
                true -> Unit
            }
        }
        return when {
            violated.size > 0 -> violated.toIntArray()
            violatedUnmodeled -> emptyIntArray()
            source.realCoordinates.isNotEmpty() && unresolved.size > 0 -> unresolved.toIntArray()
            else -> emptyIntArray()
        }
    }

    private fun assertAtom(atom: PolynomialRealFormula.Atom, relation: PolynomialRelation) {
        if (relation == PolynomialRelation.EQ &&
            (directProduct(atom.left, atom.right) || directProduct(atom.right, atom.left))
        ) return
        compare(forms.expression(atom.left), forms.expression(atom.right), relation)
    }

    // A named or fixed integer output lets a single product repair either operand directly.
    private fun directProduct(left: PolynomialExpression, right: PolynomialExpression): Boolean {
        fun integer(expr: PolynomialExpression): Int? {
            val id = (expr as? PolynomialExpression.Variable)?.id?.index ?: return null
            return variables[id]?.reference?.takeIf(Term::isInt)?.let(Term::intVar)
        }
        val operands = when (left) {
            is PolynomialExpression.Product -> left.operands.takeIf { it.size >= 2 } ?: return false
            is PolynomialExpression.Power -> listOf(left.base)
            else -> return false
        }
        val a = integer(operands.first()) ?: return false
        val b = integer(operands.last()) ?: return false
        // A chain of products at zero offers no inverse step. A power can propose its integer roots directly.
        if (operands.size > 2) {
            if (a != b) return false
            for (i in 1 until operands.lastIndex) {
                step()
                if (integer(operands[i]) != a) return false
            }
        }
        val output = integer(right) ?: run {
            val value = (right as? PolynomialExpression.Constant)?.fraction()?.asLong() ?: return false
            val id = columns.intLowers.size
            columns.intLowers += value
            columns.intUppers += value
            id
        }
        factors += when {
            left is PolynomialExpression.Power -> Power(a, left.exponent, output)
            operands.size > 2 -> Power(a, operands.size, output)
            else -> Product(a, b, output)
        }
        return true
    }

    private fun newLiteral(): Int = Lit.make(boolCount++, true)

    private fun assertLiteral(lit: Int) {
        factors += Clause(intArrayOf(lit))
    }

    private fun constant(value: Boolean): Int = newLiteral().also {
        assertLiteral(if (value) it else Lit.negate(it))
    }

    private fun literal(root: PolynomialRealFormula): Int =
        literals.postOrder(root, ::step, { it.children() }, ::combine)

    private fun combine(node: PolynomialRealFormula, args: List<Int>): Int =
        when (node) {
            is PolynomialRealFormula.Constant -> constant(node.value)
            is PolynomialRealFormula.BooleanVariable -> Lit.make(node.id.index, true)
            is PolynomialRealFormula.Not -> Lit.negate(args.single())
            is PolynomialRealFormula.And -> conjunction(args)
            is PolynomialRealFormula.Or -> Lit.negate(conjunction(args.map(Lit::negate)))
            is PolynomialRealFormula.Atom -> comparisonLiteral(
                forms.expression(node.left), forms.expression(node.right), node.relation,
            )
            is PolynomialDistinct -> {
                val terms = node.operands.map(forms::expression)
                conjunction(buildList {
                    for (i in terms.indices) {
                        for (j in 0 until i) add(comparisonLiteral(terms[i], terms[j], PolynomialRelation.NE))
                    }
                })
            }
            is PolynomialSelection -> {
                val output = forms.variable(node.result.index)
                val yes = comparisonLiteral(output, forms.expression(node.whenTrue), PolynomialRelation.EQ)
                val no = comparisonLiteral(output, forms.expression(node.whenFalse), PolynomialRelation.EQ)
                val condition = args.single()
                Lit.negate(conjunction(listOf(
                    Lit.negate(conjunction(listOf(condition, yes))),
                    Lit.negate(conjunction(listOf(Lit.negate(condition), no))),
                )))
            }
        }

    private fun conjunction(inputs: List<Int>): Int {
        if (inputs.isEmpty()) return constant(true)
        if (inputs.size == 1) return inputs.single()
        val result = newLiteral()
        for (input in inputs) {
            step()
            factors += Clause(intArrayOf(Lit.negate(result), input))
        }
        factors += Clause(IntArray(inputs.size + 1) { if (it == inputs.size) result else Lit.negate(inputs[it]) })
        return result
    }

    private fun comparisonLiteral(left: GuideForm?, right: GuideForm?, relation: PolynomialRelation): Int =
        newLiteral().also { compare(left, right, relation, it) }

    private fun compare(left: GuideForm?, right: GuideForm?, relation: PolynomialRelation, lit: Int = Lit.NONE) {
        step()
        if (left == null || right == null) return
        val difference = left - right
        if (difference.terms.isEmpty()) {
            if (lit != Lit.NONE) {
                val holds = relation.holds(difference.offset.compareTo(BigFraction.ZERO))
                assertLiteral(if (holds) lit else Lit.negate(lit))
            }
            return
        }
        if (difference.terms.keys.any(Term::isReal) && forms.integral(difference)) {
            val equality = relation == PolynomialRelation.EQ || relation == PolynomialRelation.NE
            if (!equality || !difference.resolvesUnitGap()) {
                integerComparison(difference, relation, lit)
                if (lit != Lit.NONE) integerComparison(difference, relation.complement(), Lit.negate(lit))
                return
            }
        }
        val op = when (relation) {
            PolynomialRelation.EQ -> LinearOp.EQ
            PolynomialRelation.NE -> LinearOp.NE
            PolynomialRelation.GE, PolynomialRelation.GT -> LinearOp.GE
            PolynomialRelation.LE, PolynomialRelation.LT -> LinearOp.LE
        }
        factors += difference.row(
            op, strict = relation == PolynomialRelation.LT || relation == PolynomialRelation.GT,
            reification = if (lit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT,
            activatorLit = lit,
        )
    }

    // Mixed rows are normalized by their largest coefficient or bound. Once that makes a unit gap smaller
    // than the row's rounding allowance, a floating disequality can reject adjacent integers.
    private fun GuideForm.resolvesUnitGap(): Boolean =
        abs(offset.toDouble()) * REAL_EXACT_ROUNDING_TOLERANCE < 1.0 &&
            terms.values.all { abs(it.toDouble()) * REAL_EXACT_ROUNDING_TOLERANCE < 1.0 }

    // Keep the unit step exact until both polarities have closed bounds. Rounding them together can then
    // admit an extra proposal for source checking without excluding the integer between two strict bounds.
    private fun integerComparison(difference: GuideForm, relation: PolynomialRelation, lit: Int) {
        fun row(op: LinearOp, slack: BigFraction = BigFraction.ZERO, guard: Int = lit) {
            factors += difference.row(
                op, slack,
                reification = if (guard == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
                activatorLit = guard,
            )
        }
        when (relation) {
            PolynomialRelation.EQ -> row(LinearOp.EQ)
            PolynomialRelation.GE -> row(LinearOp.GE)
            PolynomialRelation.LE -> row(LinearOp.LE)
            PolynomialRelation.GT -> row(LinearOp.GE, BigFraction.ONE)
            PolynomialRelation.LT -> row(LinearOp.LE, BigFraction.MINUS_ONE)
            PolynomialRelation.NE -> {
                val lower = newLiteral()
                val upper = if (lit == Lit.NONE) Lit.negate(lower) else newLiteral().also {
                    factors += Clause(intArrayOf(Lit.negate(lit), lower, it))
                }
                row(LinearOp.LE, BigFraction.MINUS_ONE, lower)
                row(LinearOp.GE, BigFraction.ONE, upper)
            }
        }
    }
}

private fun BigFraction.asLong(): Long? = if (isInteger && num.fitsLong()) num.toLongExact() else null

private fun evalDiscreteFormula(
    formula: PolynomialRealFormula,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): Boolean? {
    if (--budget[0] <= 0L) return null
    return when (formula) {
        is PolynomialRealFormula.Constant -> formula.value
        is PolynomialRealFormula.BooleanVariable -> candidate.boolValue(formula.id.index)
        is PolynomialRealFormula.Not ->
            evalDiscreteFormula(formula.operand, candidate, coordToInt, wideIntPins, budget)?.not()
        is PolynomialRealFormula.And -> evalAll(formula.operands, candidate, coordToInt, wideIntPins, budget)
        is PolynomialRealFormula.Or -> evalAny(formula.operands, candidate, coordToInt, wideIntPins, budget)
        is PolynomialRealFormula.Atom -> {
            val left = evalDiscreteExpr(formula.left, candidate, coordToInt, wideIntPins, budget) ?: return null
            val right = evalDiscreteExpr(formula.right, candidate, coordToInt, wideIntPins, budget) ?: return null
            formula.relation.holds(left.compareTo(right))
        }
        is PolynomialDistinct -> evalDistinct(formula.operands, candidate, coordToInt, wideIntPins, budget)
        is PolynomialSelection -> {
            val cond = evalDiscreteFormula(formula.condition, candidate, coordToInt, wideIntPins, budget)
                ?: return null
            val result = intCoordValue(formula.result.index, candidate, coordToInt, wideIntPins) ?: return null
            val branch = evalDiscreteExpr(
                if (cond) formula.whenTrue else formula.whenFalse, candidate, coordToInt, wideIntPins, budget,
            ) ?: return null
            result == branch
        }
    }
}

private fun evalAll(
    operands: List<PolynomialRealFormula>,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): Boolean? {
    var unknown = false
    for (op in operands) {
        when (evalDiscreteFormula(op, candidate, coordToInt, wideIntPins, budget)) {
            false -> return false
            null -> unknown = true
            true -> Unit
        }
    }
    return if (unknown) null else true
}

private fun evalAny(
    operands: List<PolynomialRealFormula>,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): Boolean? {
    var unknown = false
    for (op in operands) {
        when (evalDiscreteFormula(op, candidate, coordToInt, wideIntPins, budget)) {
            true -> return true
            null -> unknown = true
            false -> Unit
        }
    }
    return if (unknown) null else false
}

private fun evalDistinct(
    operands: List<PolynomialExpression>,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): Boolean? {
    val values = ArrayList<BigFraction>(operands.size)
    for (op in operands) {
        values += evalDiscreteExpr(op, candidate, coordToInt, wideIntPins, budget) ?: return null
    }
    for (i in values.indices) {
        for (j in 0 until i) if (values[i] == values[j]) return false
    }
    return true
}

private fun intCoordValue(
    coord: Int,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
): BigFraction? {
    val id = coordToInt[coord] ?: return null
    return wideIntPins[id] ?: BigFraction.ofLong(candidate.intValue(id))
}

private fun evalDiscreteExpr(
    expr: PolynomialExpression,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): BigFraction? {
    if (--budget[0] <= 0L) return null
    return when (expr) {
        is PolynomialExpression.Constant -> expr.fraction().takeIf {
            it.maxBitLength() <= POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS
        }
        is PolynomialExpression.Variable -> intCoordValue(expr.id.index, candidate, coordToInt, wideIntPins)?.takeIf {
            it.maxBitLength() <= POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS
        }
        is PolynomialExpression.Sum -> evalSum(expr.operands, candidate, coordToInt, wideIntPins, budget)
        is PolynomialExpression.Product -> evalProduct(expr.operands, candidate, coordToInt, wideIntPins, budget)
        is PolynomialExpression.Power -> {
            val base = evalDiscreteExpr(expr.base, candidate, coordToInt, wideIntPins, budget) ?: return null
            evalBoundedPower(base, expr.exponent, budget)
        }
    }
}

private fun evalSum(
    operands: List<PolynomialExpression>,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): BigFraction? {
    var total = BigFraction.ZERO
    for (op in operands) {
        val value = evalDiscreteExpr(op, candidate, coordToInt, wideIntPins, budget) ?: return null
        total += value
        if (total.maxBitLength() > POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS) return null
    }
    return total
}

private fun evalProduct(
    operands: List<PolynomialExpression>,
    candidate: Sample,
    coordToInt: Map<Int, Int>,
    wideIntPins: Map<Int, BigFraction>,
    budget: LongArray,
): BigFraction? {
    var total = BigFraction.ONE
    for (op in operands) {
        val value = evalDiscreteExpr(op, candidate, coordToInt, wideIntPins, budget) ?: return null
        if (value.isZero) return BigFraction.ZERO
        if (total.maxBitLength() + value.maxBitLength() > POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS) return null
        total *= value
    }
    return total
}

private fun evalBoundedPower(base: BigFraction, exponent: Int, budget: LongArray): BigFraction? {
    if (exponent == 0 || base == BigFraction.ONE) return BigFraction.ONE
    if (base.isZero) return BigFraction.ZERO
    if (base == BigFraction.MINUS_ONE) return if (exponent and 1 == 0) BigFraction.ONE else BigFraction.MINUS_ONE
    if ((base.maxBitLength() - 1L) * exponent > POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS) return null
    return powerBySquaring(base, BigFraction.ONE, exponent, step = {}) { a, b ->
        if (--budget[0] <= 0L) return null
        if (a.maxBitLength() + b.maxBitLength() > POLYNOMIAL_GUIDE_REFUTATION_EVAL_MAX_BITS) return null
        a * b
    }
}
