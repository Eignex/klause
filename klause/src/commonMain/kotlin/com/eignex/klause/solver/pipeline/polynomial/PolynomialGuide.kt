package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Abs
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
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.children
import com.eignex.klause.ir.holds
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.postOrder
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CompensatedDoubleSum
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.math.pow

// Keep sums affine until a product or power needs them as operands. Every introduced coordinate follows its
// inputs in the seed and stays private to the guide. Only the original coordinates enter the source check.
internal class PolynomialGuide(
    private val source: NonlinearIntegerProblem,
    private val columns: SourceColumns,
    private val factors: MutableList<Factor>,
    private val realSteps: MutableList<(Sample, DoubleArray) -> Unit>,
    private val stop: ExecutionControl,
    private val work: WorkMeter?,
) {
    private val variables = HashMap<Int, GuideForm>()
    private val expressions = HashMap<PolynomialExpression, GuideForm>()
    private val magnitudes = HashMap<PolynomialExpression, Double>()
    private val literals = HashMap<PolynomialRealFormula, Int>()
    private val shadows = HashMap<Int, Int>()
    private val integralOutputs = HashSet<Int>()
    private val absoluteValues = HashMap<Int, Int>()
    var boolCount = source.boolCount
        private set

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
            when (formula) {
                is PolynomialRealFormula.And -> pending.addAll(formula.operands.asReversed())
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
                    val operands = formula.operands.map(::expression)
                    for (i in operands.indices) {
                        for (j in 0 until i) compare(operands[i], operands[j], PolynomialRelation.NE)
                    }
                }
                is PolynomialRealFormula.Constant -> Unit
                else -> assertLiteral(literal(formula))
            }
        }
    }

    private fun assertAtom(atom: PolynomialRealFormula.Atom, relation: PolynomialRelation) {
        if (relation == PolynomialRelation.EQ &&
            (directProduct(atom.left, atom.right) || directProduct(atom.right, atom.left))
        ) return
        compare(expression(atom.left), expression(atom.right), relation)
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
            is PolynomialRealFormula.Atom -> comparisonLiteral(expression(node.left), expression(node.right),
                node.relation)
            is PolynomialDistinct -> {
                val terms = node.operands.map(::expression)
                conjunction(buildList {
                    for (i in terms.indices) {
                        for (j in 0 until i) add(comparisonLiteral(terms[i], terms[j], PolynomialRelation.NE))
                    }
                })
            }
            is PolynomialSelection -> {
                val output = variable(node.result.index)
                val yes = comparisonLiteral(output, expression(node.whenTrue), PolynomialRelation.EQ)
                val no = comparisonLiteral(output, expression(node.whenFalse), PolynomialRelation.EQ)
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
        val difference = sum(listOf(left, right.scaled(BigFraction.MINUS_ONE)))
        if (difference.terms.isEmpty()) {
            if (lit != Lit.NONE) {
                val holds = relation.holds(difference.offset.compareTo(BigFraction.ZERO))
                assertLiteral(if (holds) lit else Lit.negate(lit))
            }
            return
        }
        if (difference.terms.keys.any(Term::isReal) && integral(difference)) {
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
        factors += Linear.exact(
            difference.terms.keys.toIntArray(), difference.terms.values.toList(), op, difference.offset.negated(),
            strict = relation == PolynomialRelation.LT || relation == PolynomialRelation.GT,
            reification = if (lit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT,
            activatorLit = lit,
        )
    }

    private fun integral(ref: Int): Boolean = Term.isInt(ref) || ref in integralOutputs

    private fun integral(form: GuideForm): Boolean = form.offset.isInteger &&
        form.terms.all { (ref, coefficient) -> integral(ref) && coefficient.isInteger }

    // Mixed rows are normalized by their largest coefficient or bound. Once that makes a unit gap smaller
    // than the row's rounding allowance, a floating disequality can reject adjacent integers.
    private fun GuideForm.resolvesUnitGap(): Boolean =
        abs(offset.toDouble()) * REAL_EXACT_ROUNDING_TOLERANCE < 1.0 &&
            terms.values.all { abs(it.toDouble()) * REAL_EXACT_ROUNDING_TOLERANCE < 1.0 }

    // Keep the unit step exact until both polarities have closed bounds. Rounding them together can then
    // admit an extra proposal for source checking without excluding the integer between two strict bounds.
    private fun integerComparison(difference: GuideForm, relation: PolynomialRelation, lit: Int) {
        val bound = difference.offset.negated()
        fun row(op: LinearOp, rhs: BigFraction, guard: Int = lit) {
            factors += Linear.exact(
                difference.terms.keys.toIntArray(), difference.terms.values.toList(), op, rhs,
                reification = if (guard == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
                activatorLit = guard,
            )
        }
        when (relation) {
            PolynomialRelation.EQ -> row(LinearOp.EQ, bound)
            PolynomialRelation.GE -> row(LinearOp.GE, bound)
            PolynomialRelation.LE -> row(LinearOp.LE, bound)
            PolynomialRelation.GT -> row(LinearOp.GE, bound + BigFraction.ONE)
            PolynomialRelation.LT -> row(LinearOp.LE, bound + BigFraction.MINUS_ONE)
            PolynomialRelation.NE -> {
                val lower = newLiteral()
                val upper = if (lit == Lit.NONE) Lit.negate(lower) else newLiteral().also {
                    factors += Clause(intArrayOf(Lit.negate(lit), lower, it))
                }
                row(LinearOp.LE, bound + BigFraction.MINUS_ONE, lower)
                row(LinearOp.GE, bound + BigFraction.ONE, upper)
            }
        }
    }

    private fun variable(coordinate: Int): GuideForm =
        variables.getOrPut(coordinate) { column(newReal()) }

    // Check before emitting any definitions, including those beneath a disjunction. An unrepresentable
    // comparison is left to source completion and its Boolean proxy, if any, stays free.
    private fun expression(root: PolynomialExpression): GuideForm? {
        val magnitude = magnitudes.postOrder(root, ::step, { it.children() }) { expr, args ->
            if (args.any { !it.isFinite() }) return@postOrder Double.POSITIVE_INFINITY
            when (expr) {
                is PolynomialExpression.Variable -> magnitude(variable(expr.id.index))
                is PolynomialExpression.Constant -> abs(expr.fraction().toDouble())
                is PolynomialExpression.Sum -> args.sum()
                // Scalar factors are collected separately, so a small multiplier cannot protect a partial product.
                is PolynomialExpression.Product -> args.fold(1.0) { a, b -> a * maxOf(1.0, b) }
                is PolynomialExpression.Power -> args.single().pow(expr.exponent)
            }
        }
        if (!magnitude.isFinite()) return null
        return expressions.postOrder(root, ::step, { it.children() }) { expr, args ->
            when (expr) {
                is PolynomialExpression.Variable -> variable(expr.id.index)
                is PolynomialExpression.Constant -> GuideForm(expr.fraction())
                is PolynomialExpression.Sum -> sum(args)
                is PolynomialExpression.Product -> product(args)
                is PolynomialExpression.Power -> power(args.single(), expr.exponent)
            }
        }
    }

    private fun magnitude(form: GuideForm): Double {
        val ref = form.reference ?: return abs(form.offset.toDouble())
        if (Term.isInt(ref)) {
            val id = Term.intVar(ref)
            val lo = columns.intLowers[id]?.toDouble() ?: -TWO_POW_63
            val hi = columns.intUppers[id]?.toDouble() ?: TWO_POW_63
            return maxOf(abs(lo), abs(hi))
        }
        // Real proposals are existential. Screen open sides at the same scale as the integer inputs.
        val id = Term.realVar(ref)
        val lo = columns.realLowers[id].takeIf(Double::isFinite) ?: -TWO_POW_63
        val hi = columns.realUppers[id].takeIf(Double::isFinite) ?: TWO_POW_63
        return maxOf(abs(lo), abs(hi))
    }

    private fun newReal(): Int {
        val id = columns.realLowers.size
        columns.realLowers += Double.NEGATIVE_INFINITY
        columns.realUppers += Double.POSITIVE_INFINITY
        return Term.ofRealVar(id)
    }

    private fun real(value: (Sample, DoubleArray) -> Double): Int {
        val ref = newReal()
        realSteps += { sample, values ->
            values[Term.realVar(ref)] = value(sample, values).takeIf(Double::isFinite) ?: 0.0
        }
        return ref
    }

    private fun materialize(form: GuideForm): Int {
        form.reference?.let { return it }
        val ref = real { sample, values ->
            val value = CompensatedDoubleSum()
            if (!value.add(form.offset.toDouble())) return@real 0.0
            for ((term, coefficient) in form.terms) {
                if (!value.add(coefficient.toDouble() * read(term, sample, values))) return@real 0.0
            }
            value.value()
        }
        if (form.offset.isZero && form.terms.values.singleOrNull() == BigFraction.ONE) {
            compare(form, column(ref), PolynomialRelation.EQ)
        } else {
            val error = roundingAllowance(form, ref)
            compare(form, sum(listOf(column(ref), error)), PolynomialRelation.LE)
            compare(form, sum(listOf(column(ref), error.scaled(BigFraction.MINUS_ONE))), PolynomialRelation.GE)
        }
        if (integral(form)) integralOutputs += ref
        form.reference = ref
        return ref
    }

    // The row normalizes its coefficients before multiplying. The seed multiplies before normalizing.
    // Allow for rounding on both sides, including large terms that cancel in the output.
    private fun roundingAllowance(form: GuideForm, output: Int): GuideForm {
        fun magnitude(ref: Int): GuideForm = column(absoluteValues.getOrPut(ref) {
            val input = Term.realVar(continuous(ref))
            val result = real { _, values -> abs(values[input]) }
            factors += Abs.real(input, Term.realVar(result))
            result
        })
        fun positive(value: BigFraction): BigFraction = if (value < BigFraction.ZERO) value.negated() else value
        val scale = sum(buildList {
            add(GuideForm(positive(form.offset)))
            add(magnitude(output))
            for ((ref, coefficient) in form.terms) add(magnitude(ref).scaled(positive(coefficient)))
        })
        return scale.scaled(checkNotNull(BigFraction.ofDouble(REAL_EXACT_ROUNDING_TOLERANCE)))
    }

    private fun product(args: List<GuideForm>): GuideForm {
        var scale = BigFraction.ONE
        var accumulated: GuideForm? = null
        for (arg in args) {
            step()
            if (arg.terms.isEmpty()) {
                scale *= arg.offset
            } else {
                val previous = accumulated
                accumulated = if (previous == null) arg else {
                    column(multiply(materialize(previous), materialize(arg)))
                }
            }
        }
        return accumulated?.scaled(scale) ?: GuideForm(scale)
    }

    // Even when every input fits its search window, intermediate values need not fit a word. Continuous
    // columns give the walk a score without imposing an integer domain on an unnamed subexpression.
    private fun continuous(ref: Int): Int = if (Term.isReal(ref)) ref else shadows.getOrPut(ref) {
        materialize(GuideForm(BigFraction.ZERO, mapOf(ref to BigFraction.ONE)))
    }

    private fun multiply(a: Int, b: Int): Int {
        val right = if (Term.isInt(a)) continuous(b) else b
        val output = real { sample, values -> read(a, sample, values) * read(right, sample, values) }
        if (integral(a) && integral(b)) integralOutputs += output
        val z = Term.realVar(output)
        factors += when {
            Term.isInt(a) -> Product.mixed(Term.intVar(a), Term.realVar(right), z)
            Term.isInt(b) -> Product.mixed(Term.intVar(b), Term.realVar(a), z)
            else -> Product.real(Term.realVar(a), Term.realVar(b), z)
        }
        return output
    }

    private fun power(form: GuideForm, exponent: Int): GuideForm {
        if (exponent == 0) return GuideForm(BigFraction.ONE)
        if (exponent == 1) return form
        val x = Term.realVar(continuous(materialize(form)))
        val output = real { _, values -> values[x].pow(exponent) }
        if (integral(form)) integralOutputs += output
        factors += Power(Power.Coordinate.Real(SourceRealId(x)), exponent,
            Power.Coordinate.Real(SourceRealId(Term.realVar(output))))
        return column(output)
    }
}

private fun read(ref: Int, sample: Sample, reals: DoubleArray): Double =
    if (Term.isInt(ref)) sample.intValue(Term.intVar(ref)).toDouble() else reals[Term.realVar(ref)]

private class GuideForm(val offset: BigFraction, val terms: Map<Int, BigFraction> = emptyMap()) {
    var reference: Int? = null

    fun scaled(scale: BigFraction): GuideForm = when (scale) {
        BigFraction.ONE -> this
        BigFraction.ZERO -> GuideForm(BigFraction.ZERO)
        else -> GuideForm(offset * scale, terms.mapValues { it.value * scale })
    }
}

private fun column(ref: Int) = GuideForm(BigFraction.ZERO, mapOf(ref to BigFraction.ONE)).also { it.reference = ref }

private fun sum(forms: List<GuideForm>): GuideForm {
    var offset = BigFraction.ZERO
    val terms = LinkedHashMap<Int, BigFraction>()
    for (form in forms) {
        offset += form.offset
        for ((term, coefficient) in form.terms) {
            val value = (terms[term] ?: BigFraction.ZERO) + coefficient
            if (value.isZero) terms.remove(term) else terms[term] = value
        }
    }
    return GuideForm(offset, terms)
}

private fun BigFraction.asLong(): Long? = if (isInteger && num.fitsLong()) num.toLongExact() else null

private fun PolynomialRelation.complement(): PolynomialRelation = when (this) {
    PolynomialRelation.EQ -> PolynomialRelation.NE
    PolynomialRelation.NE -> PolynomialRelation.EQ
    PolynomialRelation.GE -> PolynomialRelation.LT
    PolynomialRelation.GT -> PolynomialRelation.LE
    PolynomialRelation.LE -> PolynomialRelation.GT
    PolynomialRelation.LT -> PolynomialRelation.GE
}
