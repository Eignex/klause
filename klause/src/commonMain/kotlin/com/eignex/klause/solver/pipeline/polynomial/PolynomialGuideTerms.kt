package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.REAL_EXACT_ROUNDING_TOLERANCE
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.children
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.postOrder
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CompensatedDoubleSum
import kotlin.math.abs
import kotlin.math.pow

// Lowers polynomial expressions to affine forms over the columns of a local search guide. Sums stay affine until a
// product or power needs them as operands. Every introduced coordinate follows its inputs in the seed and stays
// private to the guide. A [relaxed] guide defines them by float equations, which the search grades under the solve
// tolerance and can solve for the coordinate; otherwise a definition holds up to the rounding of its own evaluation.
internal class PolynomialGuideTerms(
    private val columns: SourceColumns,
    private val factors: MutableList<Factor>,
    private val realSteps: MutableList<(Sample, DoubleArray) -> Unit>,
    private val variables: MutableMap<Int, GuideForm>,
    private val step: () -> Unit,
    private val relaxed: Boolean = false,
) {
    private val expressions = HashMap<PolynomialExpression, GuideForm>()
    private val magnitudes = HashMap<PolynomialExpression, Double>()
    private val shadows = HashMap<Int, Int>()
    private val integralOutputs = HashSet<Int>()
    private val absoluteValues = HashMap<Int, Int>()

    private fun integral(ref: Int): Boolean = Term.isInt(ref) || ref in integralOutputs

    fun integral(form: GuideForm): Boolean = form.offset.isInteger &&
        form.terms.all { (ref, coefficient) -> integral(ref) && coefficient.isInteger }

    fun variable(coordinate: Int): GuideForm =
        variables.getOrPut(coordinate) { column(newReal()) }

    // Check before emitting any definitions, including those beneath a disjunction. An unrepresentable
    // comparison is left to source completion and its Boolean proxy, if any, stays free.
    fun expression(root: PolynomialExpression): GuideForm? {
        val magnitude = magnitudes.postOrder(root, step, { it.children() }) { expr, args ->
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
        return expressions.postOrder(root, step, { it.children() }) { expr, args ->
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
        val residual = form - column(ref)
        if (relaxed) {
            factors += residual.floatRow(LinearOp.EQ)
        } else if (form.offset.isZero && form.terms.values.singleOrNull() == BigFraction.ONE) {
            factors += residual.row(LinearOp.EQ)
        } else {
            val error = roundingAllowance(form, ref)
            factors += (residual - error).row(LinearOp.LE)
            factors += sum(listOf(residual, error)).row(LinearOp.GE)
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

internal class GuideForm(val offset: BigFraction, val terms: Map<Int, BigFraction> = emptyMap()) {
    var reference: Int? = null

    fun scaled(scale: BigFraction): GuideForm = when (scale) {
        BigFraction.ONE -> this
        BigFraction.ZERO -> GuideForm(BigFraction.ZERO)
        else -> GuideForm(offset * scale, terms.mapValues { it.value * scale })
    }

    operator fun minus(other: GuideForm): GuideForm = sum(listOf(this, other.scaled(BigFraction.MINUS_ONE)))

    // This form compared with zero, or with [slack] added to that side.
    fun row(
        op: LinearOp,
        slack: BigFraction = BigFraction.ZERO,
        strict: Boolean = false,
        reification: Linear.Reification = Linear.Reification.NONE,
        activatorLit: Int = Lit.NONE,
    ): Linear = Linear.exact(
        terms.keys.toIntArray(), terms.values.toList(), op, slack - offset, strict, reification, activatorLit,
    )

    // [row] over binary64 coefficients, unless one of them leaves its range.
    fun floatRow(
        op: LinearOp,
        reification: Linear.Reification = Linear.Reification.NONE,
        activatorLit: Int = Lit.NONE,
    ): Linear {
        val weights = terms.mapValues { it.value.toDouble() }
        val bound = -offset.toDouble()
        if (!bound.isFinite() || weights.values.any { !it.isFinite() || it == 0.0 }) {
            return row(op, reification = reification, activatorLit = activatorLit)
        }
        val (ints, reals) = weights.entries.partition { Term.isInt(it.key) }
        return Linear.real(
            intVars = IntArray(ints.size) { Term.intVar(ints[it].key) },
            intCoeffs = DoubleArray(ints.size) { ints[it].value },
            realVars = IntArray(reals.size) { Term.realVar(reals[it].key) },
            realCoeffs = DoubleArray(reals.size) { reals[it].value },
            op = op,
            bound = bound,
            reification = reification,
            activatorLit = activatorLit,
        )
    }
}

internal fun column(ref: Int) = GuideForm(BigFraction.ZERO, mapOf(ref to BigFraction.ONE)).also { it.reference = ref }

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
