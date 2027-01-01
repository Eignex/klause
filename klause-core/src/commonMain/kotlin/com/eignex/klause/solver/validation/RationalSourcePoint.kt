package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
sealed interface LinearSourceCheck {
    @InternalKlauseApi
    class Accepted(val witness: LinearSourceWitness) : LinearSourceCheck

    @InternalKlauseApi
    data object Rejected : LinearSourceCheck

    @InternalKlauseApi
    data object Declined : LinearSourceCheck
}

@InternalKlauseApi
fun interface SourceFunctionWitnessChecker {
    fun check(
        functions: List<SourceNumericalFunction>,
        values: List<BigFraction>,
        absolute: BigFraction,
        relative: BigFraction,
        stop: ExecutionControl,
        stoppedAfterVisit: () -> Boolean,
        recordViolation: (BigFraction) -> Unit,
    ): LinearSourceCheck?
}

// Checks declaration-order rational coordinates against an affine linear source without numerical function rows.
@InternalKlauseApi
fun checkAffineLinearSourceWitness(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
): LinearSourceCheck =
    if (stop()) LinearSourceCheck.Declined else RationalSourcePoint(source, values, stop).check()

@InternalKlauseApi
class RationalSourcePoint(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
    private val checkFunctions: SourceFunctionWitnessChecker? = null,
) : ResidualPointCheck<BigFraction>(source, ArrayList(values), stop, quadratic) {
    private val tolerance = source.semantics.effective.feasibilityTolerance ?: SourceTolerance()
    private val rationalTolerance = RationalTolerance.of(tolerance)
    override val zero: BigFraction get() = BigFraction.ZERO
    override val absolute get() = rationalTolerance.absolute
    override val relative get() = rationalTolerance.relative
    override val readsRelative = !relative.isZero
    private var violation = BigFraction.ZERO

    override fun decide(): LinearSourceCheck {
        evaluateGraph()
        if (coordinates.size != source.variableValues.size) reject()
        val scale = if (tolerance.isExact) null else source.toleranceRowScale(stop) ?: decline()
        checkDeclarations(source.variableValues)
        val scaledRows = checkRows(scale)
        checkExtensions()
        val functions = quadratic?.functions.orEmpty()
        if (functions.isNotEmpty()) {
            requireNotNull(checkFunctions) { "source function witnesses require a function checker" }
                .check(functions, coordinates, absolute, relative, stop, ::visited) { record(it) }
                ?.let { return it }
        }
        val objective = source.objective?.let { sum(it.termValues, it.constant.fraction()) }
        if (stop()) decline()
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            quadratic?.affine ?: source, coordinates, objective, violation.isZero, violation, scaledRows, quadratic,
        ))
    }

    // Every operand after the first costs a comparison, which the walk leaves uncharged.
    override fun evaluate(definition: QuadraticSourceDefinition): BigFraction {
        if (definition is QuadraticSourceDefinition.Extremum) stop.charge(definition.operands.size - 1L)
        return super.evaluate(definition)
    }

    // Lifted products can grow without bound, so each is charged its width before it is formed.
    override fun product(left: BigFraction, right: BigFraction): BigFraction {
        if (left.isZero || right.isZero) return BigFraction.ZERO
        if (!boundedWitnessOperands(left, right, stop)) decline()
        return left * right
    }

    override fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): BigFraction =
        terms.fold(constant.fraction()) { value, term ->
            value + product(term.coefficient.fraction(), coordinates[term.column])
        }

    override fun reciprocal(value: BigFraction): BigFraction = if (value.isZero) reject() else value.reciprocal()

    override fun irrational(definition: QuadraticSourceDefinition.Irrational): BigFraction = decline()

    override fun extremum(values: List<BigFraction>, maximum: Boolean): BigFraction =
        values.reduce { best, value -> if ((value > best) == maximum) value else best }

    override fun sign(value: BigFraction): Int = value.signum()

    override fun comparand(value: LinearSourcePredicate.Affine): BigFraction = sum(value.terms, value.constant)

    override fun distinct(node: LinearSourcePredicate.Distinct): Boolean {
        val operands = node.operands.map { comparand(it) }
        return operands.toSet().size == operands.size
    }

    override fun matches(value: BigFraction, one: Boolean): Boolean =
        value == if (one) BigFraction.ONE else BigFraction.ZERO

    override fun isDeclaredInteger(id: Int, binary: Boolean): Boolean = coordinates[id].isDeclaredInteger(binary)

    override fun measure(row: LinearSourceRow): Pair<BigFraction, BigFraction> {
        var activity = BigFraction.ZERO
        var magnitude = BigFraction.ZERO
        for (term in row.termValues) {
            visit()
            val value = term.coefficient.fraction() * coordinates[term.column]
            activity += value
            magnitude += value.abs()
        }
        return activity to magnitude
    }

    override fun rowSlack(exponent: Int): BigFraction = rationalTolerance.rowSlack(exponent)

    override fun exceedsAbsolute(missed: BigFraction): Boolean = missed > absolute

    override fun constant(value: BigFraction): BigFraction = value
    override fun constant(value: SemanticRational): BigFraction = value.fraction()
    override fun compare(left: BigFraction, right: BigFraction): Int = left.compareTo(right)
    override fun negate(value: BigFraction): BigFraction = value.negated()
    override fun magnitudeOf(value: BigFraction): BigFraction = value.abs()
    override fun add(left: BigFraction, right: BigFraction): BigFraction = left + right
    override fun subtract(left: BigFraction, right: BigFraction): BigFraction = left - right
    override fun multiply(left: BigFraction, right: BigFraction): BigFraction = left * right

    override fun sum(values: List<BigFraction>): BigFraction =
        values.fold(BigFraction.ZERO) { total, value -> total + value }

    override fun covered(miss: BigFraction, slack: BigFraction): BigFraction? =
        if (miss > slack) null else larger(miss, BigFraction.ZERO)

    override fun record(missed: BigFraction) {
        if (missed > violation) violation = missed
    }

    private fun sum(terms: List<LinearSourceTerm>, constant: BigFraction): BigFraction =
        terms.fold(constant) { value, term ->
            visit()
            value + term.coefficient.fraction() * coordinates[term.column]
        }
}

@InternalKlauseApi
fun BigFraction.isDeclaredInteger(binary: Boolean): Boolean =
    isInteger && (!binary || isZero || this == BigFraction.ONE)
