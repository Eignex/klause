package com.eignex.klause.solver.source

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class PreparedFactorQuadratic(
    val original: Problem,
    val objective: QuadraticObjectiveSpec,
    val maximize: Boolean,
    val lowered: Problem,
    val linearObjective: LinearObjective,
    private val auxiliaries: ObjectiveAuxiliaries,
) {
    val sourceFactorCount: Int get() = original.numFactors

    fun projectSample(sample: Sample): Sample {
        if (sample.numRealVars == original.numRealVars) return sample
        return Sample(
            bools = sample.bools,
            ints = sample.ints,
            reals = DoubleArray(original.numRealVars) { sample.approximateRealValue(it) },
            exactReals = sample.exactReals?.take(original.numRealVars),
            exactInts = sample.exactInts,
            algebraicReals = sample.algebraicReals?.take(original.numRealVars),
        )
    }

    fun evaluateExact(sample: Sample, stop: ExecutionControl = ExecutionControl.Never): BigFraction? {
        var total = BigFraction.of(objective.constant.numerator, objective.constant.denominator)
        for (term in objective.terms) {
            if (stop.stoppedAfter()) return null
            val first = sample.coordinateFraction(term.first) ?: return null
            val product = term.second?.let { second ->
                val other = sample.coordinateFraction(second) ?: return null
                first * other
            } ?: first
            val coefficient = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator)
            total += coefficient * product
        }
        return total
    }

    // Rebuilds all appended auxiliary real coordinates from an original-coordinate point so every
    // objective-defining link and product holds without residual at the anchor of a ray check.
    fun completeLoweredSample(originalSample: Sample, stop: ExecutionControl = ExecutionControl.Never): Sample? {
        val exactReals = MutableList(lowered.numRealVars) { BigFraction.ZERO }
        val reals = DoubleArray(lowered.numRealVars)
        fun setReal(column: Int, exact: BigFraction, approx: Double = exact.toDouble()): Boolean {
            if (!approx.isFinite()) return false
            exactReals[column] = exact
            reals[column] = approx
            return true
        }
        for (r in 0 until original.numRealVars) {
            if (stop.stoppedAfter()) return null
            val approx = originalSample.approximateRealValue(r)
            val exact = originalSample.exactReals?.get(r) ?: BigFraction.ofDouble(approx) ?: return null
            if (!setReal(r, exact, approx)) return null
        }
        for ((intVar, realCol) in auxiliaries.intRealLinks) {
            val exact = BigFraction.of(originalSample.exactIntValue(intVar), BIG_ONE)
            if (stop.stoppedAfter() || !setReal(realCol, exact)) return null
        }
        for ((boolVar, realCol) in auxiliaries.boolRealLinks) {
            if (stop.stoppedAfter()) return null
            val holds = originalSample.boolValue(boolVar)
            setReal(realCol, if (holds) BigFraction.ONE else BigFraction.ZERO, if (holds) 1.0 else 0.0)
        }
        for ((ra, rb, prodCol) in auxiliaries.products) {
            if (stop.stoppedAfter() || !setReal(prodCol, exactReals[ra] * exactReals[rb])) return null
        }
        val exactObj = evaluateExact(originalSample, stop) ?: return null
        if (!setReal(auxiliaries.objectiveColumn, exactObj)) return null
        return Sample(
            bools = originalSample.bools,
            ints = originalSample.ints,
            reals = reals,
            exactReals = exactReals,
            exactInts = originalSample.exactInts,
        )
    }
}

internal class ObjectiveAuxiliaries(
    val intRealLinks: List<Pair<Int, Int>>,
    val boolRealLinks: List<Pair<Int, Int>>,
    val products: List<Triple<Int, Int, Int>>,
    val objectiveColumn: Int,
)

private class CoalescedQuadraticTerms(
    val linear: Map<QuadraticVariable, BigFraction>,
    val quadratic: Map<Pair<QuadraticVariable, QuadraticVariable>, BigFraction>,
)

private fun Sample.coordinateFraction(variable: QuadraticVariable): BigFraction? = when (variable) {
    is QuadraticVariable.Bool -> if (boolValue(variable.id.index)) BigFraction.ONE else BigFraction.ZERO
    is QuadraticVariable.Int -> BigFraction.of(exactIntValue(variable.id.index), BIG_ONE)
    is QuadraticVariable.Real -> exactReals?.get(variable.id.index)
        ?: BigFraction.ofDouble(approximateRealValue(variable.id.index))
}

private fun coalesceQuadraticTerms(
    original: Problem,
    objective: QuadraticObjectiveSpec,
    stop: ExecutionControl,
): CoalescedQuadraticTerms? {
    fun inRange(variable: QuadraticVariable): Boolean = when (variable) {
        is QuadraticVariable.Bool -> variable.id.index in 0 until original.numBoolVars
        is QuadraticVariable.Int -> variable.id.index in 0 until original.numIntVars
        is QuadraticVariable.Real -> variable.id.index in 0 until original.numRealVars
    }
    val linearCoeffs = LinkedHashMap<QuadraticVariable, BigFraction>()
    val quadCoeffs = LinkedHashMap<Pair<QuadraticVariable, QuadraticVariable>, BigFraction>()
    for (term in objective.terms) {
        if (stop.stoppedAfter()) return null
        if (!inRange(term.first) || (term.second != null && !inRange(term.second))) return null
        val coefficient = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator)
        if (coefficient.isZero) continue
        val second = term.second
        if (second == null || (term.first is QuadraticVariable.Bool && second == term.first)) {
            val combined = (linearCoeffs[term.first] ?: BigFraction.ZERO) + coefficient
            if (combined.isZero) linearCoeffs.remove(term.first) else linearCoeffs[term.first] = combined
        } else {
            val pair = canonicalPair(term.first, second)
            val combined = (quadCoeffs[pair] ?: BigFraction.ZERO) + coefficient
            if (combined.isZero) quadCoeffs.remove(pair) else quadCoeffs[pair] = combined
        }
    }
    return CoalescedQuadraticTerms(linearCoeffs, quadCoeffs)
}

internal fun lowerFactorQuadratic(
    original: Problem,
    working: Problem,
    objective: QuadraticObjectiveSpec,
    maximize: Boolean,
    stop: ExecutionControl,
): PreparedFactorQuadratic? {
    if (stop()) return null
    val terms = coalesceQuadraticTerms(original, objective, stop) ?: return null
    val realLower = working.realLower.toMutableList()
    val realUpper = working.realUpper.toMutableList()
    val addedFactors = ArrayList<Factor>()
    val intRealLinks = LinkedHashMap<Int, Int>()
    val boolRealLinks = LinkedHashMap<Int, Int>()
    val products = ArrayList<Triple<Int, Int, Int>>(terms.quadratic.size)

    fun addRealColumn(lower: Double = Double.NEGATIVE_INFINITY, upper: Double = Double.POSITIVE_INFINITY): Int {
        val id = realLower.size
        realLower.add(lower)
        realUpper.add(upper)
        return id
    }

    fun realOperand(variable: QuadraticVariable): Int = when (variable) {
        is QuadraticVariable.Real -> variable.id.index
        is QuadraticVariable.Int -> intRealLinks.getOrPut(variable.id.index) {
            val real = addRealColumn()
            addedFactors += Linear.exact(
                intArrayOf(Term.ofIntVar(variable.id.index), Term.ofRealVar(real)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE), LinearOp.EQ, BigFraction.ZERO,
            )
            real
        }
        is QuadraticVariable.Bool -> boolRealLinks.getOrPut(variable.id.index) {
            val real = addRealColumn(0.0, 1.0)
            addedFactors += Linear.exact(
                intArrayOf(Term.ofLit(Lit.make(variable.id.index, true)), Term.ofRealVar(real)),
                listOf(BigFraction.ONE, BigFraction.MINUS_ONE), LinearOp.EQ, BigFraction.ZERO,
            )
            real
        }
    }

    val rowRefs = ArrayList<Int>(terms.linear.size + terms.quadratic.size + 1)
    val rowCoeffs = ArrayList<BigFraction>(terms.linear.size + terms.quadratic.size + 1)
    for ((pair, coefficient) in terms.quadratic) {
        if (stop.stoppedAfter()) return null
        val ra = realOperand(pair.first)
        val rb = realOperand(pair.second)
        val product = addRealColumn()
        addedFactors += Product.real(ra, rb, product)
        products += Triple(ra, rb, product)
        rowRefs += Term.ofRealVar(product)
        rowCoeffs += coefficient
    }
    for ((variable, coefficient) in terms.linear) {
        if (stop.stoppedAfter()) return null
        rowRefs += variable.toTermRef()
        rowCoeffs += coefficient
    }

    val objectiveColumn = addRealColumn()
    rowRefs += Term.ofRealVar(objectiveColumn)
    rowCoeffs += BigFraction.MINUS_ONE
    val constant = BigFraction.of(objective.constant.numerator, objective.constant.denominator)
    addedFactors += Linear.exact(rowRefs.toIntArray(), rowCoeffs, LinearOp.EQ, constant.negated())
    if (stop()) return null

    val lowered = working.withAppendedRealFactors(realLower.toDoubleArray(), realUpper.toDoubleArray(), addedFactors)
    val linearObjective = LinearObjective(
        realCoefficients = DoubleArray(lowered.numRealVars) { if (it == objectiveColumn) 1.0 else 0.0 },
    )
    val auxiliaries = ObjectiveAuxiliaries(
        intRealLinks.entries.map { it.key to it.value },
        boolRealLinks.entries.map { it.key to it.value },
        products,
        objectiveColumn,
    )
    return PreparedFactorQuadratic(original, objective, maximize, lowered, linearObjective, auxiliaries)
}

private fun Problem.withAppendedRealFactors(
    realLower: DoubleArray,
    realUpper: DoubleArray,
    addedFactors: List<Factor>,
): Problem {
    val allFactors = Array<Factor>(factors.size + addedFactors.size) { index ->
        if (index < factors.size) factors[index] else addedFactors[index - factors.size]
    }
    val implied = impliedFactorMask?.let { mask ->
        BooleanArray(allFactors.size) { index -> if (index < mask.size) mask[index] else false }
    }
    return Problem(
        numBoolVars = numBoolVars,
        numIntVars = numIntVars,
        declaredIntDomains = declaredIntDomains,
        factors = allFactors,
        impliedFactorMask = implied,
        hasSymmetryBreaking = hasSymmetryBreaking,
        numRealVars = realLower.size,
        realLower = realLower,
        realUpper = realUpper,
        settings = settings,
        semantics = semantics,
    )
}

private fun QuadraticVariable.toTermRef(): Int = when (this) {
    is QuadraticVariable.Bool -> Term.ofLit(Lit.make(id.index, true))
    is QuadraticVariable.Int -> Term.ofIntVar(id.index)
    is QuadraticVariable.Real -> Term.ofRealVar(id.index)
}

private fun canonicalPair(
    first: QuadraticVariable,
    second: QuadraticVariable,
): Pair<QuadraticVariable, QuadraticVariable> =
    if (compareVariables(first, second) <= 0) first to second else second to first

private fun compareVariables(left: QuadraticVariable, right: QuadraticVariable): Int {
    val leftKind = variableKindOrder(left)
    val rightKind = variableKindOrder(right)
    if (leftKind != rightKind) return leftKind.compareTo(rightKind)
    return variableIndex(left).compareTo(variableIndex(right))
}

private fun variableKindOrder(variable: QuadraticVariable): Int = when (variable) {
    is QuadraticVariable.Bool -> 0
    is QuadraticVariable.Int -> 1
    is QuadraticVariable.Real -> 2
}

private fun variableIndex(variable: QuadraticVariable): Int = when (variable) {
    is QuadraticVariable.Bool -> variable.id.index
    is QuadraticVariable.Int -> variable.id.index
    is QuadraticVariable.Real -> variable.id.index
}
