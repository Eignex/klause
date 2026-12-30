package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.localSearchSupports
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal data class SymbolicLocalSearchModel(
    val model: LocalSearchModel,
    val initialAssignment: Sample,
    val wideIntPins: Map<Int, BigFraction>,
    val sourceIntCount: Int,
    val sourceRealCount: Int,
    val linearObjective: LinearObjective? = null,
    val guideWork: WorkMeter? = null,
    val updateAuxReals: (Sample, DoubleArray) -> Unit = { _, _ -> },
    val refutingFactors: ((Sample) -> IntArray)? = null,
)

// Evaluates a quadratic objective in binary64, negated when maximizing so lower is always better.
internal fun QuadraticObjectiveSpec.localSearchObjective(sense: ObjectiveSense): Objective {
    val sign = if (sense == ObjectiveSense.MINIMIZE) 1.0 else -1.0
    val constantValue = constant.toDouble()
    val coeffs = DoubleArray(terms.size) { terms[it].coefficient.toDouble() }
    val capturedTerms = terms
    fun total(bool: (Int) -> Boolean, int: (Int) -> Long, real: (Int) -> Double, realCount: Int): Double {
        fun valueOf(variable: QuadraticVariable): Double = when (variable) {
            is QuadraticVariable.Bool -> if (bool(variable.id.index)) 1.0 else 0.0
            is QuadraticVariable.Int -> int(variable.id.index).toDouble()
            is QuadraticVariable.Real -> if (variable.id.index < realCount) real(variable.id.index) else 0.0
        }
        var sum = constantValue
        for (i in capturedTerms.indices) {
            val term = capturedTerms[i]
            val first = valueOf(term.first)
            sum += coeffs[i] * (term.second?.let { first * valueOf(it) } ?: first)
        }
        return sign * sum
    }
    return object : Objective {
        override fun evaluate(sample: Sample): Double {
            val target = sample.completedSourceWitness ?: sample
            return total(target::boolValue, target::intValue, target::approximateRealValue, target.numRealVars)
        }

        override fun evaluate(assignment: Assignment): Double =
            total(assignment::boolValue, assignment::intValue, assignment::realValue, assignment.numRealVars)
    }
}

// The columns of a search over a source: its integers, then its reals, bounded by `condition`. An integer whose pin or
// seed is beyond a machine word stays open, and `wideIntPins` holds its value.
internal class SourceColumns(
    integers: List<Int>,
    reals: List<Int>,
    condition: PolynomialCondition,
    seed: (Int) -> BigFraction?,
) {
    val wideIntPins = mutableMapOf<Int, BigFraction>()
    val intLowers = ArrayList<Long?>(integers.size)
    val intUppers = ArrayList<Long?>(integers.size)
    val realLowers = reals.mapTo(ArrayList(reals.size)) {
        condition.lower[it]?.toDouble()?.takeIf(Double::isFinite) ?: Double.NEGATIVE_INFINITY
    }
    val realUppers = reals.mapTo(ArrayList(reals.size)) {
        condition.upper[it]?.toDouble()?.takeIf(Double::isFinite) ?: Double.POSITIVE_INFINITY
    }

    init {
        integers.forEachIndexed { id, coordinate ->
            val lower = condition.lower[coordinate]
            val upper = condition.upper[coordinate]
            val wide = lower?.takeIf { it == upper && (!it.isInteger || !it.num.fitsLong()) }
                ?: seed(id)?.takeIf { it.isInteger && !it.num.fitsLong() }
            if (wide != null) wideIntPins[id] = wide
            intLowers += if (wide != null) null else lower?.ceilLong()
            intUppers += if (wide != null) null else upper?.floorInteger()?.takeIf(BigInt::fitsLong)?.toLongExact()
        }
    }

    fun problem(boolCount: Int, factors: List<Factor>, semantics: EffectiveSourceSemantics): Problem {
        val openLower = Bits(intLowers.size)
        val openUpper = Bits(intUppers.size)
        for (id in intLowers.indices) {
            if (intLowers[id] == null) openLower.set(id)
            if (intUppers[id] == null) openUpper.set(id)
        }
        return Problem(
            numBoolVars = boolCount,
            intBounds = IntBounds.fromModelBounds(
                LongArray(intLowers.size) { intLowers[it] ?: Long.MIN_VALUE },
                LongArray(intUppers.size) { intUppers[it] ?: Long.MAX_VALUE },
                openLower,
                openUpper,
            ),
            factors = factors.toTypedArray(),
            numRealVars = realLowers.size,
            realLower = realLowers.toDoubleArray(),
            realUpper = realUppers.toDoubleArray(),
            semantics = semantics,
        )
    }
}

// The middle or the finite end of every real column, with the introduced columns computed from their inputs.
internal fun SourceColumns.realSeed(
    bools: BooleanArray,
    ints: LongArray,
    steps: List<(Sample, DoubleArray) -> Unit>,
): DoubleArray {
    val reals = DoubleArray(realLowers.size) { id ->
        val lo = realLowers[id]
        val hi = realUppers[id]
        when {
            lo.isFinite() && hi.isFinite() -> 0.5 * (lo + hi)
            lo.isFinite() -> lo
            hi.isFinite() -> hi
            else -> 0.0
        }
    }
    val seed = Sample(bools, ints, reals)
    for (step in steps) step(seed, reals)
    return reals
}

private fun BigFraction.ceilLong(): Long? = ceilInteger().takeIf(BigInt::fitsLong)?.toLongExact()

internal fun buildNonlinearIntegerLocalSearchModel(
    source: NonlinearIntegerProblem,
    condition: PolynomialCondition,
    seeds: List<BigFraction>,
    quadraticObjective: QuadraticObjectiveSpec? = null,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    guideStop: ExecutionControl = ExecutionControl.Never,
    guideWork: WorkMeter? = null,
): SymbolicLocalSearchModel {
    val intCount = source.integerCoordinates.size
    val realCount = source.realCoordinates.size
    val columns = SourceColumns(source.integerCoordinates, source.realCoordinates, condition) { seeds.getOrNull(it) }
    val wideIntPins = columns.wideIntPins
    val intLowers = columns.intLowers
    val intUppers = columns.intUppers
    val factors = ArrayList<Factor>()
    val auxSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    val guide = PolynomialGuide(source, columns, factors, auxSteps, guideStop, guideWork ?: guideStop.accounting)
    // Only the source checker can choose the continuous coordinates once every discrete choice is fixed.
    // Proxies for Boolean connectives would make the walk wait for a zero floating-point cost first.
    val fixedSource = realCount > 0 && (0 until source.boolCount).all { it in condition.bools } &&
        (0 until intCount).all { it in wideIntPins || (intLowers[it] != null && intLowers[it] == intUppers[it]) }
    if (fixedSource) {
        for (id in wideIntPins.keys) {
            intLowers[id] = 0L
            intUppers[id] = 0L
        }
    } else {
        guide.lower()
    }
    val linearObjective = quadraticObjective?.let { spec ->
        lowerQuadraticObjectiveToRealEpigraph(
            spec, sense, wideIntPins.keys, columns.realLowers, columns.realUppers, factors, auxSteps,
        )
    }

    val problem = columns.problem(guide.boolCount, factors, source.semantics)
    val lsModel = if (guideWork == null) LocalSearchModel.open(problem) else problem.meteredPolynomialGuide(guideWork)
    val initBools = BooleanArray(guide.boolCount) { id -> condition.bools[id] ?: false }
    val initInts = LongArray(intLowers.size) { id ->
        val raw = if (id < intCount) {
            val coord = source.integerCoordinates[id]
            val seed = condition.lower[coord] ?: seeds.getOrNull(id)
            seed?.ceilLong() ?: 0L
        } else {
            intLowers[id] ?: intUppers[id] ?: 0L
        }
        lsModel.domains[id].clamp(raw)
    }
    val initReals = columns.realSeed(initBools, initInts, auxSteps)
    return SymbolicLocalSearchModel(
        model = lsModel,
        initialAssignment = Sample(initBools, initInts, initReals),
        wideIntPins = wideIntPins,
        sourceIntCount = intCount,
        sourceRealCount = realCount,
        linearObjective = linearObjective,
        guideWork = guideWork,
        updateAuxReals = { sample, reals -> for (step in auxSteps) step(sample, reals) },
        refutingFactors = if (fixedSource) null else { candidate -> guide.refutingFactors(candidate, wideIntPins) },
    )
}

private fun lowerQuadraticObjectiveToRealEpigraph(
    spec: QuadraticObjectiveSpec,
    sense: ObjectiveSense,
    wideInts: Set<Int>,
    realLowers: MutableList<Double>,
    realUppers: MutableList<Double>,
    factors: MutableList<Factor>,
    auxSteps: MutableList<(Sample, DoubleArray) -> Unit>,
): LinearObjective? {
    val sign = if (sense == ObjectiveSense.MINIMIZE) 1.0 else -1.0
    val realTerms = LinkedHashMap<Int, Double>()
    val intShadows = LinkedHashMap<Int, Int>()
    fun realVarOf(variable: QuadraticVariable): Int? = when (variable) {
        is QuadraticVariable.Real -> variable.id.index
        is QuadraticVariable.Int -> {
            val id = variable.id.index
            if (id in wideInts) null else intShadows.getOrPut(id) {
                val r = realLowers.size
                realLowers += Double.NEGATIVE_INFINITY
                realUppers += Double.POSITIVE_INFINITY
                factors +=
                    Linear(intArrayOf(id), doubleArrayOf(1.0), intArrayOf(r), doubleArrayOf(-1.0), LinearOp.EQ, 0.0)
                auxSteps += { sample, reals -> reals[r] = sample.intValue(id).toDouble() }
                r
            }
        }
        is QuadraticVariable.Bool -> null
    }
    for (term in spec.terms) {
        val c = term.coefficient.toDouble() * sign
        if (!c.isFinite()) return null
        if (c == 0.0) continue
        val a = realVarOf(term.first) ?: return null
        val target = term.second?.let { second ->
            val b = realVarOf(second) ?: return null
            val prod = realLowers.size
            realLowers += Double.NEGATIVE_INFINITY
            realUppers += Double.POSITIVE_INFINITY
            factors += Product.real(a, b, prod)
            auxSteps += { _, reals -> reals[prod] = reals[a] * reals[b] }
            prod
        } ?: a
        realTerms[target] = (realTerms[target] ?: 0.0) + c
    }
    val coeffs = DoubleArray(realLowers.size)
    for ((r, c) in realTerms) coeffs[r] = c
    return LinearObjective(realCoefficients = coeffs)
}

internal fun buildTranscendentalLocalSearchModel(
    source: TranscendentalProblem,
    condition: PolynomialCondition,
    centers: List<BigFraction>,
): SymbolicLocalSearchModel {
    val intCount = source.integerCoordinates.size
    val realCount = source.realCoordinates.size
    val columns = SourceColumns(source.integerCoordinates, source.realCoordinates, condition) { id ->
        centers.getOrNull(source.integerCoordinates[id])
    }
    val wideIntPins = columns.wideIntPins

    val attached = source.factorModel
    if (attached != null && wideIntPins.isEmpty()) {
        val attachedModel = LocalSearchModel.open(attached)
        if (localSearchSupports(attachedModel, completes = true)) {
            return SymbolicLocalSearchModel(
                model = attachedModel,
                initialAssignment = transcendentalSeed(source, condition, centers, attachedModel),
                wideIntPins = emptyMap(),
                sourceIntCount = intCount,
                sourceRealCount = realCount,
            )
        }
    }

    val factors = ArrayList<Factor>()
    lowerTranscendentalBooleanClauses(source.formula, factors)
    val lsModel = LocalSearchModel.open(columns.problem(source.boolCount, factors, source.semantics))
    return SymbolicLocalSearchModel(
        model = lsModel,
        initialAssignment = transcendentalSeed(source, condition, centers, lsModel),
        wideIntPins = wideIntPins,
        sourceIntCount = intCount,
        sourceRealCount = realCount,
    )
}

private fun transcendentalSeed(
    source: TranscendentalProblem,
    condition: PolynomialCondition,
    centers: List<BigFraction>,
    lsModel: LocalSearchModel,
): Sample {
    val initBools = BooleanArray(source.boolCount) { id -> condition.bools[id] ?: false }
    val initInts = LongArray(source.integerCoordinates.size) { id ->
        val coord = source.integerCoordinates[id]
        lsModel.domains[id].clamp((condition.lower[coord] ?: centers.getOrNull(coord))?.ceilLong() ?: 0L)
    }
    val initReals = DoubleArray(source.realCoordinates.size) { id ->
        val coord = source.realCoordinates[id]
        val candidate = centers.getOrNull(coord)?.toDouble() ?: 0.0
        val lo = lsModel.problem.realLower[id]
        val hi = lsModel.problem.realUpper[id]
        when {
            !candidate.isFinite() -> 0.0
            candidate < lo -> lo
            candidate > hi -> hi
            else -> candidate
        }
    }
    return Sample(initBools, initInts, initReals)
}

// The clause of `literals`, or null when one of its operands is no literal.
private fun literalClause(literals: List<Int?>): Clause? {
    val known = literals.filterNotNull()
    return if (known.isEmpty() || known.size < literals.size) null else Clause(known.toIntArray())
}

private fun TranscendentalFormula.literal(): Int? = when (this) {
    is TranscendentalFormula.BooleanVariable -> Lit.make(id.index, true)
    is TranscendentalFormula.Not -> (operand as? TranscendentalFormula.BooleanVariable)?.let {
        Lit.make(it.id.index, false)
    }
    else -> null
}

private fun lowerTranscendentalBooleanClauses(formula: TranscendentalFormula, out: MutableList<Factor>) {
    when (formula) {
        is TranscendentalFormula.And -> for (op in formula.operands) lowerTranscendentalBooleanClauses(op, out)
        is TranscendentalFormula.Or -> literalClause(formula.operands.map { it.literal() })?.let(out::add)
        else -> literalClause(listOf(formula.literal()))?.let(out::add)
    }
}
