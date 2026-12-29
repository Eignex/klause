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
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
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
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.toLongExact

internal data class SymbolicLocalSearchModel(
    val model: LocalSearchModel,
    val initialAssignment: Sample,
    val wideIntPins: Map<Int, BigFraction>,
    val sourceIntCount: Int,
    val sourceRealCount: Int,
    val linearObjective: LinearObjective? = null,
    val updateAuxReals: (Sample, DoubleArray) -> Unit = { _, _ -> },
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
private class SourceColumns(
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

private fun BigFraction.ceilLong(): Long? = ceilInteger().takeIf(BigInt::fitsLong)?.toLongExact()

internal fun buildNonlinearIntegerLocalSearchModel(
    source: NonlinearIntegerProblem,
    condition: PolynomialCondition,
    seeds: List<BigFraction>,
    quadraticObjective: QuadraticObjectiveSpec? = null,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
): SymbolicLocalSearchModel {
    val intCount = source.integerCoordinates.size
    val realCount = source.realCoordinates.size
    val coordToInt = HashMap<Int, Int>(intCount)
    source.integerCoordinates.forEachIndexed { id, coord -> coordToInt[coord] = id }
    val coordToReal = HashMap<Int, Int>(realCount)
    source.realCoordinates.forEachIndexed { id, coord -> coordToReal[coord] = id }

    val columns = SourceColumns(source.integerCoordinates, source.realCoordinates, condition) { seeds.getOrNull(it) }
    val wideIntPins = columns.wideIntPins
    val intLowers = columns.intLowers
    val intUppers = columns.intUppers
    val factors = ArrayList<Factor>()
    lowerPolynomialGuideFactors(
        source.formula, coordToInt, coordToReal, wideIntPins.keys, intLowers, intUppers, factors,
    )

    val auxSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    val linearObjective = quadraticObjective?.let { spec ->
        lowerQuadraticObjectiveToRealEpigraph(
            spec, sense, wideIntPins.keys, columns.realLowers, columns.realUppers, factors, auxSteps,
        )
    }

    val problem = columns.problem(source.boolCount, factors, source.semantics)
    val lsModel = LocalSearchModel.open(problem)
    val initBools = BooleanArray(source.boolCount) { id -> condition.bools[id] ?: false }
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
    val initReals = DoubleArray(columns.realLowers.size) { id ->
        val lo = columns.realLowers[id]
        val hi = columns.realUppers[id]
        when {
            lo.isFinite() && hi.isFinite() -> 0.5 * (lo + hi)
            lo.isFinite() -> lo
            hi.isFinite() -> hi
            else -> 0.0
        }
    }
    return SymbolicLocalSearchModel(
        model = lsModel,
        initialAssignment = Sample(initBools, initInts, initReals),
        wideIntPins = wideIntPins,
        sourceIntCount = intCount,
        sourceRealCount = realCount,
        linearObjective = linearObjective,
        updateAuxReals = { sample, reals -> for (step in auxSteps) step(sample, reals) },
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

private fun PolynomialRealFormula.literal(): Int? = when (this) {
    is PolynomialRealFormula.BooleanVariable -> Lit.make(id.index, true)
    is PolynomialRealFormula.Not -> (operand as? PolynomialRealFormula.BooleanVariable)?.let {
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

private fun lowerPolynomialGuideFactors(
    formula: PolynomialRealFormula,
    coordToInt: Map<Int, Int>,
    coordToReal: Map<Int, Int>,
    wideInts: Set<Int>,
    intLowers: MutableList<Long?>,
    intUppers: MutableList<Long?>,
    out: MutableList<Factor>,
) {
    when (formula) {
        is PolynomialRealFormula.And -> for (op in formula.operands) {
            lowerPolynomialGuideFactors(op, coordToInt, coordToReal, wideInts, intLowers, intUppers, out)
        }
        is PolynomialRealFormula.Or -> literalClause(formula.operands.map { it.literal() })?.let(out::add)
        is PolynomialRealFormula.Atom -> lowerPolynomialAtom(
            formula, coordToInt, coordToReal, wideInts, intLowers, intUppers, out,
        )
        else -> literalClause(listOf(formula.literal()))?.let(out::add)
    }
}

private fun lowerPolynomialAtom(
    atom: PolynomialRealFormula.Atom,
    coordToInt: Map<Int, Int>,
    coordToReal: Map<Int, Int>,
    wideInts: Set<Int>,
    intLowers: MutableList<Long?>,
    intUppers: MutableList<Long?>,
    out: MutableList<Factor>,
) {
    val op = when (atom.relation) {
        PolynomialRelation.EQ -> LinearOp.EQ
        PolynomialRelation.LE, PolynomialRelation.LT -> LinearOp.LE
        PolynomialRelation.GE, PolynomialRelation.GT -> LinearOp.GE
        PolynomialRelation.NE -> return
    }
    // Lower pure-integer quadratic/product equalities `a * b = c` directly so CBLS can repair them in one move.
    if (atom.relation == PolynomialRelation.EQ) {
        val pair = matchIntProductEqualsConst(atom.left, atom.right, coordToInt, wideInts)
            ?: matchIntProductEqualsConst(atom.right, atom.left, coordToInt, wideInts)
        if (pair != null) {
            val (a, b, rhs) = pair
            val aux = intLowers.size
            intLowers += rhs
            intUppers += rhs
            out += Product(a, b, aux)
            return
        }
    }
    // Lower linear integer/real constraints.
    val intCoeffs = LinkedHashMap<Int, Long>()
    val realCoeffs = LinkedHashMap<Int, Double>()
    var rhs = 0.0
    var intOnly = true
    var intRhs = 0L
    fun accumulate(expr: PolynomialExpression, sign: Long): Boolean = when (expr) {
        is PolynomialExpression.Constant -> {
            val frac = expr.fraction()
            val scaled = frac.toDouble() * sign
            if (!scaled.isFinite()) false else {
                rhs -= scaled
                if (intOnly) {
                    val exact = frac.takeIf { it.isInteger }?.num?.takeIf(BigInt::fitsLong)?.toLongExact()
                    val delta = exact?.let { mulExactOrNull(it, sign) }
                    val next = delta?.let { addExactOrNull(intRhs, -it) }
                    if (next != null) intRhs = next else intOnly = false
                }
                true
            }
        }
        is PolynomialExpression.Variable -> {
            val intId = coordToInt[expr.id.index]
            if (intId != null) {
                if (intId in wideInts) return false
                val cur = intCoeffs[intId] ?: 0L
                val next = addExactOrNull(cur, sign) ?: return false
                intCoeffs[intId] = next
                true
            } else {
                val realId = coordToReal[expr.id.index] ?: return false
                intOnly = false
                realCoeffs[realId] = (realCoeffs[realId] ?: 0.0) + sign
                true
            }
        }
        is PolynomialExpression.Sum -> expr.operands.all { accumulate(it, sign) }
        is PolynomialExpression.Product -> {
            if (expr.operands.size == 2) {
                val c = expr.operands[0] as? PolynomialExpression.Constant
                    ?: expr.operands[1] as? PolynomialExpression.Constant
                val v = expr.operands[0] as? PolynomialExpression.Variable
                    ?: expr.operands[1] as? PolynomialExpression.Variable
                if (c != null && v != null) {
                    val frac = c.fraction()
                    val intId = coordToInt[v.id.index]
                    if (intId != null) {
                        if (intId in wideInts) return false
                        val exact = frac.takeIf { it.isInteger }?.num?.takeIf(BigInt::fitsLong)?.toLongExact()
                        val term = exact?.let { mulExactOrNull(it, sign) }
                        val next = term?.let { addExactOrNull(intCoeffs[intId] ?: 0L, it) }
                        if (next != null) {
                            intCoeffs[intId] = next
                            true
                        } else false
                    } else {
                        val realId = coordToReal[v.id.index] ?: return false
                        val value = frac.toDouble() * sign
                        if (!value.isFinite()) return false
                        intOnly = false
                        realCoeffs[realId] = (realCoeffs[realId] ?: 0.0) + value
                        true
                    }
                } else false
            } else false
        }
        else -> false
    }
    if (!accumulate(atom.left, 1L) || !accumulate(atom.right, -1L)) return
    val nonZeroInts = intCoeffs.entries.filter { it.value != 0L }
    val nonZeroReals = realCoeffs.entries.filter { it.value != 0.0 }
    if (nonZeroInts.isEmpty() && nonZeroReals.isEmpty()) return
    if (intOnly && nonZeroReals.isEmpty()) {
        val adj = when (atom.relation) {
            PolynomialRelation.LT -> addExactOrNull(intRhs, -1L) ?: return
            PolynomialRelation.GT -> addExactOrNull(intRhs, 1L) ?: return
            else -> intRhs
        }
        out += Linear(
            LongArray(nonZeroInts.size) { nonZeroInts[it].value },
            IntArray(nonZeroInts.size) { nonZeroInts[it].key },
            op,
            adj,
        )
    } else if (rhs.isFinite()) {
        out += Linear(
            IntArray(nonZeroInts.size) { nonZeroInts[it].key },
            DoubleArray(nonZeroInts.size) { nonZeroInts[it].value.toDouble() },
            IntArray(nonZeroReals.size) { nonZeroReals[it].key },
            DoubleArray(nonZeroReals.size) { nonZeroReals[it].value },
            op,
            rhs,
        )
    }
}

private data class IntProductEq(val a: Int, val b: Int, val rhs: Long)

private fun matchIntProductEqualsConst(
    lhs: PolynomialExpression,
    rhs: PolynomialExpression,
    coordToInt: Map<Int, Int>,
    wideInts: Set<Int>,
): IntProductEq? {
    val constant = (rhs as? PolynomialExpression.Constant)?.fraction()
        ?.takeIf { it.isInteger }?.num?.takeIf(BigInt::fitsLong)?.toLongExact() ?: return null
    val vars = when (lhs) {
        is PolynomialExpression.Product -> if (lhs.operands.size == 2) {
            val a = (lhs.operands[0] as? PolynomialExpression.Variable)?.id?.index ?: return null
            val b = (lhs.operands[1] as? PolynomialExpression.Variable)?.id?.index ?: return null
            a to b
        } else return null
        is PolynomialExpression.Power -> if (lhs.exponent == 2) {
            val a = (lhs.base as? PolynomialExpression.Variable)?.id?.index ?: return null
            a to a
        } else return null
        else -> return null
    }
    val intA = coordToInt[vars.first]?.takeUnless { it in wideInts } ?: return null
    val intB = coordToInt[vars.second]?.takeUnless { it in wideInts } ?: return null
    return IntProductEq(intA, intB, constant)
}
