package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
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
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.localSearchSupports
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.util.ExecutionControl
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
    fun valueOf(
        variable: QuadraticVariable,
        bool: (Int) -> Boolean,
        int: (Int) -> Long,
        real: (Int) -> Double,
        realCount: Int,
    ): Double = when (variable) {
        is QuadraticVariable.Bool -> if (bool(variable.id.index)) 1.0 else 0.0
        is QuadraticVariable.Int -> int(variable.id.index).toDouble()
        is QuadraticVariable.Real -> if (variable.id.index < realCount) real(variable.id.index) else 0.0
    }
    return object : Objective {
        override fun evaluate(sample: Sample): Double {
            val target = sample.completedSourceWitness ?: sample
            val reals = target.numRealVars
            var sum = constantValue
            for (i in capturedTerms.indices) {
                val term = capturedTerms[i]
                val first = valueOf(
                    term.first, target::boolValue, target::intValue, target::approximateRealValue, reals,
                )
                val product = term.second?.let {
                    first * valueOf(it, target::boolValue, target::intValue, target::approximateRealValue, reals)
                } ?: first
                sum += coeffs[i] * product
            }
            return sign * sum
        }

        override fun evaluate(assignment: Assignment): Double {
            val reals = assignment.numRealVars
            var sum = constantValue
            for (i in capturedTerms.indices) {
                val term = capturedTerms[i]
                val first = valueOf(
                    term.first, assignment::boolValue, assignment::intValue, assignment::realValue, reals,
                )
                val product = term.second?.let {
                    first * valueOf(it, assignment::boolValue, assignment::intValue, assignment::realValue, reals)
                } ?: first
                sum += coeffs[i] * product
            }
            return sign * sum
        }
    }
}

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

    val wideIntPins = mutableMapOf<Int, BigFraction>()
    val intLowers = ArrayList<Long?>(intCount)
    val intUppers = ArrayList<Long?>(intCount)
    for (id in 0 until intCount) {
        val coord = source.integerCoordinates[id]
        val lo = condition.lower[coord]
        val hi = condition.upper[coord]
        if (lo != null && lo == hi && (!lo.isInteger || !lo.num.fitsLong())) {
            wideIntPins[id] = lo
            intLowers += null
            intUppers += null
        } else {
            val seed = seeds.getOrNull(id)
            if (seed != null && seed.isInteger && !seed.num.fitsLong()) {
                wideIntPins[id] = seed
                intLowers += null
                intUppers += null
            } else {
                val loLong = lo?.ceilInteger()?.takeIf(BigInt::fitsLong)?.toLongExact()
                val hiLong = hi?.floorInteger()?.takeIf(BigInt::fitsLong)?.toLongExact()
                intLowers += loLong
                intUppers += hiLong
            }
        }
    }

    val realLowersList = ArrayList<Double>(realCount)
    val realUppersList = ArrayList<Double>(realCount)
    for (id in 0 until realCount) {
        val lo = condition.lower[source.realCoordinates[id]]?.toDouble()
        val hi = condition.upper[source.realCoordinates[id]]?.toDouble()
        realLowersList += if (lo != null && lo.isFinite()) lo else Double.NEGATIVE_INFINITY
        realUppersList += if (hi != null && hi.isFinite()) hi else Double.POSITIVE_INFINITY
    }

    val factors = ArrayList<Factor>()
    lowerPolynomialGuideFactors(
        source.formula, coordToInt, coordToReal, wideIntPins.keys, intLowers, intUppers, factors,
    )

    val auxSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    val linearObjective = quadraticObjective?.let { spec ->
        lowerQuadraticObjectiveToRealEpigraph(
            spec, sense, wideIntPins.keys, realLowersList, realUppersList, factors, auxSteps,
        )
    }

    val totalInts = intLowers.size
    val totalReals = realLowersList.size
    val openLo = Bits(totalInts).apply { for (i in 0 until totalInts) if (intLowers[i] == null) set(i) }
    val openHi = Bits(totalInts).apply { for (i in 0 until totalInts) if (intUppers[i] == null) set(i) }
    val loArr = LongArray(totalInts) { intLowers[it] ?: Long.MIN_VALUE }
    val hiArr = LongArray(totalInts) { intUppers[it] ?: Long.MAX_VALUE }
    val bounds = IntBounds.fromModelBounds(loArr, hiArr, openLo, openHi)
    val realLowers = DoubleArray(totalReals) { realLowersList[it] }
    val realUppers = DoubleArray(totalReals) { realUppersList[it] }
    val problem = Problem(
        numBoolVars = source.boolCount,
        intBounds = bounds,
        factors = factors.toTypedArray(),
        numRealVars = totalReals,
        realLower = realLowers,
        realUpper = realUppers,
        semantics = source.semantics,
    )
    val lsModel = LocalSearchModel.open(problem)
    val initBools = BooleanArray(source.boolCount) { id -> condition.bools[id] ?: false }
    val initInts = LongArray(totalInts) { id ->
        val raw = if (id < intCount) {
            val coord = source.integerCoordinates[id]
            val seed = condition.lower[coord] ?: seeds.getOrNull(id)
            seed?.ceilInteger()?.takeIf(BigInt::fitsLong)?.toLongExact() ?: 0L
        } else {
            intLowers[id] ?: intUppers[id] ?: 0L
        }
        lsModel.domains[id].clamp(raw)
    }
    val initReals = DoubleArray(totalReals) { id ->
        val lo = realLowers[id]
        val hi = realUppers[id]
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
    val wideIntPins = mutableMapOf<Int, BigFraction>()
    val intLowers = ArrayList<Long?>(intCount)
    val intUppers = ArrayList<Long?>(intCount)
    for (id in 0 until intCount) {
        val coord = source.integerCoordinates[id]
        val lo = condition.lower[coord]
        val hi = condition.upper[coord]
        val center = centers.getOrNull(coord)
        if (lo != null && lo == hi && (!lo.isInteger || !lo.num.fitsLong())) {
            wideIntPins[id] = lo
            intLowers += null
            intUppers += null
        } else if (center != null && center.isInteger && !center.num.fitsLong()) {
            wideIntPins[id] = center
            intLowers += null
            intUppers += null
        } else {
            intLowers += lo?.ceilInteger()?.takeIf(BigInt::fitsLong)?.toLongExact()
            intUppers += hi?.floorInteger()?.takeIf(BigInt::fitsLong)?.toLongExact()
        }
    }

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

    val realLowers = DoubleArray(realCount) { id ->
        val lo = condition.lower[source.realCoordinates[id]]?.toDouble()
        if (lo != null && lo.isFinite()) lo else Double.NEGATIVE_INFINITY
    }
    val realUppers = DoubleArray(realCount) { id ->
        val hi = condition.upper[source.realCoordinates[id]]?.toDouble()
        if (hi != null && hi.isFinite()) hi else Double.POSITIVE_INFINITY
    }
    val factors = ArrayList<Factor>()
    lowerTranscendentalBooleanClauses(source.formula, factors)

    val openLo = Bits(intCount).apply { for (i in 0 until intCount) if (intLowers[i] == null) set(i) }
    val openHi = Bits(intCount).apply { for (i in 0 until intCount) if (intUppers[i] == null) set(i) }
    val bounds = IntBounds.fromModelBounds(
        LongArray(intCount) { intLowers[it] ?: Long.MIN_VALUE },
        LongArray(intCount) { intUppers[it] ?: Long.MAX_VALUE },
        openLo,
        openHi,
    )
    val problem = Problem(
        numBoolVars = source.boolCount,
        intBounds = bounds,
        factors = factors.toTypedArray(),
        numRealVars = realCount,
        realLower = realLowers,
        realUpper = realUppers,
        semantics = source.semantics,
    )
    val lsModel = LocalSearchModel.open(problem)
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
        val value = (condition.lower[coord] ?: centers.getOrNull(coord))
            ?.ceilInteger()?.takeIf(BigInt::fitsLong)?.toLongExact() ?: 0L
        lsModel.domains[id].clamp(value)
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

private fun lowerTranscendentalBooleanClauses(formula: TranscendentalFormula, out: MutableList<Factor>) {
    when (formula) {
        is TranscendentalFormula.And -> for (op in formula.operands) lowerTranscendentalBooleanClauses(op, out)
        is TranscendentalFormula.BooleanVariable -> out += Clause(intArrayOf(Lit.make(formula.id.index, true)))
        is TranscendentalFormula.Not -> {
            val inner = formula.operand
            if (inner is TranscendentalFormula.BooleanVariable) {
                out += Clause(intArrayOf(Lit.make(inner.id.index, false)))
            }
        }
        is TranscendentalFormula.Or -> {
            val lits = IntArray(formula.operands.size)
            for (i in formula.operands.indices) {
                val lit = when (val op = formula.operands[i]) {
                    is TranscendentalFormula.BooleanVariable -> Lit.make(op.id.index, true)
                    is TranscendentalFormula.Not -> {
                        val inner = op.operand as? TranscendentalFormula.BooleanVariable ?: return
                        Lit.make(inner.id.index, false)
                    }
                    else -> return
                }
                lits[i] = lit
            }
            if (lits.isNotEmpty()) out += Clause(lits)
        }
        else -> Unit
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
        is PolynomialRealFormula.BooleanVariable -> out += Clause(intArrayOf(Lit.make(formula.id.index, true)))
        is PolynomialRealFormula.Not -> {
            val inner = formula.operand
            if (inner is PolynomialRealFormula.BooleanVariable) {
                out += Clause(intArrayOf(Lit.make(inner.id.index, false)))
            }
        }
        is PolynomialRealFormula.Or -> {
            val lits = IntArray(formula.operands.size)
            for (i in formula.operands.indices) {
                val lit = when (val op = formula.operands[i]) {
                    is PolynomialRealFormula.BooleanVariable -> Lit.make(op.id.index, true)
                    is PolynomialRealFormula.Not -> {
                        val inner = op.operand as? PolynomialRealFormula.BooleanVariable ?: return
                        Lit.make(inner.id.index, false)
                    }
                    else -> return
                }
                lits[i] = lit
            }
            if (lits.isNotEmpty()) out += Clause(lits)
        }
        is PolynomialRealFormula.Atom -> lowerPolynomialAtom(
            formula, coordToInt, coordToReal, wideInts, intLowers, intUppers, out,
        )
        else -> Unit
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

internal fun SolveResult.unwrapSymbolicWitness(): SolveResult =
    if (this is SolveResult.Sat && assignment.completedSourceWitness != null) {
        copy(assignment = checkNotNull(assignment.completedSourceWitness))
    } else this

internal class UnwrapSymbolicSolve(
    private val delegate: InstructionSlicedSolve,
) : InstructionSlicedSolve by delegate {
    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        delegate.runSlice(global, sliceMillis, sliceNodes)?.unwrapSymbolicWitness()

    override fun runSlice(allowance: SliceAllowance): SolveResult? =
        delegate.runSlice(allowance)?.unwrapSymbolicWitness()
}
