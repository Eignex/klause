package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.pow

// Best rational approximation to a finite binary64 value with denominator at most [maxDenominator], via
// continued-fraction convergents.
internal fun snapRational(value: Double, maxDenominator: Long = QFNRA_LS_SNAP_MAX_DENOMINATOR): BigFraction {
    require(value.isFinite()) { "cannot snap non-finite value $value" }
    require(maxDenominator >= 1L) { "maxDenominator must be >= 1" }
    if (value == 0.0) return BigFraction.ZERO
    val neg = value < 0.0
    val x = abs(value)
    if (x > (Long.MAX_VALUE / maxDenominator).toDouble()) return checkNotNull(BigFraction.ofDouble(value))
    var p0 = 0L
    var q0 = 1L
    var p1 = 1L
    var q1 = 0L
    var rem = x
    var bestP = 0L
    var bestQ = 1L
    while (true) {
        val a = floor(rem).toLong()
        val p2 = a * p1 + p0
        val q2 = a * q1 + q0
        if (q2 > maxDenominator || q2 < 0L || p2 < 0L) {
            bestP = p1
            bestQ = q1
            val bestA = if (q1 > 0L) (maxDenominator - q0) / q1 else 0L
            if (bestA > 0L) {
                val candP = bestA * p1 + p0
                val candQ = bestA * q1 + q0
                if (candP >= 0L && candQ in 1L..maxDenominator &&
                    abs(x - candP.toDouble() / candQ.toDouble()) < abs(x - p1.toDouble() / q1.toDouble())
                ) {
                    bestP = candP
                    bestQ = candQ
                }
            }
            break
        }
        p0 = p1
        q0 = q1
        p1 = p2
        q1 = q2
        bestP = p1
        bestQ = q1
        val frac = rem - a.toDouble()
        val inv = if (frac > 0.0) 1.0 / frac else Double.POSITIVE_INFINITY
        if (!inv.isFinite() || inv > maxDenominator.toDouble()) break
        rem = inv
    }
    return BigFraction.of(bigIntOf(if (neg) -bestP else bestP), bigIntOf(bestQ))
}

// Lowers an exact `SharedPolynomialModel`'s polynomial constraints into a real-column `LocalSearchModel` with
// `Product.real`, `Power`, and `Linear` DAG factors so `LocalSearchEngine`'s `ContinuousPolish` can descend
// directly over real coordinates before snapping to exact `QfNra` verification.
internal fun buildPolynomialRealLocalSearchModel(
    shared: SharedPolynomialModel,
    assumptions: Assumptions,
): SymbolicLocalSearchModel? {
    val source = shared.source
    val lowerer = PolynomialRealDagLowerer(shared)
    lowerer.lowerFormula(shared.service.formula)
    if (lowerer.hasUnloweredRealDisjunction || lowerer.factors.none { it.variables.reals.isNotEmpty() }) return null
    val problem = Problem(
        numBoolVars = source.numBoolVars,
        intBounds = source.intBounds,
        factors = (shared.finite.factors.toList() + lowerer.factors).toTypedArray(),
        numRealVars = lowerer.realLowers.size,
        realLower = lowerer.realLowers.toDoubleArray(),
        realUpper = lowerer.realUppers.toDoubleArray(),
        semantics = source.semantics,
    )
    val lsModel = LocalSearchModel.open(problem)
    val initBools = BooleanArray(source.numBoolVars) { id -> assumptions.boolValueOrNull(id) ?: false }
    val initInts = LongArray(source.numIntVars) { id ->
        val pinned = assumptions.intValueOrNull(id)
        lsModel.domains[id].clamp(pinned ?: 0L)
    }
    val initReals = DoubleArray(lowerer.realLowers.size) { id ->
        val lo = lowerer.realLowers[id]
        val hi = lowerer.realUppers[id]
        when {
            lo.isFinite() && hi.isFinite() -> 0.5 * (lo + hi)
            lo.isFinite() -> lo
            hi.isFinite() -> hi
            else -> 0.0
        }
    }
    val discreteSeed = Sample(initBools, initInts, initReals)
    for (step in lowerer.auxInitSteps) step(discreteSeed, initReals)
    return SymbolicLocalSearchModel(
        model = lsModel,
        initialAssignment = Sample(initBools, initInts, initReals),
        wideIntPins = emptyMap(),
        sourceIntCount = source.numIntVars,
        sourceRealCount = source.numRealVars,
    )
}

private class SnappedRealPoint(
    val snapped: Array<BigFraction>,
    val lowerBounds: Array<BigFraction?>,
    val upperBounds: Array<BigFraction?>,
)

private fun snapRealCoordinates(source: Problem, candidate: Sample): SnappedRealPoint? {
    val nReals = source.numRealVars
    val lowerBounds = arrayOfNulls<BigFraction>(nReals)
    val upperBounds = arrayOfNulls<BigFraction>(nReals)
    val snapped = Array(nReals) { r ->
        val raw = candidate.approximateRealValue(r)
        if (!raw.isFinite()) return null
        val loBound = source.realLower[r].takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
        val hiBound = source.realUpper[r].takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
        lowerBounds[r] = loBound
        upperBounds[r] = hiBound
        var q = snapRational(raw, QFNRA_LS_SNAP_MAX_DENOMINATOR)
        if (loBound != null && q < loBound) q = loBound
        if (hiBound != null && q > hiBound) q = hiBound
        q
    }
    return SnappedRealPoint(snapped, lowerBounds, upperBounds)
}

// Completes a real-column local-search candidate against exact `QfNra`: tries a continued-fraction rational
// point first, then a narrow isolating rational box around the candidate so irrational algebraic roots can be
// certified without a global decomposition.
@Suppress("LongParameterList")
internal fun polynomialRealCompletion(
    shared: SharedPolynomialModel,
    invocation: PolynomialTheoryInvocation,
    pointCheck: FinitePointCheck,
    assumptions: Assumptions,
    enforcingFactors: Set<Int>,
    lifetimeStop: ExecutionControl,
    certified: (Sample) -> Sample,
): CandidateCompletion = CandidateCompletion { candidate, stop ->
    val activeStop = lifetimeStop or stop
    val source = shared.source
    val bools = BooleanArray(source.numBoolVars) { candidate.boolValue(it) }
    val ints = LongArray(source.numIntVars) { candidate.intValue(it) }
    val discreteFailure = checkDiscretePart(
        source, bools, ints, pointCheck, assumptions, enforcingFactors, activeStop,
    )
    val snappedPoint = if (discreteFailure == null) snapRealCoordinates(source, candidate) else null
    if (discreteFailure != null || snappedPoint == null) {
        return@CandidateCompletion discreteFailure ?: Completion.Refuted(work = 1)
    }
    val boolPins = (0 until source.numBoolVars).associateWith { bools[it] }
    val intPins = shared.integerColumns.map { (id, column) -> column to BigFraction.ofLong(ints[id]) }.toMap()
    val workBefore = invocation.stats.workSpent

    fun movesSpent(): Long =
        LeafRealCompletion.movesFor((invocation.stats.workSpent - workBefore).coerceAtLeast(0L).toDouble())

    fun witnessOf(query: QfNraResult.Satisfiable): Completion.Witness {
        val verified = certified(shared.capture(query.assignment, bools, ints))
        val nReals = source.numRealVars
        val reals = DoubleArray(candidate.numRealVars) { id ->
            if (id < nReals) verified.approximateRealValue(id) else candidate.approximateRealValue(id)
        }
        return Completion.Witness(
            candidate.copy(bools = bools, ints = ints, reals = reals).also { it.completedSourceWitness = verified },
            movesSpent(),
        )
    }

    val pointPins = LinkedHashMap<Int, BigFraction>(intPins.size + source.numRealVars).apply {
        putAll(intPins)
        for (r in 0 until source.numRealVars) put(r, snappedPoint.snapped[r])
    }
    val pointQuery = invocation.check(PolynomialCondition(boolPins, pointPins, pointPins), activeStop)
    if (pointQuery is QfNraResult.Satisfiable) return@CandidateCompletion witnessOf(pointQuery)
    if (activeStop()) return@CandidateCompletion Completion.Undecided(movesSpent())

    val boxCondition = isolatingBoxCondition(boolPins, intPins, snappedPoint)
    when (val boxQuery = invocation.check(boxCondition, activeStop)) {
        is QfNraResult.Satisfiable -> witnessOf(boxQuery)
        is QfNraResult.Unsatisfiable -> Completion.Refuted(work = movesSpent())
        is QfNraResult.Unknown -> Completion.Undecided(work = movesSpent())
    }
}

@Suppress("LongParameterList")
private fun checkDiscretePart(
    source: Problem,
    bools: BooleanArray,
    ints: LongArray,
    pointCheck: FinitePointCheck,
    assumptions: Assumptions,
    enforcingFactors: Set<Int>,
    stop: ExecutionControl,
): Completion? {
    if (enforcingFactors.isEmpty() && assumptions.isEmpty && assumptions.deductions.isEmpty) return null
    val discreteSample = Sample(bools, ints, DoubleArray(source.numRealVars))
    return when (pointCheck.check(Candidate(discreteSample, Unit), stop, assumptions)) {
        is Verification.Rejected -> Completion.Refuted(work = 1)
        is Verification.Indeterminate -> Completion.Undecided(work = 1)
        is Verification.Accepted -> null
    }
}

private fun isolatingBoxCondition(
    boolPins: Map<Int, Boolean>,
    intPins: Map<Int, BigFraction>,
    snappedPoint: SnappedRealPoint,
): PolynomialCondition {
    val delta = BigFraction.of(bigIntOf(1L), bigIntOf(QFNRA_LS_BOX_DENOMINATOR))
    val nReals = snappedPoint.snapped.size
    val boxLo = LinkedHashMap<Int, BigFraction>(intPins.size + nReals).apply { putAll(intPins) }
    val boxHi = LinkedHashMap<Int, BigFraction>(intPins.size + nReals).apply { putAll(intPins) }
    for (r in 0 until nReals) {
        val q = snappedPoint.snapped[r]
        var lo = q - delta
        var hi = q + delta
        snappedPoint.lowerBounds[r]?.let { if (lo < it) lo = it }
        snappedPoint.upperBounds[r]?.let { if (hi > it) hi = it }
        boxLo[r] = lo
        boxHi[r] = hi
    }
    return PolynomialCondition(boolPins, boxLo, boxHi)
}

private class PolynomialRealDagLowerer(shared: SharedPolynomialModel) {
    private val source = shared.source
    private val coordToInt = HashMap<Int, Int>(shared.integerColumns.size).apply {
        for ((intId, column) in shared.integerColumns) put(column, intId)
    }
    private val intShadows = HashMap<Int, Int>()
    private val opaqueCoords = HashMap<Int, Int>()
    private val productCache = HashMap<Long, Int>()
    private val powerCache = HashMap<Long, Int>()
    val realLowers = MutableList(source.numRealVars) { source.realLower[it] }
    val realUppers = MutableList(source.numRealVars) { source.realUpper[it] }
    val factors = ArrayList<Factor>()
    val auxInitSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    var hasUnloweredRealDisjunction = false
        private set

    fun lowerFormula(formula: PolynomialRealFormula) {
        when (formula) {
            is PolynomialRealFormula.And -> for (op in formula.operands) lowerFormula(op)
            is PolynomialRealFormula.Atom -> lowerAtom(formula)
            is PolynomialRealFormula.Or -> lowerClause(formula.operands)
            is PolynomialRealFormula.BooleanVariable -> factors += Clause(intArrayOf(Lit.make(formula.id.index, true)))
            is PolynomialRealFormula.Not -> {
                val boolVar = formula.operand as? PolynomialRealFormula.BooleanVariable
                if (boolVar != null) {
                    factors += Clause(intArrayOf(Lit.make(boolVar.id.index, false)))
                } else {
                    hasUnloweredRealDisjunction = true
                }
            }
            is PolynomialRealFormula.Constant -> Unit
            else -> hasUnloweredRealDisjunction = true
        }
    }

    private fun lowerClause(operands: List<PolynomialRealFormula>) {
        val lits = IntArray(operands.size)
        for (i in operands.indices) {
            val lit = when (val op = operands[i]) {
                is PolynomialRealFormula.BooleanVariable -> Lit.make(op.id.index, true)
                is PolynomialRealFormula.Not -> (op.operand as? PolynomialRealFormula.BooleanVariable)?.let {
                    Lit.make(it.id.index, false)
                } ?: run {
                    hasUnloweredRealDisjunction = true
                    return
                }
                else -> {
                    hasUnloweredRealDisjunction = true
                    return
                }
            }
            lits[i] = lit
        }
        if (lits.isNotEmpty()) factors += Clause(lits)
    }

    private fun lowerAtom(atom: PolynomialRealFormula.Atom) {
        val op = when (atom.relation) {
            PolynomialRelation.EQ -> LinearOp.EQ
            PolynomialRelation.LE, PolynomialRelation.LT -> LinearOp.LE
            PolynomialRelation.GE, PolynomialRelation.GT -> LinearOp.GE
            PolynomialRelation.NE -> return
        }
        val coeffs = LinkedHashMap<Int, Double>()
        val rhs = DoubleArray(1)
        if (!accumulate(atom.left, 1.0, coeffs, rhs) || !accumulate(atom.right, -1.0, coeffs, rhs)) return
        val nonZero = coeffs.entries.filter { it.value != 0.0 && it.value.isFinite() }
        if (nonZero.isEmpty() || !rhs[0].isFinite()) return
        factors += Linear(
            IntArray(0),
            DoubleArray(0),
            IntArray(nonZero.size) { nonZero[it].key },
            DoubleArray(nonZero.size) { nonZero[it].value },
            op,
            rhs[0],
        )
    }

    private fun realVarOfCoord(coord: Int): Int {
        if (coord in 0 until source.numRealVars) return coord
        val intId = coordToInt[coord]
        if (intId != null) {
            return intShadows.getOrPut(intId) {
                val aux = allocAux()
                factors += Linear(
                    intArrayOf(intId),
                    doubleArrayOf(1.0),
                    intArrayOf(aux),
                    doubleArrayOf(-1.0),
                    LinearOp.EQ,
                    0.0,
                )
                auxInitSteps += { sample, reals -> reals[aux] = sample.intValue(intId).toDouble() }
                aux
            }
        }
        return opaqueCoords.getOrPut(coord) { allocAux() }
    }

    private fun allocAux(): Int {
        val id = realLowers.size
        realLowers += Double.NEGATIVE_INFINITY
        realUppers += Double.POSITIVE_INFINITY
        return id
    }

    private fun productVar(a: Int, b: Int): Int {
        val lo = minOf(a, b)
        val hi = maxOf(a, b)
        val key = (lo.toLong() shl 32) or (hi.toLong() and 0xFFFF_FFFFL)
        return productCache.getOrPut(key) {
            val aux = allocAux()
            factors += Product.real(lo, hi, aux)
            auxInitSteps += { _, reals -> reals[aux] = reals[lo] * reals[hi] }
            aux
        }
    }

    private fun powerVar(base: Int, exponent: Int): Int {
        val key = (base.toLong() shl 32) or (exponent.toLong() and 0xFFFF_FFFFL)
        return powerCache.getOrPut(key) {
            val aux = allocAux()
            factors += Power(
                Power.Coordinate.Real(SourceRealId(base)),
                exponent,
                Power.Coordinate.Real(SourceRealId(aux)),
            )
            auxInitSteps += { _, reals -> reals[aux] = reals[base].pow(exponent) }
            aux
        }
    }

    private fun materialize(expr: PolynomialExpression): Int? {
        if (expr is PolynomialExpression.Variable) return realVarOfCoord(expr.id.index)
        val coeffs = LinkedHashMap<Int, Double>()
        val rhs = DoubleArray(1)
        if (!accumulate(expr, 1.0, coeffs, rhs) || !rhs[0].isFinite()) return null
        val nonZero = coeffs.entries.filter { it.value != 0.0 && it.value.isFinite() }
        if (rhs[0] == 0.0 && nonZero.size == 1 && nonZero[0].value == 1.0) return nonZero[0].key
        val aux = allocAux()
        val vars = IntArray(nonZero.size + 1) { if (it < nonZero.size) nonZero[it].key else aux }
        val weights = DoubleArray(nonZero.size + 1) { if (it < nonZero.size) nonZero[it].value else -1.0 }
        // `sum(w_i * v_i) - aux == rhs[0]` means `aux == sum(w_i * v_i) - rhs[0]`.
        factors += Linear(IntArray(0), DoubleArray(0), vars, weights, LinearOp.EQ, rhs[0])
        val constant = -rhs[0]
        auxInitSteps += { _, reals ->
            var sum = constant
            for (i in nonZero.indices) sum += nonZero[i].value * reals[nonZero[i].key]
            reals[aux] = sum
        }
        return aux
    }

    private fun accumulate(
        expr: PolynomialExpression,
        scale: Double,
        coeffs: MutableMap<Int, Double>,
        rhs: DoubleArray,
    ): Boolean {
        if (!scale.isFinite()) return false
        return when (expr) {
            is PolynomialExpression.Constant -> {
                val term = expr.fraction().toDouble() * scale
                if (!term.isFinite()) false else {
                    rhs[0] -= term
                    rhs[0].isFinite()
                }
            }
            is PolynomialExpression.Variable -> {
                val r = realVarOfCoord(expr.id.index)
                val next = (coeffs[r] ?: 0.0) + scale
                if (!next.isFinite()) false else {
                    coeffs[r] = next
                    true
                }
            }
            is PolynomialExpression.Sum -> expr.operands.all { accumulate(it, scale, coeffs, rhs) }
            is PolynomialExpression.Product -> accumulateProduct(expr.operands, scale, coeffs, rhs)
            is PolynomialExpression.Power -> when (expr.exponent) {
                0 -> {
                    rhs[0] -= scale
                    rhs[0].isFinite()
                }
                1 -> accumulate(expr.base, scale, coeffs, rhs)
                else -> {
                    val baseVar = materialize(expr.base) ?: return false
                    val p = powerVar(baseVar, expr.exponent)
                    val next = (coeffs[p] ?: 0.0) + scale
                    if (!next.isFinite()) false else {
                        coeffs[p] = next
                        true
                    }
                }
            }
        }
    }

    private fun accumulateProduct(
        operands: List<PolynomialExpression>,
        scale: Double,
        coeffs: MutableMap<Int, Double>,
        rhs: DoubleArray,
    ): Boolean {
        var factorScale = scale
        val dynamic = ArrayList<PolynomialExpression>(operands.size)
        for (op in operands) {
            if (op is PolynomialExpression.Constant) {
                factorScale *= op.fraction().toDouble()
                if (!factorScale.isFinite()) return false
            } else {
                dynamic += op
            }
        }
        if (factorScale == 0.0) return true
        return when (dynamic.size) {
            0 -> {
                rhs[0] -= factorScale
                rhs[0].isFinite()
            }
            1 -> accumulate(dynamic[0], factorScale, coeffs, rhs)
            else -> {
                var acc = materialize(dynamic[0]) ?: return false
                for (i in 1 until dynamic.size) {
                    val nextVar = materialize(dynamic[i]) ?: return false
                    acc = productVar(acc, nextVar)
                }
                val next = (coeffs[acc] ?: 0.0) + factorScale
                if (!next.isFinite()) false else {
                    coeffs[acc] = next
                    true
                }
            }
        }
    }
}
