package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.children
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LeafRealCompletion
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.localSearchSupports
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
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.postOrder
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
    if (lowerer.hasUnloweredRealAtom || lowerer.factors.none { it.variables.reals.isNotEmpty() }) return null
    val problem = Problem(
        numBoolVars = lowerer.boolVarCount,
        intBounds = source.intBounds,
        factors = (shared.finite.factors.toList() + lowerer.factors).toTypedArray(),
        numRealVars = lowerer.realLowers.size,
        realLower = lowerer.realLowers.toDoubleArray(),
        realUpper = lowerer.realUppers.toDoubleArray(),
        semantics = source.semantics,
    )
    val lsModel = LocalSearchModel.open(problem)
    if (!localSearchSupports(lsModel, completes = true)) return null
    val initBools = BooleanArray(lowerer.boolVarCount) { id ->
        if (id < source.numBoolVars) assumptions.boolValueOrNull(id) ?: false else false
    }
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
    initialBoxWork: Long = QFNRA_LS_BOX_WORK_INITIAL,
    certified: (Sample) -> Sample,
): CandidateCompletion {
    var boxWorkAllowance = initialBoxWork.coerceAtLeast(1L)
    return CandidateCompletion { candidate, stop ->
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
        val pointPins = LinkedHashMap<Int, BigFraction>(intPins.size + source.numRealVars).apply {
            putAll(intPins)
            for (r in 0 until source.numRealVars) put(r, snappedPoint.snapped[r])
        }
        when (val pointQuery = invocation.check(PolynomialCondition(boolPins, pointPins, pointPins), activeStop)) {
            is QfNraResult.Satisfiable -> return@CandidateCompletion buildRealWitness(
                shared, candidate, bools, ints, pointQuery, invocation.stats.workSpent - workBefore, certified,
            )
            is QfNraResult.Unknown -> return@CandidateCompletion Completion.Undecided(
                completionMoves(invocation.stats.workSpent - workBefore),
            )
            is QfNraResult.Unsatisfiable -> Unit
        }
        if (activeStop()) return@CandidateCompletion Completion.Undecided(
            completionMoves(invocation.stats.workSpent - workBefore),
        )
        val boxStartWork = invocation.stats.workSpent
        val boxLimit = boxWorkAllowance
        val boxStop = activeStop or ExecutionControl { invocation.stats.workSpent - boxStartWork >= boxLimit }
        when (val boxQuery = invocation.check(isolatingBoxCondition(boolPins, intPins, snappedPoint), boxStop)) {
            is QfNraResult.Satisfiable -> buildRealWitness(
                shared, candidate, bools, ints, boxQuery, invocation.stats.workSpent - workBefore, certified,
            )
            is QfNraResult.Unsatisfiable -> Completion.Refuted(
                work = completionMoves(invocation.stats.workSpent - workBefore),
            )
            is QfNraResult.Unknown -> {
                if (!activeStop() && invocation.stats.workSpent - boxStartWork >= boxLimit) {
                    boxWorkAllowance = minOf(boxWorkAllowance, Long.MAX_VALUE / 2L) * 2L
                }
                Completion.Undecided(work = completionMoves(invocation.stats.workSpent - workBefore))
            }
        }
    }
}

private fun completionMoves(deltaWork: Long): Long =
    LeafRealCompletion.movesFor(deltaWork.coerceAtLeast(0L).toDouble())

@Suppress("LongParameterList")
private fun buildRealWitness(
    shared: SharedPolynomialModel,
    candidate: Sample,
    bools: BooleanArray,
    ints: LongArray,
    query: QfNraResult.Satisfiable,
    deltaWork: Long,
    certified: (Sample) -> Sample,
): Completion.Witness {
    val verified = certified(shared.capture(query.assignment, bools, ints))
    val nReals = shared.source.numRealVars
    val reals = DoubleArray(candidate.numRealVars) { id ->
        if (id < nReals) verified.approximateRealValue(id) else candidate.approximateRealValue(id)
    }
    return Completion.Witness(
        candidate.copy(reals = reals).also { it.completedSourceWitness = verified },
        completionMoves(deltaWork),
    )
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

private fun relationToLinearOp(relation: PolynomialRelation): LinearOp? = when (relation) {
    PolynomialRelation.EQ -> LinearOp.EQ
    PolynomialRelation.NE -> null
    PolynomialRelation.LE, PolynomialRelation.LT -> LinearOp.LE
    PolynomialRelation.GE, PolynomialRelation.GT -> LinearOp.GE
}

private fun exactConstantSatisfies(
    left: BigFraction,
    right: BigFraction,
    relation: PolynomialRelation,
): Boolean = when (relation) {
    PolynomialRelation.EQ -> left == right
    PolynomialRelation.NE -> left != right
    PolynomialRelation.LE -> left <= right
    PolynomialRelation.LT -> left < right
    PolynomialRelation.GE -> left >= right
    PolynomialRelation.GT -> left > right
}

private fun negateRelation(relation: PolynomialRelation): PolynomialRelation = when (relation) {
    PolynomialRelation.EQ -> PolynomialRelation.NE
    PolynomialRelation.NE -> PolynomialRelation.EQ
    PolynomialRelation.LE -> PolynomialRelation.GT
    PolynomialRelation.LT -> PolynomialRelation.GE
    PolynomialRelation.GE -> PolynomialRelation.LT
    PolynomialRelation.GT -> PolynomialRelation.LE
}

@Suppress("TooManyFunctions")
private class PolynomialRealDagLowerer(shared: SharedPolynomialModel) {
    private val source = shared.source
    private val coordToInt = HashMap<Int, Int>(shared.integerColumns.size).apply {
        for ((intId, column) in shared.integerColumns) put(column, intId)
    }
    private val intShadows = HashMap<Int, Int>()
    private val opaqueCoords = HashMap<Int, Int>()
    private val productCache = HashMap<Long, Int>()
    private val powerCache = HashMap<Long, Int>()
    private val magnitudes = HashMap<PolynomialExpression, Double>()
    private data class VisitKey(val formula: PolynomialRealFormula, val negated: Boolean, val guard: Int)

    private val posReps = HashMap<PolynomialRealFormula, Int>()
    private val negReps = HashMap<PolynomialRealFormula, Int>()
    private val visited = HashSet<VisitKey>()
    private val pending = ArrayDeque<VisitKey>()
    val realLowers = MutableList(source.numRealVars) { source.realLower[it] }
    val realUppers = MutableList(source.numRealVars) { source.realUpper[it] }
    val factors = ArrayList<Factor>()
    val auxInitSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    var boolVarCount = source.numBoolVars
        private set
    var hasUnloweredRealAtom = false
        private set

    private fun allocBool(): Int = boolVarCount++

    fun lowerFormula(root: PolynomialRealFormula) {
        enqueue(root, negated = false, guard = Lit.NONE)
        while (pending.isNotEmpty()) {
            val (formula, negated, guard) = pending.removeFirst()
            stepFormula(formula, negated, guard)
        }
    }

    private fun enqueue(formula: PolynomialRealFormula, negated: Boolean, guard: Int) {
        var current = formula
        var neg = negated
        while (current is PolynomialRealFormula.Not) {
            current = current.operand
            neg = !neg
        }
        val key = VisitKey(current, neg, guard)
        if (visited.add(key)) pending.addLast(key)
    }

    private fun stepFormula(formula: PolynomialRealFormula, negated: Boolean, guard: Int) {
        when (formula) {
            is PolynomialRealFormula.Not -> enqueue(formula.operand, !negated, guard)
            is PolynomialRealFormula.And -> if (!negated) {
                for (op in formula.operands) enqueue(op, false, guard)
            } else {
                lowerDisjunction(formula.operands, negated = true, guard = guard)
            }
            is PolynomialRealFormula.Or -> if (!negated) {
                lowerDisjunction(formula.operands, negated = false, guard = guard)
            } else {
                for (op in formula.operands) enqueue(op, true, guard)
            }
            is PolynomialRealFormula.Atom -> lowerAtom(formula, negated, guard)
            is PolynomialRealFormula.BooleanVariable -> {
                val lit = Lit.make(formula.id.index, !negated)
                factors += if (guard == Lit.NONE) {
                    Clause(intArrayOf(lit))
                } else {
                    Clause(intArrayOf(Lit.negate(guard), lit))
                }
            }
            is PolynomialRealFormula.Constant -> {
                val effective = if (negated) !formula.value else formula.value
                if (!effective && guard != Lit.NONE) factors += Clause(intArrayOf(Lit.negate(guard)))
            }
            is PolynomialSelection -> lowerSelection(formula, negated, guard)
            is PolynomialDistinct -> lowerDistinct(formula, negated, guard)
        }
    }

    private fun lowerDistinct(distinct: PolynomialDistinct, negated: Boolean, guard: Int) {
        val ops = distinct.operands
        if (ops.size < 2) {
            if (negated && guard != Lit.NONE) factors += Clause(intArrayOf(Lit.negate(guard)))
            return
        }
        if (!negated) return
        val equalities = ArrayList<PolynomialRealFormula>(ops.size * (ops.size - 1) / 2)
        for (i in ops.indices) {
            for (j in i + 1 until ops.size) {
                equalities += PolynomialRealFormula.Atom(ops[i], PolynomialRelation.EQ, ops[j])
            }
        }
        lowerDisjunction(equalities, negated = false, guard = guard)
    }

    private fun lowerSelection(selection: PolynomialSelection, negated: Boolean, guard: Int) {
        val condLit = Lit.make(allocBool(), true)
        factors += Clause(intArrayOf(Lit.negate(condLit), represent(selection.condition, negated = false)))
        factors += Clause(intArrayOf(condLit, represent(selection.condition, negated = true)))
        val target = PolynomialExpression.Variable(selection.result)
        val thenAtom = PolynomialRealFormula.Atom(target, PolynomialRelation.EQ, selection.whenTrue)
        val elseAtom = PolynomialRealFormula.Atom(target, PolynomialRelation.EQ, selection.whenFalse)
        if (guard == Lit.NONE) {
            lowerAtom(thenAtom, negated, condLit)
            lowerAtom(elseAtom, negated, Lit.negate(condLit))
        } else {
            val thenGuard = Lit.make(allocBool(), true)
            val elseGuard = Lit.make(allocBool(), true)
            factors += Clause(intArrayOf(Lit.negate(guard), Lit.negate(condLit), thenGuard))
            factors += Clause(intArrayOf(Lit.negate(guard), condLit, elseGuard))
            lowerAtom(thenAtom, negated, thenGuard)
            lowerAtom(elseAtom, negated, elseGuard)
        }
    }

    private fun lowerDisjunction(operands: List<PolynomialRealFormula>, negated: Boolean, guard: Int) {
        when (operands.size) {
            0 -> if (guard != Lit.NONE) factors += Clause(intArrayOf(Lit.negate(guard)))
            1 -> enqueue(operands[0], negated, guard)
            else -> {
                val lits = IntArray(operands.size + if (guard == Lit.NONE) 0 else 1)
                var pos = 0
                if (guard != Lit.NONE) lits[pos++] = Lit.negate(guard)
                for (op in operands) lits[pos++] = represent(op, negated)
                factors += Clause(lits)
            }
        }
    }

    // Memoizes one Boolean representative per (formula, polarity) so shared DAG subformulas lower linearly.
    private fun represent(formula: PolynomialRealFormula, negated: Boolean): Int {
        var current = formula
        var neg = negated
        while (current is PolynomialRealFormula.Not) {
            current = current.operand
            neg = !neg
        }
        val direct = asBoolLit(current, neg)
        if (direct != Lit.NONE) return direct
        val cache = if (neg) negReps else posReps
        cache[current]?.let { return it }
        val rep = Lit.make(allocBool(), true)
        cache[current] = rep
        enqueue(current, neg, rep)
        return rep
    }

    private fun asBoolLit(formula: PolynomialRealFormula, negated: Boolean): Int = when (formula) {
        is PolynomialRealFormula.BooleanVariable -> Lit.make(formula.id.index, !negated)
        is PolynomialRealFormula.Not -> asBoolLit(formula.operand, !negated)
        else -> Lit.NONE
    }

    private fun lowerAtom(atom: PolynomialRealFormula.Atom, negated: Boolean, guard: Int) {
        val relation = if (negated) negateRelation(atom.relation) else atom.relation
        // Disequalities exclude a neighborhood around the hyperplane in binary64, which can make near-boundary exact
        // solutions unreachable in the guide; leave them relaxed here so exact completion enforces them.
        val op = relationToLinearOp(relation) ?: return
        // Screen expression magnitudes before emitting any auxiliary product/power definitions so an overflowing
        // term (including inside an inactive disjunctive branch) cannot make the guide infeasible.
        if (!expressionFitsFloat(atom.left) || !expressionFitsFloat(atom.right)) return
        val coeffs = LinkedHashMap<Int, Double>()
        val rhs = DoubleArray(1)
        if (!accumulate(atom.left, 1.0, coeffs, rhs) || !accumulate(atom.right, -1.0, coeffs, rhs) ||
            !rhs[0].isFinite()
        ) {
            hasUnloweredRealAtom = true
            return
        }
        val nonZero = coeffs.entries.filter { it.value != 0.0 && it.value.isFinite() }
        if (nonZero.isEmpty()) {
            // Only disable a guarded branch on an exact constant comparison; cancelled variables can carry
            // binary64 rounding error, so leaving the guard open keeps the guide sound for exact completion.
            val leftConst = atom.left as? PolynomialExpression.Constant
            val rightConst = atom.right as? PolynomialExpression.Constant
            if (leftConst != null && rightConst != null &&
                !exactConstantSatisfies(leftConst.fraction(), rightConst.fraction(), relation) &&
                guard != Lit.NONE
            ) {
                factors += Clause(intArrayOf(Lit.negate(guard)))
            }
            return
        }
        val reification = if (guard == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED
        // Strict inequalities stay closed in the binary64 guide so solutions within float rounding of a boundary
        // still reach violation zero; exact completion enforces strictness inside the isolating box.
        factors += Linear.real(
            intVars = IntArray(0),
            intCoeffs = DoubleArray(0),
            realVars = IntArray(nonZero.size) { nonZero[it].key },
            realCoeffs = DoubleArray(nonZero.size) { nonZero[it].value },
            op = op,
            bound = rhs[0],
            strict = false,
            reification = reification,
            activatorLit = guard,
        )
    }

    private fun expressionFitsFloat(root: PolynomialExpression): Boolean {
        val magnitude = magnitudes.postOrder(root, {}, { it.children() }) { expr, args ->
            if (args.any { !it.isFinite() }) return@postOrder Double.POSITIVE_INFINITY
            when (expr) {
                is PolynomialExpression.Variable -> coordMagnitude(expr.id.index)
                is PolynomialExpression.Constant -> abs(expr.fraction().toDouble())
                is PolynomialExpression.Sum -> args.sum()
                is PolynomialExpression.Product -> args.fold(1.0) { a, b -> a * maxOf(1.0, b) }
                is PolynomialExpression.Power -> args.single().pow(expr.exponent)
            }
        }
        return magnitude.isFinite()
    }

    private fun coordMagnitude(coord: Int): Double {
        if (coord in 0 until source.numRealVars) {
            val lo = source.realLower[coord].takeIf(Double::isFinite) ?: -TWO_POW_63
            val hi = source.realUpper[coord].takeIf(Double::isFinite) ?: TWO_POW_63
            return maxOf(abs(lo), abs(hi))
        }
        val intId = coordToInt[coord]
        if (intId != null) {
            val lo = if (source.intBounds.hasLower(intId)) source.intBounds.lower(intId).toDouble() else -TWO_POW_63
            val hi = if (source.intBounds.hasUpper(intId)) source.intBounds.upper(intId).toDouble() else TWO_POW_63
            return maxOf(abs(lo), abs(hi))
        }
        return TWO_POW_63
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
