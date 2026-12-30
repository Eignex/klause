package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Linear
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
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complement
import com.eignex.klause.ir.holds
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
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.math.floor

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

// Lowers the constraints of a model without discrete variables into a local search guide, so that the engine's
// continuous polish descends over real coordinates before a point is snapped for the exact check. Null when the model
// has discrete variables or gives the search no real constraint.
internal fun buildPolynomialRealLocalSearchModel(shared: SharedPolynomialModel): SymbolicLocalSearchModel? {
    val source = shared.source
    if (source.numBoolVars > 0 || source.numIntVars > 0 || source.numRealVars == 0) return null
    val columns = SourceColumns(emptyList(), source.realLower.indices.toList(), PolynomialCondition()) { null }
    for (id in 0 until source.numRealVars) {
        columns.realLowers[id] = source.realLower[id]
        columns.realUppers[id] = source.realUpper[id]
    }
    val guide = PolynomialRealGuide(columns)
    guide.lower(shared.service.formula)
    if (guide.factors.none { it.variables.reals.isNotEmpty() }) return null
    val problem = columns.problem(guide.boolCount, shared.finite.factors.toList() + guide.factors, source.semantics)
    val lsModel = LocalSearchModel.open(problem)
    if (!localSearchSupports(lsModel, completes = true)) return null
    val bools = BooleanArray(guide.boolCount)
    return SymbolicLocalSearchModel(
        model = lsModel,
        initialAssignment = Sample(bools, LongArray(0), columns.realSeed(bools, LongArray(0), guide.realSteps)),
        wideIntPins = emptyMap(),
        sourceIntCount = 0,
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

// The formula as a relaxed guide: an atom or subformula is only implied by its guard, disequalities are left out and
// strict rows are closed, so every exact solution keeps violation zero and exact completion enforces the rest.
@Suppress("TooManyFunctions")
private class PolynomialRealGuide(columns: SourceColumns) {
    val factors = ArrayList<Factor>()
    val realSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    var boolCount = 0
        private set
    private val forms = PolynomialGuideTerms(
        columns, factors, realSteps,
        columns.realLowers.indices.associateWithTo(HashMap<Int, GuideForm>()) { column(Term.ofRealVar(it)) },
        step = {}, relaxed = true,
    )

    private data class VisitKey(val formula: PolynomialRealFormula, val negated: Boolean, val guard: Int)

    private val posReps = HashMap<PolynomialRealFormula, Int>()
    private val negReps = HashMap<PolynomialRealFormula, Int>()
    private val visited = HashSet<VisitKey>()
    private val pending = ArrayDeque<VisitKey>()

    private fun allocBool(): Int = boolCount++

    fun lower(root: PolynomialRealFormula) {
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
        val relation = if (negated) atom.relation.complement() else atom.relation
        // Disequalities exclude a neighborhood around the hyperplane in binary64, which can make near-boundary exact
        // solutions unreachable in the guide; leave them relaxed here so exact completion enforces them.
        val op = relationToLinearOp(relation) ?: return
        val left = forms.expression(atom.left) ?: return
        val right = forms.expression(atom.right) ?: return
        val difference = left - right
        if (difference.terms.isEmpty()) {
            if (!relation.holds(difference.offset.signum()) && guard != Lit.NONE) {
                factors += Clause(intArrayOf(Lit.negate(guard)))
            }
            return
        }
        // Strict inequalities stay closed in the binary64 guide so solutions within float rounding of a boundary
        // still reach violation zero; exact completion enforces strictness inside the isolating box.
        factors += difference.floatRow(
            op,
            reification = if (guard == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
            activatorLit = guard,
        )
    }
}
