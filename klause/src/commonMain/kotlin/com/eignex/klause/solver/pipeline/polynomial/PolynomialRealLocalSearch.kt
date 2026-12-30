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
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialConflictCore
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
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

// Lowers the polynomial constraints of a real or mixed discrete-real model into a local search guide so that
// continuous polish descends over real coordinates alongside discrete choices before snapping for the exact check.
// Null when the model has no real variables or gives the search no real constraint.
internal fun buildPolynomialRealLocalSearchModel(
    shared: SharedPolynomialModel,
    assumptions: Assumptions = Assumptions.None,
): SymbolicLocalSearchModel? {
    val source = shared.source
    if (source.numRealVars == 0) return null
    val intCoords = List(source.numIntVars) { shared.integerColumns[it] ?: -(it + 1) }
    val columns = SourceColumns(intCoords, source.realLower.indices.toList(), PolynomialCondition()) { null }
    for (id in 0 until source.numIntVars) {
        columns.intLowers[id] = if (source.intBounds.hasLower(id)) source.intBounds.lower(id) else null
        columns.intUppers[id] = if (source.intBounds.hasUpper(id)) source.intBounds.upper(id) else null
    }
    for (id in 0 until source.numRealVars) {
        columns.realLowers[id] = source.realLower[id]
        columns.realUppers[id] = source.realUpper[id]
    }
    val variables = HashMap<Int, GuideForm>(source.numRealVars + shared.integerColumns.size).apply {
        for (id in 0 until source.numRealVars) put(id, column(Term.ofRealVar(id)))
        for ((intId, coord) in shared.integerColumns) put(coord, column(Term.ofIntVar(intId)))
    }
    val guide = PolynomialRealGuide(columns, source.numBoolVars, variables)
    guide.lower(shared.service.formula)
    if (guide.factors.none { it.variables.reals.isNotEmpty() }) return null
    val problem = columns.problem(guide.boolCount, shared.finite.factors.toList() + guide.factors, source.semantics)
    val lsModel = LocalSearchModel.open(problem)
    if (!localSearchSupports(lsModel, completes = true)) return null
    val bools = BooleanArray(guide.boolCount) { id ->
        if (id < source.numBoolVars) assumptions.boolValueOrNull(id) ?: false else false
    }
    val ints = LongArray(source.numIntVars) { id ->
        lsModel.domains[id].clamp(assumptions.intValueOrNull(id) ?: 0L)
    }
    return SymbolicLocalSearchModel(
        model = lsModel,
        initialAssignment = Sample(bools, ints, columns.realSeed(bools, ints, guide.realSteps)),
        wideIntPins = emptyMap(),
        sourceIntCount = source.numIntVars,
        sourceRealCount = source.numRealVars,
        updateAuxReals = { sample, reals -> for (step in guide.realSteps) step(sample, reals) },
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

// Cached sound conflict core over discrete Boolean and integer pins, allowing later candidates that repeat
// the same conflicting discrete choices to skip redundant exact CAD queries.
internal class RefutedDiscreteCore(
    private val bools: Map<Int, Boolean>,
    private val lower: Map<Int, BigFraction>,
    private val upper: Map<Int, BigFraction>,
) {
    fun matches(condition: PolynomialCondition): Boolean {
        for ((id, value) in bools) if (condition.bools[id] != value) return false
        for ((col, bound) in lower) {
            val candidate = condition.lower[col] ?: return false
            if (candidate < bound) return false
        }
        for ((col, bound) in upper) {
            val candidate = condition.upper[col] ?: return false
            if (candidate > bound) return false
        }
        return true
    }

    fun matches(boolValues: BooleanArray, intPins: Map<Int, BigFraction>): Boolean {
        for ((id, value) in bools) if (id !in boolValues.indices || boolValues[id] != value) return false
        for ((col, bound) in lower) {
            val candidate = intPins[col] ?: return false
            if (candidate < bound) return false
        }
        for ((col, bound) in upper) {
            val candidate = intPins[col] ?: return false
            if (candidate > bound) return false
        }
        return true
    }

    companion object {
        fun of(condition: PolynomialCondition, core: PolynomialConflictCore): RefutedDiscreteCore =
            RefutedDiscreteCore(
                bools = buildMap(core.bools.size) {
                    for (id in core.bools) condition.bools[id]?.let { put(id, it) }
                },
                lower = buildMap(core.lower.size) {
                    for (col in core.lower) condition.lower[col]?.let { put(col, it) }
                },
                upper = buildMap(core.upper.size) {
                    for (col in core.upper) condition.upper[col]?.let { put(col, it) }
                },
            )
    }
}

internal fun recordBoundedCore(cache: ArrayDeque<RefutedDiscreteCore>, core: RefutedDiscreteCore) {
    if (cache.size >= SYMBOLIC_LS_REFUTED_CACHE_CAPACITY) cache.removeFirst()
    cache.addLast(core)
}

internal fun conflictCoreFactors(
    problem: Problem,
    integerColumns: Map<Int, Int>,
    core: PolynomialConflictCore?,
    includeReals: Boolean,
): IntArray {
    if (core == null) return emptyIntArray()
    val conflictBools = IntHashSet()
    for (b in core.bools) conflictBools.add(b)
    val coordToInt = if (integerColumns.isEmpty()) emptyMap() else {
        HashMap<Int, Int>(integerColumns.size).apply {
            for ((intId, col) in integerColumns) put(col, intId)
        }
    }
    val conflictInts = IntHashSet()
    val conflictReals = IntHashSet()
    fun recordCoord(col: Int) {
        val intId = coordToInt[col]
        if (intId != null) conflictInts.add(intId)
        else if (includeReals && col in 0 until problem.numRealVars) conflictReals.add(col)
    }
    for (col in core.lower) recordCoord(col)
    for (col in core.upper) recordCoord(col)
    if (conflictBools.isEmpty() && conflictInts.isEmpty() && conflictReals.isEmpty()) return emptyIntArray()
    val matched = IntArrayList()
    for (id in problem.factors.indices) {
        val factor = problem.factors[id]
        val touchesBool = !conflictBools.isEmpty() && factor.boolVars.any { it in conflictBools }
        val touchesInt = !conflictInts.isEmpty() && factor.intVars.any { it in conflictInts }
        val touchesReal = !conflictReals.isEmpty() && factor.variables.reals.any { it in conflictReals }
        if (touchesBool || touchesInt || touchesReal) matched.add(id)
    }
    return matched.toIntArray()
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
    lsProblem: Problem? = null,
    certified: (Sample) -> Sample,
): CandidateCompletion {
    var boxWorkAllowance = initialBoxWork.coerceAtLeast(1L)
    val refutedCores = ArrayDeque<RefutedDiscreteCore>()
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
        if (!activeStop() && refutedCores.any { it.matches(bools, intPins) }) {
            return@CandidateCompletion Completion.Refuted(emptyIntArray(), work = 1L)
        }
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
        val boxCondition = isolatingBoxCondition(boolPins, intPins, snappedPoint)
        when (val boxQuery = invocation.check(boxCondition, boxStop, collectConflictCore = true)) {
            is QfNraResult.Satisfiable -> buildRealWitness(
                shared, candidate, bools, ints, boxQuery, invocation.stats.workSpent - workBefore, certified,
            )
            is QfNraResult.Unsatisfiable -> {
                val core = boxQuery.conflictCore
                if (core != null &&
                    core.lower.none { it in 0 until source.numRealVars } &&
                    core.upper.none { it in 0 until source.numRealVars }
                ) {
                    recordBoundedCore(refutedCores, RefutedDiscreteCore.of(boxCondition, core))
                }
                val factors = lsProblem?.let {
                    conflictCoreFactors(it, shared.integerColumns, core, includeReals = true)
                } ?: emptyIntArray()
                Completion.Refuted(
                    factors = factors,
                    work = completionMoves(invocation.stats.workSpent - workBefore),
                )
            }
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
        is Verification.Rejected -> Completion.Refuted(enforcingFactors.toIntArray(), work = 1)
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
private class PolynomialRealGuide(
    columns: SourceColumns,
    initialBoolCount: Int,
    variables: MutableMap<Int, GuideForm>,
) {
    val factors = ArrayList<Factor>()
    val realSteps = ArrayList<(Sample, DoubleArray) -> Unit>()
    var boolCount = initialBoolCount
        private set
    private val forms = PolynomialGuideTerms(columns, factors, realSteps, variables, step = {}, relaxed = true)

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
