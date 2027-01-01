package com.eignex.klause.theory.transcendental

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.approximate
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.theory.qfnra.MAX_SHARED_SUBRESULTANT_ENTRIES
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.ProjectionSubresultantCache
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.klause.util.work.ArithmeticInterrupted
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

@InternalKlauseApi
class TranscendentalCondition(
    val rational: PolynomialCondition = PolynomialCondition(),
    lowerStrict: Set<Int> = emptySet(),
    upperStrict: Set<Int> = emptySet(),
    val objective: TranscendentalObjectiveQuery? = null,
) {
    val lowerStrict = lowerStrict.toSet()
    val upperStrict = upperStrict.toSet()
}

@InternalKlauseApi
class TranscendentalWitness(
    bools: BooleanArray,
    integers: List<BigInt>,
    reals: List<ExactRealValue>,
    coordinates: List<ExactRealValue>,
    val objectiveValue: ExactRealValue? = null,
) {
    private val booleanValues = bools.copyOf()
    private val integerValues = integers.toList()
    private val realValues = reals.toList()
    private val numericValues = coordinates.toList()
    val bools: BooleanArray get() = booleanValues.copyOf()
    val integers: List<BigInt> get() = integerValues.toList()
    val reals: List<ExactRealValue> get() = realValues.toList()
    val coordinates: List<ExactRealValue> get() = numericValues.toList()

    // The same numbers beside [bools], which may differ only in Booleans that nothing checked here reads.
    fun withBooleans(bools: BooleanArray): TranscendentalWitness =
        TranscendentalWitness(bools, integerValues, realValues, numericValues, objectiveValue)

    internal fun sourceCheck(arithmetic: ExactRealArithmetic): TranscendentalSourceCheck =
        TranscendentalSourceCheck(arithmetic, numericValues, booleanValues)
}

@InternalKlauseApi
sealed interface TranscendentalCheckResult {
    @InternalKlauseApi
    data class Witness(val value: TranscendentalWitness) : TranscendentalCheckResult

    @InternalKlauseApi
    data object Refuted : TranscendentalCheckResult

    @InternalKlauseApi
    data object Unknown : TranscendentalCheckResult
}

@InternalKlauseApi
class TranscendentalTheoryService(
    private val source: TranscendentalProblem,
    cancellation: ExecutionControl = ExecutionControl.Never,
    private val maximumWork: Long? = null,
    maximumBits: Int? = null,
    private val polynomialLimits: PolynomialLimits = PolynomialLimits(),
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    val work: Long get() = stop.spent
    var representationDeclined: Boolean = false
        private set
    val exhausted: Boolean get() = maximumWork?.let { work >= it } == true || representationDeclined
    private var worker = ExecutionControl.Never
    private val stop = object : ArithmeticBudget(cancellation, maximumWork) {
        override val exhausted: Boolean get() = this@TranscendentalTheoryService.exhausted
        override fun isCancelled(): Boolean = super.isCancelled() || worker() || representationDeclined
    }
    private val transcendental = TranscendentalArithmetic(stop, maximumBits)
    private val polynomial = PolynomialArithmetic(stop, polynomialLimits)
    private val arithmetic = ExactRealArithmetic(transcendental, AlgebraicArithmetic(polynomial))
    private val subresultantCache = ProjectionSubresultantCache(MAX_SHARED_SUBRESULTANT_ENTRIES)
    private val equalities = TranscendentalEqualityOrder(source.formula, arithmetic)
    private val integerCoordinates = source.integerCoordinates.toSet()

    // The Booleans that the source's own expressions read. The other ones belong to its factors.
    private val sourceBooleans: Set<Int> by lazy(LazyThreadSafetyMode.NONE) {
        readBooleans(source.formula) + source.objectiveOrder?.let(::readBooleans).orEmpty()
    }

    init {
        require(maximumWork == null || maximumWork >= 0)
    }

    // The Booleans whose values a check of [condition] can depend on.
    fun booleansOf(condition: TranscendentalCondition): Set<Int> =
        sourceBooleans + condition.objective?.booleans.orEmpty() + condition.rational.bools.keys

    fun clearCaches() {
        subresultantCache.clear()
    }

    fun approximate(value: ExactRealValue): Double = value.approximate(stop)

    fun check(
        condition: TranscendentalCondition = TranscendentalCondition(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        maximumProposals: Int = 8,
        comparisonPrecision: TranscendentalComparisonPrecision? = null,
    ): TranscendentalCheckResult {
        require(maximumProposals >= 0)
        worker = cancellation
        return try {
            transcendental.step()
            if (comparisonPrecision != null) {
                arithmetic.withComparisonLimit(comparisonPrecision.limit, comparisonPrecision::recordTruncation) {
                    query(condition, maximumProposals)
                }
            } else {
                query(condition, maximumProposals)
            }
        } catch (_: ArithmeticInterrupted) {
            TranscendentalCheckResult.Unknown
        } catch (_: ArithmeticResourceLimit) {
            representationDeclined = true
            TranscendentalCheckResult.Unknown
        } finally {
            worker = ExecutionControl.Never
        }
    }

    private fun query(condition: TranscendentalCondition, maximumProposals: Int): TranscendentalCheckResult {
        val pins = condition.rational
        require(pins.bools.keys.all { it in 0 until source.boolCount })
        require((pins.lower.keys + pins.upper.keys).all { it in 0 until source.numericCount })
        if (pins.lower.any { (id, lower) -> pins.upper[id]?.let { it < lower } == true }) {
            return TranscendentalCheckResult.Refuted
        }
        val objective = condition.objective
        val ordered = objective?.order(source) != null
        if (objective?.incumbent != null && (ordered || objective.hasNonrationalCutoff)) {
            endpointImprovement(condition, objective.incumbent)?.let {
                return TranscendentalCheckResult.Witness(it)
            }
            if (ordered && source.auxiliaryCount > 0) {
                val auxiliaryStart = source.numericCount - source.auxiliaryCount
                endpointImprovement(condition, objective.incumbent, auxiliaryStart)?.let {
                    return TranscendentalCheckResult.Witness(it)
                }
            }
        }
        val strict = buildList {
            fun addBounds(ids: Set<Int>, values: Map<Int, BigFraction>, relation: PolynomialRelation) {
                for (id in ids) {
                    val value = requireNotNull(values[id])
                    add(PolynomialRealFormula.Atom(PolynomialExpression.Variable(SourceRealId(id)), relation,
                        PolynomialExpression.Constant.of(value)))
                }
            }
            addBounds(condition.lowerStrict, pins.lower, PolynomialRelation.GT)
            addBounds(condition.upperStrict, pins.upper, PolynomialRelation.LT)
        }
        val cutoff = objective?.cutoffFormula(source, arithmetic)
        if (objective?.incumbent != null && !ordered && !objective.hasNonrationalCutoff &&
            cutoff?.comparedApplications()?.ordered == true
        ) {
            endpointImprovement(condition, objective.incumbent)?.let {
                return TranscendentalCheckResult.Witness(it)
            }
        }
        val formula = cutoff?.let { TranscendentalFormula.And(listOf(source.formula, it)) } ?: source.formula
        val lp = try {
            TranscendentalLpSearch(
                source, condition, polynomial, arithmetic, stop, strict, formula,
                bnbTuning, lpEngineTuning,
            )
        } catch (_: ArithmeticResourceLimit) {
            null
        }
        var lpPending = lp != null
        var exact: QfNraQuery? = null
        var exactPending = true
        var observedBools: BooleanArray? = null
        try {
            while (lpPending || exactPending) {
                if (lpPending) {
                    val result = checkNotNull(lp).advance(
                        accept = { point, bools ->
                            observedBools = bools
                            certifyLpPoint(point, bools, condition)
                        },
                        complete = { atoms, bools -> prepareRegionCompletion(atoms, bools, condition, strict) },
                    )
                    if (result != null && result != TranscendentalCheckResult.Unknown) return result
                    lpPending = result == null
                    if (!lpPending) lp.close()
                }
                if (exactPending) {
                    val query = exact ?: polynomialCompletion(formula, condition, strict, cutoff).also { exact = it }
                    val result = query.next() ?: continue
                    exactPending = false
                    // The exact query contains only conjuncts required by the original source.
                    if (result is QfNraResult.Unsatisfiable) return TranscendentalCheckResult.Refuted
                    val assignment = (result as? QfNraResult.Satisfiable)?.assignment
                    if (assignment != null) {
                        certify(assignment, assignment.bools, condition)?.let {
                            return TranscendentalCheckResult.Witness(it)
                        }
                    }
                    val bools = observedBools ?: assignment?.bools
                        ?: BooleanArray(source.boolCount) { pins.bools[it] ?: false }
                    rationalProposal(bools, condition, maximumProposals)?.let {
                        return TranscendentalCheckResult.Witness(it)
                    }
                }
            }
            return TranscendentalCheckResult.Unknown
        } finally {
            lp?.close()
            exact?.close()
        }
    }

    private fun polynomialCompletion(
        formula: TranscendentalFormula,
        condition: TranscendentalCondition,
        strict: List<PolynomialRealFormula>,
        cutoff: TranscendentalFormula.Atom?,
    ): QfNraQuery {
        val algebraic = cutoff?.takeIf { condition.objective?.hasNonrationalCutoff == true }?.let {
            algebraicObjectiveCutoff(it, source.formula, source.numericCount, transcendental)
        }
        val constraints = listOfNotNull(polynomialProposal(formula, transcendental), algebraic?.formula)
        return polynomialQuery(constraints + strict, algebraic?.coordinates ?: source.numericCount, condition)
    }

    private fun polynomialQuery(
        constraints: List<PolynomialRealFormula>,
        coordinates: Int,
        condition: TranscendentalCondition,
    ) = QfNraQuery(
        PolynomialRealFormula.And(constraints), source.boolCount, coordinates,
        QfNraParams(stop, polynomialLimits = polynomialLimits, bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning),
        condition.rational,
        sharedSubresultantCache = subresultantCache,
    )

    private fun prepareRegionCompletion(
        atoms: List<PolynomialAtom>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
        strict: List<PolynomialRealFormula>,
    ): TranscendentalPolynomialCompletion? {
        val formula = polynomialRegion(atoms, source.numericCount, transcendental) ?: return null
        val query = polynomialQuery(listOf(formula) + strict, source.numericCount, condition)
        return polynomialCompletion(query) { assignment -> certify(assignment, bools, condition) }
    }

    private fun certifyLpPoint(
        point: List<BigFraction>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
    ): TranscendentalWitness? {
        val proposed = List(source.numericCount) { arithmetic.rational(point[it]) }
        certify(proposed, bools, condition)?.let { return it }
        interpolateIncumbent(point, bools, condition)?.let { return it }
        if (source.integerCoordinates.all { point[it].isInteger }) return null
        val rounded = proposed.toMutableList()
        for (id in source.integerCoordinates) {
            transcendental.step()
            rounded[id] = arithmetic.rational(point[id].ceil())
        }
        return certify(rounded, bools, condition)
    }

    private fun interpolateIncumbent(
        point: List<BigFraction>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
    ): TranscendentalWitness? {
        val objective = condition.objective ?: return null
        val incumbent = objective.incumbent ?: return null
        val held = incumbent.bools
        fun agree(ids: Set<Int>): Boolean = ids.all { held[it] == bools[it] }
        if (!agree(sourceBooleans) || !agree(objective.booleans)) return null
        val center = incumbent.coordinates.map { it.rational ?: return null }
        if (source.integerCoordinates.any { point[it] != center[it] }) return null
        // Move toward the known feasible point if the relaxation's point violates a source function.
        var candidate = point.take(center.size)
        repeat(INCUMBENT_INTERPOLATION_STEPS) {
            candidate = candidate.indices.map { id ->
                transcendental.divide(transcendental.add(candidate[id], center[id]), BigFraction.ofLong(2))
            }
            certify(candidate.map(arithmetic::rational), bools, condition)?.let { return it }
        }
        return null
    }

    // A stated endpoint can be attained even when an open improvement region supplies only interior proposals.
    private fun endpointImprovement(
        condition: TranscendentalCondition,
        incumbent: TranscendentalWitness,
        auxiliaryStart: Int? = null,
    ): TranscendentalWitness? {
        val values = incumbent.coordinates.toMutableList()
        val bools = incumbent.bools
        val attempted = HashSet<Pair<SourceRealId, PolynomialExpression.Constant>>()
        val bounds = source.formula.requiredAtoms(transcendental::step) {
            it.relation == PolynomialRelation.LE || it.relation == PolynomialRelation.GE
        }
        for (bound in bounds) {
            val coordinate = (bound.left as? TranscendentalExpression.Variable)
                ?: (bound.right as? TranscendentalExpression.Variable) ?: continue
            val id = coordinate.id.index
            if (auxiliaryStart != null && id >= auxiliaryStart) continue
            val endpoint = ((if (coordinate == bound.left) bound.right else bound.left)
                as? TranscendentalExpression.Constant)?.value ?: continue
            if (!attempted.add(coordinate.id to endpoint)) continue
            transcendental.step()
            val previous = values[id]
            val value = endpoint.fraction()
            if (previous.rational == value) continue
            values[id] = arithmetic.rational(value)
            val witness = try {
                certify(values, bools, condition, auxiliaryStart)
            } catch (limit: ArithmeticResourceLimit) {
                if (auxiliaryStart == null) throw limit
                null
            }
            if (witness != null) return witness
            values[id] = previous
        }
        return null
    }

    private fun rationalProposal(
        bools: BooleanArray,
        condition: TranscendentalCondition,
        maximumProposals: Int,
    ): TranscendentalWitness? {
        val pins = condition.rational
        val hints = listOf(0L, 1L, -1L, 2L, -2L, 4L, -4L, 8L)
        for (attempt in 0 until minOf(maximumProposals, hints.size)) {
            transcendental.step()
            val proposed = List(source.numericCount) { id ->
                val lower = pins.lower[id]
                val upper = pins.upper[id]
                var point = BigFraction.ofLong(hints[attempt])
                if (lower != null && upper != null) {
                    val part = BigFraction.ofLong(when (attempt % 4) {
                        0 -> 4
                        1 -> 6
                        2 -> 2
                        else -> 7
                    })
                    val width = transcendental.add(upper, lower.negated())
                    point = transcendental.add(lower,
                        transcendental.divide(transcendental.multiply(width, part), BigFraction.ofLong(8)))
                } else if (lower != null && point <= lower) point = lower + BigFraction.ONE
                else if (upper != null && point >= upper) point = upper - BigFraction.ONE
                if (id in source.integerCoordinates) point = point.ceil()
                arithmetic.rational(point)
            }
            certify(proposed, bools, condition)?.let { return it }
        }
        return null
    }

    private fun certify(
        assignment: QfNraAssignment,
        bools: BooleanArray,
        condition: TranscendentalCondition,
    ): TranscendentalWitness? =
        certify(List(source.numericCount) { arithmetic.scalar(assignment.realValue(it)) }, bools, condition)

    private fun certify(
        proposal: List<ExactRealValue>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
        auxiliaryStart: Int? = null,
    ): TranscendentalWitness? {
        val pins = condition.rational
        if (pins.bools.any { (id, value) -> bools[id] != value }) return null
        val repaired = repairTranscendentalCandidate(source.formula, proposal, bools, arithmetic, auxiliaryStart)
        witnessAt(repaired, bools, condition)?.let { return it }
        val solved = equalities.solve(proposal, bools, integerCoordinates, pins) ?: return null
        return witnessAt(solved, bools, condition)
    }

    private fun witnessAt(
        values: List<ExactRealValue>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
    ): TranscendentalWitness? {
        val pins = condition.rational
        fun obey(bounds: Map<Int, BigFraction>, strict: Set<Int>, lower: Boolean): Boolean = bounds.all { (id, value) ->
            val comparison = arithmetic.compare(values[id], arithmetic.rational(value))
            comparison != null && if (lower) comparison > 0 || (comparison == 0 && id !in strict)
            else comparison < 0 || (comparison == 0 && id !in strict)
        }
        if (!obey(pins.lower, condition.lowerStrict, true) || !obey(pins.upper, condition.upperStrict, false)) {
            return null
        }
        val integers = source.integerCoordinates.map { id ->
            val scalar = values[id].algebraic ?: return null
            arithmetic.algebraic.exactInteger(scalar) ?: return null
        }
        val check = TranscendentalSourceCheck(arithmetic, values, bools)
        val objective = condition.objective
        val score = objective?.checkedValue(check, arithmetic)
        if (objective != null && score == null) return null
        if (check.check(source.formula) != SourceTruth.TRUE) return null
        return TranscendentalWitness(bools, integers, source.realCoordinates.map(values::get), values, score)
    }
}
