package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.approximate
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCreditPool
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.klause.util.reserveWork
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

internal class TranscendentalCondition(
    val rational: PolynomialCondition = PolynomialCondition(),
    lowerStrict: Set<Int> = emptySet(),
    upperStrict: Set<Int> = emptySet(),
    val objective: TranscendentalObjectiveQuery? = null,
) {
    val lowerStrict = lowerStrict.toSet()
    val upperStrict = upperStrict.toSet()
}

internal class TranscendentalWitness(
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

    fun sourceCheck(arithmetic: ExactRealArithmetic): TranscendentalSourceCheck =
        TranscendentalSourceCheck(arithmetic, numericValues, booleanValues)
}

internal sealed interface TranscendentalCheckResult {
    data class Witness(val value: TranscendentalWitness) : TranscendentalCheckResult
    data object Refuted : TranscendentalCheckResult
    data object Unknown : TranscendentalCheckResult
}

internal class TranscendentalTheoryService(
    private val source: TranscendentalProblem,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val maximumWork: Long? = null,
    maximumBits: Int = 65536,
    private val polynomialLimits: PolynomialLimits = PolynomialLimits(),
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    private val pool = WorkCreditPool(maximumWork)
    val work: Long get() = pool.spent
    var representationDeclined: Boolean = false
        private set
    val exhausted: Boolean get() = maximumWork?.let { work >= it } == true || representationDeclined
    private var worker = ExecutionControl.Never
    private val meter = WorkMeter { units ->
        require(units >= 0)
        pool.debit(units)
        cancellation.charge(units)
    }
    private val stop: ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = cancellation() || worker() || exhausted
        override val accounting: WorkMeter get() = meter
        override fun deadline() = cancellation.deadline()
        override val admission: ArithmeticWorkSource get() {
            val parentAccounting = cancellation.admission
            val parentMeter = cancellation.accounting
            return object : ArithmeticWorkSource {
                override val quotaOwner get() = parentAccounting?.quotaOwner
                override val quotaRemaining get() = parentAccounting?.quotaRemaining
                override val quotaAvailable get() = parentAccounting?.quotaAvailable
                override val exhausted get() = this@TranscendentalTheoryService.exhausted ||
                    parentAccounting?.exhausted == true
                override fun reserve(maximum: Int): WorkReservation? = reserveWork(
                    maximum,
                    listOf(pool),
                    parentAccounting,
                ) { if (parentAccounting?.metered != true) parentMeter?.charge(it.toLong()) }
            }
        }
    }
    private val transcendental = TranscendentalArithmetic(stop, maximumBits)
    private val polynomial = PolynomialArithmetic(stop, polynomialLimits)
    private val arithmetic = ExactRealArithmetic(transcendental, AlgebraicArithmetic(polynomial))

    private fun remainingWork(): Long = minOf(
        (maximumWork ?: Long.MAX_VALUE) - work,
        cancellation.admission?.quotaRemaining ?: Long.MAX_VALUE,
    ).coerceAtLeast(0L)

    init {
        require(maximumWork == null || maximumWork >= 0)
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
        } catch (_: TranscendentalInterrupted) {
            TranscendentalCheckResult.Unknown
        } catch (_: PolynomialInterrupted) {
            TranscendentalCheckResult.Unknown
        } catch (_: TranscendentalResourceLimit) {
            representationDeclined = true
            TranscendentalCheckResult.Unknown
        } catch (_: PolynomialResourceLimit) {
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
                        PolynomialExpression.Constant.of(value.num, value.den)))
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
                source, condition, polynomial, arithmetic, stop, ::remainingWork, strict, formula,
                bnbTuning, lpEngineTuning,
            )
        } catch (_: PolynomialResourceLimit) {
            null
        } catch (_: TranscendentalResourceLimit) {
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
                        val point = List(source.numericCount) { arithmetic.scalar(assignment.realValue(it)) }
                        certify(point, assignment.bools, condition)?.let {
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
        return QfNraQuery(
            PolynomialRealFormula.And(constraints + strict),
            source.boolCount, algebraic?.coordinates ?: source.numericCount,
            QfNraParams(
                stop, polynomialLimits = polynomialLimits, bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
            ),
            condition.rational,
        )
    }

    private fun prepareRegionCompletion(
        atoms: List<PolynomialAtom>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
        strict: List<PolynomialRealFormula>,
    ): TranscendentalPolynomialCompletion? {
        val formula = polynomialRegion(atoms, source.numericCount, transcendental) ?: return null
        val query = QfNraQuery(PolynomialRealFormula.And(listOf(formula) + strict), source.boolCount,
            source.numericCount,
            QfNraParams(
                stop, polynomialLimits = polynomialLimits, bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
            ),
            condition.rational)
        return polynomialCompletion(query) { assignment ->
            val point = List(source.numericCount) { arithmetic.scalar(assignment.realValue(it)) }
            certify(point, bools, condition)
        }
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
        val incumbent = condition.objective?.incumbent ?: return null
        if (!incumbent.bools.contentEquals(bools)) return null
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
            val value = BigFraction.of(endpoint.numerator, endpoint.denominator)
            if (previous.rational == value) continue
            values[id] = arithmetic.rational(value)
            val witness = try {
                certify(values, bools, condition, auxiliaryStart)
            } catch (limit: PolynomialResourceLimit) {
                if (auxiliaryStart == null) throw limit
                null
            } catch (limit: TranscendentalResourceLimit) {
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
        proposal: List<ExactRealValue>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
        auxiliaryStart: Int? = null,
    ): TranscendentalWitness? {
        val values = repairTranscendentalCandidate(source.formula, proposal, bools, arithmetic, auxiliaryStart)
        val pins = condition.rational
        if (pins.bools.any { (id, value) -> bools[id] != value }) return null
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
