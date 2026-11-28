package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.solveQfNra
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCreditPool
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.klause.util.reserveWork
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

internal class TranscendentalCondition(
    val rational: PolynomialCondition = PolynomialCondition(),
    lowerStrict: Set<Int> = emptySet(),
    upperStrict: Set<Int> = emptySet(),
) {
    val lowerStrict = lowerStrict.toSet()
    val upperStrict = upperStrict.toSet()
}

internal class TranscendentalWitness(
    bools: BooleanArray,
    integers: List<BigInt>,
    reals: List<ExactRealValue>,
    coordinates: List<ExactRealValue>,
) {
    private val booleanValues = bools.copyOf()
    private val integerValues = integers.toList()
    private val realValues = reals.toList()
    private val numericValues = coordinates.toList()
    val bools: BooleanArray get() = booleanValues.copyOf()
    val integers: List<BigInt> get() = integerValues.toList()
    val reals: List<ExactRealValue> get() = realValues.toList()
    val coordinates: List<ExactRealValue> get() = numericValues.toList()
}

internal sealed interface TranscendentalCheckResult {
    data class Witness(val value: TranscendentalWitness) : TranscendentalCheckResult
    data object Refuted : TranscendentalCheckResult
    data object Unknown : TranscendentalCheckResult
}

internal class TranscendentalTheoryService(
    private val source: TranscendentalProblem,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val maximumWork: Long? = 100000,
    maximumBits: Int = 65536,
    private val polynomialLimits: PolynomialLimits = PolynomialLimits(),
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

    fun check(
        condition: TranscendentalCondition = TranscendentalCondition(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        maximumProposals: Int = 8,
    ): TranscendentalCheckResult {
        require(maximumProposals >= 0)
        worker = cancellation
        return try {
            transcendental.step()
            query(condition, maximumProposals)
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
        val lp = try {
            TranscendentalLpSearch(source, condition, polynomial, transcendental, stop, ::remainingWork, strict)
        } catch (_: PolynomialResourceLimit) {
            null
        } catch (_: TranscendentalResourceLimit) {
            null
        }
        var lpPending = lp != null
        var legacy: QfNraQuery? = null
        var proposalsPending = true
        try {
            while (lpPending || proposalsPending) {
                if (lpPending) {
                    val result = checkNotNull(lp).advance { point, bools ->
                        certify(List(source.numericCount) { arithmetic.rational(point[it]) }, bools, condition)
                    }
                    if (result != null && result != TranscendentalCheckResult.Unknown) return result
                    lpPending = result == null
                    if (!lpPending) lp.close()
                }
                if (proposalsPending) {
                    val query = legacy ?: legacyRelaxation(condition, strict).also { legacy = it }
                    val result = query.next() ?: continue
                    proposalsPending = false
                    remainingProposals(result, strict, condition, maximumProposals)?.let { return it }
                }
            }
            return TranscendentalCheckResult.Unknown
        } finally {
            lp?.close()
            legacy?.close()
        }
    }

    private fun legacyRelaxation(
        condition: TranscendentalCondition,
        strict: List<PolynomialRealFormula>,
    ): QfNraQuery {
        val pins = condition.rational
        val boxes = pins.lower.mapNotNull { (id, lower) ->
            pins.upper[id]?.let { id to RationalEnclosure(lower, it) }
        }.toMap()
        val relaxation = TranscendentalRelaxationModel(source.numericCount, transcendental, boxes)
        val relaxed = relaxation.formula(source.formula)
        return QfNraQuery(PolynomialRealFormula.And(listOf(relaxed) + strict), source.boolCount,
            relaxation.numericCount, QfNraParams(stop, 4096, polynomialLimits), pins)
    }

    private fun remainingProposals(
        result: QfNraResult,
        strict: List<PolynomialRealFormula>,
        condition: TranscendentalCondition,
        maximumProposals: Int,
    ): TranscendentalCheckResult? {
        val pins = condition.rational
        if (result is QfNraResult.Unsatisfiable) return TranscendentalCheckResult.Refuted
        val bools = (result as? QfNraResult.Satisfiable)?.assignment?.bools
            ?: BooleanArray(source.boolCount) { pins.bools[it] ?: false }
        if (result is QfNraResult.Satisfiable) {
            val proposed = List(source.numericCount) { id ->
                val value = result.assignment.realValue(id)
                if (id in source.integerCoordinates) {
                    arithmetic.rational(BigFraction.of(arithmetic.algebraic.ceilInteger(value), BIG_ONE))
                } else arithmetic.scalar(value)
            }
            certify(proposed, bools, condition)?.let { return TranscendentalCheckResult.Witness(it) }
        }
        val algebraicProposal = solveQfNra(
            PolynomialRealFormula.And(listOf(polynomialProposal(source.formula, transcendental)) + strict),
            source.boolCount, source.numericCount, QfNraParams(stop, 4096, polynomialLimits), pins,
        )
        if (algebraicProposal is QfNraResult.Satisfiable) {
            val proposed = List(source.numericCount) { id ->
                arithmetic.scalar(algebraicProposal.assignment.realValue(id))
            }
            certify(proposed, algebraicProposal.assignment.bools, condition)?.let {
                return TranscendentalCheckResult.Witness(it)
            }
        }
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
                if (id in source.integerCoordinates) point = BigFraction.of(point.ceilInteger(), BIG_ONE)
                arithmetic.rational(point)
            }
            certify(proposed, bools, condition)?.let { return TranscendentalCheckResult.Witness(it) }
        }
        return null
    }

    private fun certify(
        proposal: List<ExactRealValue>,
        bools: BooleanArray,
        condition: TranscendentalCondition,
    ): TranscendentalWitness? {
        val values = repairTranscendentalCandidate(source.formula, proposal, bools, arithmetic)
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
        if (TranscendentalSourceCheck(arithmetic, values, bools).check(source.formula) != SourceTruth.TRUE) return null
        return TranscendentalWitness(bools, integers, source.realCoordinates.map(values::get), values)
    }
}
