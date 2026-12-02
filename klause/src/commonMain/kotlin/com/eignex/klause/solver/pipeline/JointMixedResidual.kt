package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs

internal class JointMixedResidual private constructor(
    private val columns: Int,
    private val reals: Int,
    private val cap: Int,
    private val objective: Int,
    private val rows: List<Residual>,
) {
    private class Residual(val positive: Int, val negative: Int, val rhs: Long, val weights: LongArray)

    data class Result(val status: String, val visited: Long = 0L, val sample: Sample? = null,
        val value: BigFraction? = null)

    private fun residuals(bits: Long): LongArray = LongArray(rows.size) {
        val row = rows[it]
        var residual = row.rhs
        var one = bits
        while (one != 0L) {
            residual -= row.weights[one.countTrailingZeroBits()]
            one = one and (one - 1L)
        }
        residual
    }

    private fun witness(bits: Long): Pair<Sample, BigFraction> {
        val residuals = residuals(bits)
        val bound = residuals.maxOf(::abs)
        val values = LongArray(reals)
        values[cap] = bound
        values[objective] = bound
        for ((i, row) in rows.withIndex()) {
            val residual = residuals[i]
            values[row.positive] = maxOf(0L, residual)
            values[row.negative] = maxOf(0L, -residual)
        }
        return Sample(BooleanArray(0), LongArray(columns) { (bits ushr it) and 1L },
            DoubleArray(reals) { values[it].toDouble() },
            exactReals = values.map(BigFraction::ofLong)) to BigFraction.ofLong(bound)
    }

    companion object {
        private fun real(id: Int) = SourceCoordinate(SourceCoordinate.Kind.Real, id)
        private fun integer(id: Int) = SourceCoordinate(SourceCoordinate.Kind.Integer, id)

        private fun whole(value: BigFraction): Long? {
            if (value.den != BIG_ONE || !value.num.fitsLong()) return null
            return value.num.toLongExact().takeIf { it in -1_000_000_000L..1_000_000_000L }
        }

        private fun opposite(first: SourceInequality, second: SourceInequality): Boolean =
            first.rhs == second.rhs.negated() && first.supportSize == second.supportSize &&
                first.coefficients.all { (id, value) -> second.coefficient(id) == value.negated() }

        private fun prepare(source: SourceProofContext, center: Sample,
            budget: SourceLpBudget, stop: ExecutionControl): JointMixedResidual? {
            val funding = checkNotNull(budget.funding)
            val columns = center.numIntVars
            val reals = center.numRealVars
            if (columns !in 2..62 || reals !in 4..96 || center.numBoolVars != 0 || source.premiseCount > 4096 ||
                source.scope.condition.coordinateRestrictionCount != 0L ||
                source.scope.condition.integerRowStorageEntries != 0L || !source.objectiveConstant.isZero ||
                source.scope.objective?.sense != ObjectiveSense.MINIMIZE) return null
            val work = 1L + source.premiseCount.toLong() * (16L + 8L * columns)
            val bytes = 4096L + source.premiseCount * 128L + 16L * reals * columns
            if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) return null
            budget.observe(preparation = work)
            val objective = source.objective.entries.singleOrNull()?.takeIf {
                it.key.kind == SourceCoordinate.Kind.Real && it.key.id in 0 until reals && it.value == BigFraction.ONE
            }?.key ?: return null
            val rows = source.premises.values.map {
                if (stop() || it.guardCount != 0 || it.integerPinCount != 0 || it.inequality.strict) return null
                it.inequality
            }
            val bridges = rows.filter { it.coefficient(objective) != null }
            val bridge = bridges.firstOrNull() ?: return null
            if (bridges.size != 2 || !opposite(bridge, bridges[1]) || bridge.supportSize != 2 || !bridge.rhs.isZero) return null
            val cap = bridge.coefficients.keys.single { it != objective }.takeIf {
                it.kind == SourceCoordinate.Kind.Real && it.id in 0 until reals
            } ?: return null
            val bridgeValue = bridge.coefficient(objective) ?: return null
            if (bridgeValue !in listOf(BigFraction.ONE, BigFraction.MINUS_ONE) ||
                bridge.coefficient(cap) != bridgeValue.negated()) return null
            val binaryBounds = mutableSetOf<Pair<Int, Boolean>>()
            val nonnegative = mutableSetOf<Int>()
            val capped = mutableSetOf<Int>()
            val mixed = linkedMapOf<Pair<Int, Int>, MutableList<SourceInequality>>()
            for (row in rows) {
                if (stop()) return null
                if (row in bridges) continue
                val ints = row.coefficients.keys.filter { it.kind == SourceCoordinate.Kind.Integer }
                val realTerms = row.coefficients.keys.filter { it.kind == SourceCoordinate.Kind.Real }
                if (ints.size + realTerms.size != row.supportSize || ints.any { it.id !in 0 until columns } ||
                    realTerms.any { it.id !in 0 until reals }) return null
                when {
                    ints.size == 1 && realTerms.isEmpty() -> {
                        val id = ints.single()
                        val upper = row.coefficient(id) == BigFraction.ONE && row.rhs == BigFraction.ONE
                        val lower = row.coefficient(id) == BigFraction.MINUS_ONE && row.rhs.isZero
                        if ((!upper && !lower) || !binaryBounds.add(id.id to upper)) return null
                    }
                    ints.isEmpty() && realTerms.size == 1 -> {
                        val id = realTerms.single()
                        if (row.coefficient(id) != BigFraction.MINUS_ONE || !row.rhs.isZero ||
                            !nonnegative.add(id.id)) return null
                    }
                    ints.isEmpty() && realTerms.size == 2 && cap in realTerms -> {
                        val id = realTerms.single { it != cap }
                        if (row.coefficient(id) != BigFraction.ONE || row.coefficient(cap) != BigFraction.MINUS_ONE ||
                            !row.rhs.isZero || !capped.add(id.id)) return null
                    }
                    ints.isNotEmpty() && realTerms.size == 2 && cap !in realTerms -> {
                        val ids = realTerms.map { it.id }.sorted()
                        mixed.getOrPut(ids[0] to ids[1]) { mutableListOf() } += row
                    }
                    else -> return null
                }
            }
            if (binaryBounds.size != 2 * columns || cap.id !in nonnegative || mixed.isEmpty()) return null
            val used = mutableSetOf<Int>()
            val residuals = mixed.map { (ids, pair) ->
                if (stop() || pair.size != 2 || !opposite(pair[0], pair[1])) return null
                val row = pair[0]
                val first = row.coefficient(real(ids.first))
                val second = row.coefficient(real(ids.second))
                if (!(first == BigFraction.ONE && second == BigFraction.MINUS_ONE ||
                        second == BigFraction.ONE && first == BigFraction.MINUS_ONE) ||
                    !used.add(ids.first) || !used.add(ids.second)) return null
                val (positive, negative) = if (first == BigFraction.ONE) ids else ids.second to ids.first
                val rhs = whole(row.rhs) ?: return null
                val weights = LongArray(columns) { index ->
                    whole(row.coefficient(integer(index)) ?: BigFraction.ZERO) ?: return null
                }
                Residual(positive, negative, rhs, weights)
            }
            if (used != capped || used + cap.id != nonnegative || used.size + 2 != reals) return null
            return JointMixedResidual(columns, reals, cap.id, objective.id, residuals)
        }

        fun improve(source: SourceProofContext, condition: ExactNeighborhoodCondition, center: Sample,
            cutoff: BigFraction, budget: SourceLpBudget, cancellation: ExecutionControl,
            wider: Boolean = false,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): Result {
            val cutoffLong = whole(cutoff) ?: return Result("CutoffDeclined")
            val funding = checkNotNull(budget.funding)
            val stop = object : ExecutionControl() {
                override fun isCancelled() = cancellation() || funding.paused
                override fun deadline() = cancellation.deadline()
                override val accounting = WorkMeter { units -> budget.observe(boundCertification = units) }
            }
            if (condition.bools.isNotEmpty() || condition.lower != condition.upper) return Result("PinsDeclined")
            val model = prepare(source, center, budget, stop)
                ?: return Result(if (stop()) "Stopped" else "ProjectionDeclined")
            val columns = model.columns
            val pinWork = 1L + 16L * condition.lower.size + model.rows.size.toLong() * columns
            val pinBytes = 1024L + 192L * condition.lower.size + 16L * (columns + model.rows.size)
            if (stop() || funding.availableWork <= pinWork || !funding.reserveAllocation(pinBytes)) {
                return Result("Stopped")
            }
            budget.observe(preparation = pinWork)
            var bits = 0L
            for (id in 0 until columns) {
                val value = center.exactIntValue(id)
                if (value == BIG_ONE) bits = bits or (1L shl id)
                else if (value != BigFraction.ZERO.num) return Result("CenterDeclined")
            }
            for ((id, pin) in condition.lower) {
                if (id !in 0 until columns) return Result("PinsDeclined")
                val value = if (bits and (1L shl id) == 0L) BigFraction.ZERO else BigFraction.ONE
                if (pin != value) return Result("PinsDeclined")
            }
            val free = (0 until columns).filter { it !in condition.lower }
            val origin = model.residuals(bits)
            if (origin.maxOf(::abs) != cutoffLong) return Result("CenterDeclined")
            var visited = 0L
            fun score(first: Int, second: Int?): Long {
                val work = 1L + model.rows.size.toLong() * if (second == null) 4L else 6L
                if (stop() || funding.availableWork <= work) return Long.MAX_VALUE
                budget.observe(preparation = work)
                visited++
                var max = 0L
                for (i in model.rows.indices) {
                    val weights = model.rows[i].weights
                    var value = origin[i]
                    value += if (bits and (1L shl first) == 0L) -weights[first] else weights[first]
                    if (second != null) {
                        value += if (bits and (1L shl second) == 0L) -weights[second] else weights[second]
                    }
                    max = maxOf(max, abs(value))
                }
                return max
            }
            fun check(flip: Long, estimate: Long): Result {
                val work = 1L + model.rows.size.toLong() * (2L + columns) + model.reals
                val bytes = 256L + 64L * (columns + model.reals)
                if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) {
                    return Result("Stopped", visited)
                }
                budget.observe(preparation = work)
                val (sample, value) = model.witness(bits xor flip)
                val pins = source.scope.condition.copy(
                    lower = condition.lower.mapKeys { integer(it.key) },
                    upper = condition.upper.mapKeys { integer(it.key) },
                )
                val scoped = source.atScope(source.scope.copy(condition = pins))
                val proof = SourceEvidence(scoped.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
                if (value != BigFraction.ofLong(estimate) || value >= cutoff ||
                    SourceEvidenceVerifier(scoped.withLinearAuthority()).verify(proof, stop) !=
                    SourceEvidenceCheck.Checked || !originalCheck(sample, value, stop)) {
                    return Result(if (stop()) "Stopped" else "CheckDeclined", visited)
                }
                return Result("Checked", visited, sample, value)
            }
            for (id in free) {
                val value = score(id, null)
                if (value == Long.MAX_VALUE) return Result("Stopped", visited)
                if (value < cutoffLong) return check(1L shl id, value)
            }
            for ((i, first) in free.withIndex()) {
                for (j in i + 1 until free.size) {
                    val second = free[j]
                    val value = score(first, second)
                    if (value == Long.MAX_VALUE) return Result("Stopped", visited)
                    if (value < cutoffLong) return check((1L shl first) or (1L shl second), value)
                }
            }
            if (wider) {
                for (radius in 3..minOf(4, free.size)) {
                    fun probe(start: Int, depth: Int, flip: Long): Result? {
                        if (depth < radius) {
                            for (i in start..(free.size - radius + depth)) {
                                probe(i + 1, depth + 1, flip or (1L shl free[i]))?.let { return it }
                            }
                            return null
                        }
                        val work = 1L + model.rows.size.toLong() * (2L + 2L * radius)
                        if (stop() || funding.availableWork <= work) return Result("Stopped", visited)
                        budget.observe(preparation = work)
                        visited++
                        var maximum = 0L
                        for (i in model.rows.indices) {
                            val weights = model.rows[i].weights
                            var value = origin[i]
                            var moved = flip
                            while (moved != 0L) {
                                val id = moved.countTrailingZeroBits()
                                value += if (bits and (1L shl id) == 0L) -weights[id] else weights[id]
                                moved = moved and (moved - 1L)
                            }
                            maximum = maxOf(maximum, abs(value))
                            if (maximum >= cutoffLong) break
                        }
                        return if (maximum < cutoffLong) check(flip, maximum) else null
                    }
                    probe(0, 0, 0L)?.let { return it }
                }
            }
            return Result("Closed", visited)
        }
    }
}
