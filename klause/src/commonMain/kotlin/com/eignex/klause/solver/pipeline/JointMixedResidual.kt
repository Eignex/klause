package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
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
    private val source: SourceProofContext,
) {
    private class Residual(val positive: Int, val negative: Int, val rhs: Long, val weights: LongArray)
    private class CheckedResidualPoint(override val context: SourceProofContext, override val sample: Sample) :
        CheckedAffinePoint
    private class ReceivingWorkExhausted : RuntimeException("mixed receiving work allowance exhausted")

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

    fun reconstruct(center: Sample, budget: SourceLpBudget, stop: ExecutionControl): Sample? {
        if (center.numBoolVars != 0 || center.numIntVars != columns || center.numRealVars != reals ||
            center.algebraicReals != null || center.symbolicReals != null || stop()
        ) return null
        val funding = checkNotNull(budget.funding)
        val work = 1L + columns + rows.size.toLong() * (2L + columns) + reals
        val bytes = 256L + 64L * (columns + reals)
        if (funding.availableWork <= work || !funding.reserveAllocation(bytes)) return null
        budget.observe(preparation = work)
        var bits = 0L
        for (id in 0 until columns) {
            if (stop()) return null
            when (center.exactIntValue(id)) {
                BIG_ONE -> bits = bits or (1L shl id)
                BigFraction.ZERO.num -> Unit
                else -> return null
            }
        }
        return witness(bits).first.takeUnless { stop() }
    }

    private fun integralWorkingWitness(sample: Sample, scope: SourceProofContext, value: BigFraction,
        cutoff: BigFraction, funding: SourceLpFunding, stop: ExecutionControl): Boolean {
        val exact = sample.exactReals ?: return false
        val condition = scope.scope.condition
        if (sample.numBoolVars != 0 || sample.numIntVars != columns || sample.numRealVars != reals ||
            exact.size != reals || sample.algebraicReals != null || sample.symbolicReals != null ||
            scope.coordinateCount != columns + reals || !scope.hasSameLinearData(source) ||
            scope.scope.revision != source.scope.revision || scope.scope.objective != source.scope.objective ||
            condition.bools.isNotEmpty() || condition.integerRowStorageEntries != 0L ||
            condition.lower != condition.upper) return false
        val setup = 1L + 8L * (columns + reals + condition.lower.size)
        if (stop()) return false
        if (funding.availableWork <= setup) throw ReceivingWorkExhausted()
        if (!funding.reserveAllocation(96L + 8L * reals)) return false
        stop.charge(setup)
        var bits = 0L
        for (id in 0 until columns) {
            when (sample.exactIntValue(id)) {
                BIG_ONE -> bits = bits or (1L shl id)
                BigFraction.ZERO.num -> Unit
                else -> return false
            }
        }
        for ((id, pin) in condition.lower) {
            if (id.kind != SourceCoordinate.Kind.Integer || id.id !in 0 until columns ||
                pin != BigFraction.ofLong((bits ushr id.id) and 1L)) return false
        }
        if (value >= cutoff || exact[objective] != value || exact[cap] != value) return false
        val limit = whole(value)?.takeIf { it >= 0L } ?: return false
        val values = LongArray(reals) { id -> whole(exact[id])?.takeIf { it in 0L..limit } ?: return false }
        val rowCost = 8L + 2L * bits.countOneBits()
        // The projection bounds every coefficient and right hand side by 10^9 and verifies both orientations.
        for (row in rows) {
            if (stop()) return false
            if (funding.availableWork <= rowCost) throw ReceivingWorkExhausted()
            stop.charge(rowCost)
            var activity = values[row.positive] - values[row.negative]
            var active = bits
            while (active != 0L) {
                activity += row.weights[active.countTrailingZeroBits()]
                active = active and (active - 1L)
            }
            if (activity != row.rhs) return false
        }
        return !stop() && checkInheritedWitness(CheckedResidualPoint(scope, sample), stop) ==
            SourceEvidenceCheck.Checked && !stop()
    }

    class ReceivingSearch(
        private val model: JointMixedResidual,
        private val scope: SourceProofContext,
        private var bits: Long,
        private var cutoff: BigFraction,
        private var threshold: Long,
        private val movable: IntArray,
        private var origin: LongArray,
        private var rowOrder: List<Int>,
        private val budget: SourceLpBudget,
    ) {
        private val funding = checkNotNull(budget.funding)
        private val positions = IntArray(4)
        private var radius = 1
        private var candidate = 0L
        private var estimate = 0L
        private var checkedBits = bits
        var recentered = false
            private set
        var visited = 0L
            private set
        var workingAttempts = 0L
            private set
        var workingChecked = 0L
            private set
        var done = false
            private set

        private fun next() {
            for (i in radius - 1 downTo 0) {
                if (positions[i] < movable.size - radius + i) {
                    positions[i]++
                    for (j in i + 1 until radius) positions[j] = positions[j - 1] + 1
                    return
                }
            }
            radius++
            if (radius <= minOf(4, movable.size)) for (i in 0 until radius) positions[i] = i
        }

        fun advance(cancellation: ExecutionControl,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): Result? =
            advance(cancellation, continueFromChecked = false, originalCheck)

        fun advance(cancellation: ExecutionControl, continueFromChecked: Boolean,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): Result? {
            val first = advanceWithinGrant(cancellation, originalCheck) ?: return null
            if (!continueFromChecked || recentered || !recenter(requireNotNull(first.value), cancellation)) {
                return first
            }
            val second = advanceWithinGrant(cancellation, originalCheck)
            return (second ?: first).copy(visited = visited)
        }

        private fun recenter(value: BigFraction, cancellation: ExecutionControl): Boolean {
            val work = 1L + model.rows.size.toLong() * (2L + model.columns + model.rows.size)
            val bytes = 128L + 32L * (model.columns + model.rows.size)
            if (value.isZero || cancellation() || funding.availableWork <= work ||
                funding.remainingAllocation <= bytes || !funding.reserveAllocation(bytes)
            ) return false
            budget.observe(preparation = work)
            val residuals = model.residuals(checkedBits)
            val order = model.rows.indices.sortedByDescending { abs(residuals[it]) }
            if (cancellation() || funding.paused) return false
            bits = checkedBits
            origin = residuals
            rowOrder = order
            cutoff = value
            threshold = requireNotNull(whole(value))
            positions.fill(0)
            radius = 1
            done = false
            recentered = true
            return true
        }

        private fun advanceWithinGrant(cancellation: ExecutionControl,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): Result? = try {
            advanceGranted(cancellation, originalCheck)
        } catch (_: ReceivingWorkExhausted) {
            null
        }

        private fun advanceGranted(cancellation: ExecutionControl,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): Result? {
            val stop = metered(budget, cancellation)
            fun verifies(sample: Sample, value: BigFraction): Boolean {
                workingAttempts++
                if (!model.integralWorkingWitness(sample, scope, value, cutoff, funding, stop)) return false
                workingChecked++
                return originalCheck(sample, value, stop) && !stop()
            }
            while (!done && !stop()) {
                if (candidate != 0L) {
                    val price = 1L + model.rows.size.toLong() * (2L + model.columns) + model.reals
                    val bytes = 256L + 64L * (model.columns + model.reals)
                    if (funding.availableWork <= price || !funding.reserveAllocation(bytes)) return null
                    budget.observe(preparation = price)
                    val proposedBits = bits xor candidate
                    val (sample, value) = model.witness(proposedBits)
                    val accepted = value == BigFraction.ofLong(estimate) && value < cutoff && verifies(sample, value)
                    if (stop()) return null
                    candidate = 0L
                    if (accepted) {
                        checkedBits = proposedBits
                        done = true
                        return Result("Checked", visited, sample, value)
                    }
                }
                if (radius > minOf(4, movable.size)) {
                    done = true
                    return null
                }
                val rowCost = 2L + 2L * radius
                val poseCost = 2L + 2L * radius
                if (funding.availableWork <= poseCost + rowCost * rowOrder.size) return null
                var mask = 0L
                for (i in 0 until radius) mask = mask or (1L shl movable[positions[i]])
                var value = 0L
                var scored = 0
                for (row in rowOrder) {
                    var activity = origin[row]
                    val weights = model.rows[row].weights
                    for (i in 0 until radius) {
                        val id = movable[positions[i]]
                        activity += if (bits and (1L shl id) == 0L) -weights[id] else weights[id]
                    }
                    value = maxOf(value, abs(activity))
                    scored++
                    if (value >= threshold) break
                }
                budget.observe(preparation = poseCost + rowCost * scored)
                visited++
                if (value < threshold) {
                    candidate = mask
                    estimate = value
                }
                next()
            }
            return null
        }
    }

    companion object {
        private fun real(id: Int) = SourceCoordinate(SourceCoordinate.Kind.Real, id)
        private fun integer(id: Int) = SourceCoordinate(SourceCoordinate.Kind.Integer, id)

        private fun metered(budget: SourceLpBudget, cancellation: ExecutionControl) = object : ExecutionControl() {
            override fun isCancelled() = cancellation() || budget.funding?.paused == true
            override fun deadline() = cancellation.deadline()
            override val accounting = WorkMeter { units ->
                val paid = minOf(units, requireNotNull(budget.funding).availableWork)
                budget.observe(boundCertification = paid)
                if (paid < units) throw ReceivingWorkExhausted()
            }
        }

        fun startReceiving(source: SourceProofContext, condition: ExactNeighborhoodCondition,
            offer: LinearIncumbentCompletion.CheckedOffer, cutoff: BigFraction, budget: SourceLpBudget,
            cancellation: ExecutionControl,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
            projection: JointMixedResidual? = null): ReceivingSearch? {
            val threshold = whole(cutoff) ?: return null
            if (!offer.certifies(source, originalCheck) || condition.bools.isNotEmpty() ||
                condition.lower != condition.upper) return null
            val center = offer.sample
            val stop = metered(budget, cancellation)
            val funding = checkNotNull(budget.funding)
            val model = projectionFor(source, center, budget, stop, projection) ?: return null
            val work = 1L + 16L * condition.lower.size + model.rows.size.toLong() *
                (2L + model.columns + model.rows.size)
            val bytes = 1280L + 192L * condition.lower.size + 32L * (model.columns + model.rows.size)
            if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) return null
            budget.observe(preparation = work)
            var bits = 0L
            for (id in 0 until model.columns) {
                when (center.exactIntValue(id)) {
                    BIG_ONE -> bits = bits or (1L shl id)
                    BigFraction.ZERO.num -> Unit
                    else -> return null
                }
            }
            val pins = linkedMapOf<SourceCoordinate, BigFraction>()
            // The projection has only unconditional premises, so exact pin membership narrows the checked offer.
            for ((id, value) in condition.lower) {
                if (id !in 0 until model.columns || value != BigFraction.ofLong((bits ushr id) and 1L)) return null
                pins[integer(id)] = value
            }
            val movable = (0 until model.columns).filter { it !in condition.lower }.toIntArray()
            val origin = model.residuals(bits)
            if (movable.isEmpty() || origin.maxOf(::abs) != threshold || stop()) return null
            val order = model.rows.indices.sortedByDescending { abs(origin[it]) }
            val bounds = source.scope.condition.copy(lower = pins, upper = pins)
            val scoped = source.atScope(source.scope.copy(condition = bounds))
            return ReceivingSearch(model, scoped, bits, cutoff, threshold, movable, origin, order, budget)
        }

        fun hasRequiredShape(source: SourceProofContext, center: Sample): Boolean =
            hasRequiredShape(source, center.numIntVars, center.numRealVars, center.numBoolVars)

        fun hasRequiredShape(source: SourceProofContext, columns: Int, reals: Int, bools: Int): Boolean {
            if (columns !in 2..62 || reals !in 4..96 || reals % 2 != 0 || bools != 0 ||
                source.scope.condition.coordinateRestrictionCount != 0L ||
                source.scope.condition.integerRowStorageEntries != 0L || !source.objectiveConstant.isZero ||
                source.scope.objective?.sense != ObjectiveSense.MINIMIZE || !source.affineObjectiveAvailable
            ) return false
            // Binary bounds, nonnegativity, shared upper bounds, paired mixed rows and the objective bridge.
            return source.premiseCount == 2 * columns + 3 * reals - 3
        }

        private fun whole(value: BigFraction): Long? {
            if (value.den != BIG_ONE || !value.num.fitsLong()) return null
            return value.num.toLongExact().takeIf { it in -1_000_000_000L..1_000_000_000L }
        }

        private fun opposite(first: SourceInequality, second: SourceInequality): Boolean =
            first.rhs == second.rhs.negated() && first.supportSize == second.supportSize &&
                first.coefficients.all { (id, value) -> second.coefficient(id) == value.negated() }

        private fun projectionFor(source: SourceProofContext, center: Sample, budget: SourceLpBudget,
            stop: ExecutionControl, projection: JointMixedResidual?): JointMixedResidual? {
            if (projection == null) {
                return prepare(source, center.numIntVars, center.numRealVars, center.numBoolVars, budget, stop)
            }
            return projection.takeIf {
                it.source === source && it.columns == center.numIntVars && it.reals == center.numRealVars &&
                    center.numBoolVars == 0
            }
        }

        fun prepare(source: SourceProofContext, columns: Int, reals: Int, bools: Int,
            budget: SourceLpBudget, stop: ExecutionControl): JointMixedResidual? {
            val funding = checkNotNull(budget.funding)
            if (columns !in 2..62 || reals !in 4..96 || bools != 0 || source.premiseCount > 4096 ||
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
            if (bridges.size != 2 || !opposite(bridge, bridges[1]) || bridge.supportSize != 2 || !bridge.rhs.isZero) {
                return null
            }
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
                val forward = first == BigFraction.ONE && second == BigFraction.MINUS_ONE
                val backward = second == BigFraction.ONE && first == BigFraction.MINUS_ONE
                if ((!forward && !backward) || !used.add(ids.first) || !used.add(ids.second)) return null
                val (positive, negative) = if (first == BigFraction.ONE) ids else ids.second to ids.first
                val rhs = whole(row.rhs) ?: return null
                val weights = LongArray(columns) { index ->
                    whole(row.coefficient(integer(index)) ?: BigFraction.ZERO) ?: return null
                }
                Residual(positive, negative, rhs, weights)
            }
            if (used != capped || used + cap.id != nonnegative || used.size + 2 != reals) return null
            return JointMixedResidual(columns, reals, cap.id, objective.id, residuals, source)
        }

        fun improve(source: SourceProofContext, condition: ExactNeighborhoodCondition, center: Sample,
            cutoff: BigFraction, budget: SourceLpBudget, cancellation: ExecutionControl,
            projection: JointMixedResidual? = null,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): Result {
            val cutoffLong = whole(cutoff) ?: return Result("CutoffDeclined")
            val funding = checkNotNull(budget.funding)
            val stop = if (projection != null) BoundedIncumbentCheck(budget, cancellation, pollWork = false)
            else object : ExecutionControl() {
                override fun isCancelled() = cancellation() || funding.paused
                override fun deadline() = cancellation.deadline()
                override val accounting = WorkMeter { units -> budget.observe(boundCertification = units) }
            }
            if (condition.bools.isNotEmpty() || condition.lower != condition.upper) return Result("PinsDeclined")
            val model = projectionFor(source, center, budget, stop, projection)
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
            fun check(first: Int, second: Int?, estimate: Long): Result {
                val work = 1L + model.rows.size.toLong() * (2L + columns) + model.reals
                val bytes = 256L + 64L * (columns + model.reals)
                if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) {
                    return Result("Stopped", visited)
                }
                budget.observe(preparation = work)
                val flip = (1L shl first) or if (second == null) 0L else (1L shl second)
                val (sample, value) = model.witness(bits xor flip)
                val pins = source.scope.condition.copy(
                    lower = condition.lower.mapKeys { integer(it.key) },
                    upper = condition.upper.mapKeys { integer(it.key) },
                )
                val scoped = source.atScope(source.scope.copy(condition = pins))
                val proof = SourceEvidence(scoped.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
                try {
                    if (value != BigFraction.ofLong(estimate) || value >= cutoff ||
                        SourceEvidenceVerifier(scoped.withLinearAuthority()).verify(proof, stop) !=
                        SourceEvidenceCheck.Checked || !originalCheck(sample, value, stop)) {
                        return Result(if (stop()) "Stopped" else "CheckDeclined", visited)
                    }
                } catch (_: IncumbentCheckExhausted) {
                    return Result("Stopped", visited)
                }
                if (projection != null && stop()) return Result("Stopped", visited)
                return Result("Checked", visited, sample, value)
            }
            for (id in free) {
                val value = score(id, null)
                if (value == Long.MAX_VALUE) return Result("Stopped", visited)
                if (value < cutoffLong) return check(id, null, value)
            }
            for ((i, first) in free.withIndex()) {
                for (j in i + 1 until free.size) {
                    val second = free[j]
                    val value = score(first, second)
                    if (value == Long.MAX_VALUE) return Result("Stopped", visited)
                    if (value < cutoffLong) return check(first, second, value)
                }
            }
            return Result("Closed", visited)
        }
    }
}
