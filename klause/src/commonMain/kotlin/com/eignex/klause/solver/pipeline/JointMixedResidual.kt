package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.lp.optimization.withRationalWitnessAuthority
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
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.time.Duration.Companion.nanoseconds
import kotlin.time.TimeSource

internal class JointMixedResidual private constructor(
    private val columns: Int,
    private val reals: Int,
    private val cap: Int,
    private val objective: Int,
    private val rows: List<Residual>,
) {
    private class Residual(val positive: Int, val negative: Int, val rhs: Long, val weights: LongArray)
    private class CheckedResidualPoint(override val context: SourceProofContext, override val sample: Sample) :
        CheckedAffinePoint

    private class ResidualCursor(private val movable: List<Int>) {
        private val positions = IntArray(4)
        var radius = 1
            private set
        val exhausted get() = radius > minOf(4, movable.size)

        fun reset() {
            radius = 1
            positions[0] = 0
        }

        fun mask(flips: IntArray): Long {
            var mask = 0L
            for (i in 0 until radius) {
                val id = movable[positions[i]]
                flips[i] = id
                mask = mask or (1L shl id)
            }
            return mask
        }

        fun advance() {
            for (i in radius - 1 downTo 0) {
                if (positions[i] < movable.size - radius + i) {
                    positions[i]++
                    for (j in i + 1 until radius) positions[j] = positions[j - 1] + 1
                    return
                }
            }
            radius++
            if (!exhausted) for (i in 0 until radius) positions[i] = i
        }
    }

    private class RowSuffixBound(row: Residual, center: Long, movable: List<Int>) {
        val delta = LongArray(movable.size) { i ->
            val id = movable[i]
            if (center and (1L shl id) == 0L) -row.weights[id] else row.weights[id]
        }
        private val minimum = LongArray((movable.size + 1) * 5)
        private val maximum = LongArray(minimum.size)

        init {
            for (position in delta.indices.reversed()) {
                val suffix = delta.size - position
                for (flips in 1..minOf(4, suffix)) {
                    val slot = position * 5 + flips
                    val remaining = slot + 5
                    val takeMinimum = delta[position] + minimum[remaining - 1]
                    val takeMaximum = delta[position] + maximum[remaining - 1]
                    minimum[slot] = if (flips == suffix) takeMinimum else minOf(takeMinimum, minimum[remaining])
                    maximum[slot] = if (flips == suffix) takeMaximum else maxOf(takeMaximum, maximum[remaining])
                }
            }
        }

        fun allows(start: Int, flips: Int, value: Long, cutoff: Long): Boolean {
            val slot = start * 5 + flips
            return value + minimum[slot] < cutoff && value + maximum[slot] > -cutoff
        }
    }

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

    private fun integralWorkingWitness(sample: Sample, scope: SourceProofContext, value: BigFraction,
        cutoff: BigFraction, funding: SourceLpFunding, stop: ExecutionControl, reuseInherited: Boolean): Boolean {
        val exact = sample.exactReals ?: return false
        val condition = scope.scope.condition
        if (sample.numBoolVars != 0 || sample.numIntVars != columns || exact.size != reals ||
            sample.algebraicReals != null || sample.symbolicReals != null || condition.bools.isNotEmpty() ||
            condition.integerRowStorageEntries != 0L || condition.lower != condition.upper) return false
        val setup = 1L + 8L * (columns + reals + condition.lower.size)
        val bytes = 32L + 8L * reals + if (reuseInherited) 64L else 0L
        if (stop() || funding.availableWork <= setup || !funding.reserveAllocation(bytes)) return false
        funding.charge(setup)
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
            if (stop() || funding.availableWork <= rowCost) return false
            funding.charge(rowCost)
            var activity = values[row.positive] - values[row.negative]
            var active = bits
            while (active != 0L) {
                activity += row.weights[active.countTrailingZeroBits()]
                active = active and (active - 1L)
            }
            if (activity != row.rhs) return false
        }
        if (stop()) return false
        val checked = if (reuseInherited) checkInheritedWitness(CheckedResidualPoint(scope, sample), stop)
        else scope.semanticsChecker?.witness(sample, scope.scope, stop) ?: SourceEvidenceCheck.Checked
        return checked == SourceEvidenceCheck.Checked && !stop()
    }

    private fun searchFrontier(
        center: Long,
        movable: List<Int>,
        funding: SourceLpFunding,
        stop: ExecutionControl,
        report: (depth: Int, scored: Int, score: Long?, complete: Boolean) -> Unit,
        verifyBest: (Long, Long) -> Boolean,
    ): String {
        val width = 24
        val layers = 4
        val possible = movable.size * (movable.size + 1L) / 2L
        val setup = 1L + rows.size.toLong() * (columns + 2L)
        if (stop() || funding.availableWork <= setup ||
            !funding.reserveAllocation(256L + 16L * width + 8L * rows.size)) return "frontier-setup-stopped"
        funding.charge(setup)
        val residual = residuals(center)
        var parents = longArrayOf(0L)
        for (depth in 1..layers) {
            val candidates = parents.size * possible
            if (stop() || !funding.reserveAllocation(512L + 16L * width + 40L * candidates)) {
                return "frontier-layer-stopped"
            }
            val seen = LongHashSet(candidates.toInt())
            val masks = LongArray(width)
            val scores = LongArray(width)
            var size = 0
            var scored = 0
            fun insert(mask: Long): Boolean {
                if (stop() || funding.availableWork <= 2L) return false
                funding.charge(2L)
                if (!seen.add(mask)) return true
                val work = 1L + rows.size.toLong() * (2L + 2L * mask.countOneBits())
                if (funding.availableWork <= work) return false
                funding.charge(work)
                scored++
                var score = 0L
                for ((i, row) in rows.withIndex()) {
                    var value = residual[i]
                    var changed = mask
                    while (changed != 0L) {
                        val id = changed.countTrailingZeroBits()
                        val bit = 1L shl id
                        value += if (center and bit == 0L) -row.weights[id] else row.weights[id]
                        changed = changed xor bit
                    }
                    score = maxOf(score, abs(value))
                }
                if (funding.availableWork <= width) return false
                funding.charge(width.toLong())
                var slot = size
                while (slot > 0 && (scores[slot - 1] > score ||
                        (scores[slot - 1] == score && masks[slot - 1] > mask))) slot--
                if (slot < width) {
                    val end = minOf(size, width - 1)
                    for (i in end downTo slot + 1) {
                        masks[i] = masks[i - 1]
                        scores[i] = scores[i - 1]
                    }
                    masks[slot] = mask
                    scores[slot] = score
                    size = minOf(width, size + 1)
                }
                return true
            }
            var complete = true
            expand@ for (parent in parents) {
                for ((position, first) in movable.withIndex()) {
                    val one = 1L shl first
                    if (parent and one != 0L) continue
                    if (!insert(parent or one)) {
                        complete = false
                        break@expand
                    }
                    for (j in position + 1 until movable.size) {
                        val two = 1L shl movable[j]
                        if (parent and two == 0L && !insert(parent or one or two)) {
                            complete = false
                            break@expand
                        }
                    }
                }
            }
            report(depth, scored, scores.firstOrNull()?.takeIf { size > 0 }, complete)
            if (!complete) return "frontier-ranking-stopped"
            if (size == 0) return "frontier-empty"
            if (!verifyBest(masks[0], scores[0])) return "frontier-recourse-unavailable"
            parents = masks.copyOf(size)
        }
        return "frontier-depth"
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
            funding: SourceLpFunding, stop: ExecutionControl): JointMixedResidual? {
            val columns = center.numIntVars
            val reals = center.numRealVars
            if (columns !in 2..62 || reals !in 4..96 || center.numBoolVars != 0 || source.premiseCount > 4096 ||
                source.scope.condition.coordinateRestrictionCount != 0L ||
                source.scope.condition.integerRowStorageEntries != 0L || !source.objectiveConstant.isZero ||
                source.scope.objective?.sense != ObjectiveSense.MINIMIZE) return null
            val work = 1L + source.premiseCount.toLong() * (16L + 8L * columns)
            val bytes = 4096L + source.premiseCount * 128L + 16L * reals * columns
            if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) return null
            funding.charge(work)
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

        fun compareCandidate(source: SourceProofContext, center: Sample, archived: Sample, pins: IntArray,
            cutoff: BigFraction, target: BigFraction, work: Long, allocation: Long, operations: Int,
            wallNs: Long, receiverNs: Long, integral: Boolean, reuseInherited: Boolean,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): JointRankedReplay {
            val began = TimeSource.Monotonic.markNow()
            val wall = ExecutionControl.after(wallNs.nanoseconds)
            val funding = SourceLpFunding(work, allocation)
            funding.grant(work)
            var receiver: ExecutionControl? = null
            val stop = object : ExecutionControl() {
                override fun isCancelled() = wall() || receiver?.invoke() == true || funding.paused
                override fun deadline() = receiver?.deadline() ?: wall.deadline()
                override val accounting = WorkMeter { units -> funding.charge(units) }
            }
            val model = checkNotNull(prepare(source, center, funding, stop))
            val pinWork = 1L + 16L * pins.size
            check(funding.availableWork > pinWork && funding.reserveAllocation(1024L + pins.size * 192L))
            funding.charge(pinWork)
            val ordered = linkedMapOf<SourceCoordinate, BigFraction>()
            for (id in pins) {
                check(id in 0 until model.columns && center.exactIntValue(id) == BigFraction.ZERO.num)
                check(ordered.put(integer(id), BigFraction.ZERO) == null)
            }
            val condition = source.scope.condition.copy(lower = ordered, upper = ordered)
            val scoped = source.atScope(source.scope.copy(condition = condition))
            val verifier = SourceEvidenceVerifier(scoped.withRationalWitnessAuthority())
            fun rationalCheck(sample: Sample): Boolean = verifier.verify(
                SourceEvidence(scoped.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness), stop,
            ) == SourceEvidenceCheck.Checked
            check(rationalCheck(center) && originalCheck(center, cutoff, stop) && !stop())

            val recourseWork = 1L + model.rows.size.toLong() * (2L + model.columns) + model.reals
            val recourseBytes = 256L + 64L * (model.columns + model.reals)
            check(funding.availableWork > recourseWork && funding.reserveAllocation(recourseBytes))
            funding.charge(recourseWork)
            check(archived.numBoolVars == 0 && archived.numIntVars == model.columns)
            var bits = 0L
            for (id in 0 until model.columns) when (archived.exactIntValue(id)) {
                BIG_ONE -> bits = bits or (1L shl id)
                BigFraction.ZERO.num -> Unit
                else -> error("nonbinary archived coordinate")
            }
            val (sample, value) = model.witness(bits)
            check(value == target && value < cutoff && sample.exactReals == archived.exactReals)

            val setupNs = began.elapsedNow().inWholeNanoseconds
            val beforeWork = funding.spent
            val beforeBytes = funding.allocated
            val start = TimeSource.Monotonic.markNow()
            val deadline = ExecutionControl.after(receiverNs.nanoseconds)
            receiver = deadline
            val working = if (integral) model.integralWorkingWitness(sample, scoped, value, cutoff, funding, stop,
                reuseInherited)
            else rationalCheck(sample) && !stop()
            val workingNs = start.elapsedNow().inWholeNanoseconds
            val workingWork = funding.spent - beforeWork
            val enteredOriginal = working && !stop()
            val accepted = enteredOriginal && originalCheck(sample, value, stop) && !stop()
            val stats = mapOf(
                "cutoff" to cutoff.toString(), "candidate" to value.toString(), "setupNs" to setupNs.toString(),
                "setupWork" to beforeWork.toString(), "setupBytes" to beforeBytes.toString(),
                "workLimit" to work.toString(), "allocationLimit" to allocation.toString(),
                "operationLimit" to operations.toString(), "outerWallNs" to wallNs.toString(),
                "workingChecked" to working.toString(), "workingNs" to workingNs.toString(),
                "workingWork" to workingWork.toString(),
                "originalEntered" to enteredOriginal.toString(), "originalChecked" to accepted.toString(),
                "originalWork" to (funding.spent - beforeWork - workingWork).toString(),
                "receiverNs" to receiverNs.toString(), "elapsedNs" to start.elapsedNow().inWholeNanoseconds.toString(),
                "work" to funding.spent.toString(), "bytes" to funding.allocated.toString(),
                "receiverExpired" to deadline().toString(),
            )
            return JointRankedReplay(stats, emptyMap(), sample.takeIf { accepted })
        }

        fun compare(source: SourceProofContext, center: Sample, pins: IntArray, cutoff: BigFraction,
            work: Long, allocation: Long, operations: Int, wallNs: Long, ranked: Boolean,
            chainWider: Boolean?, frontierPasses: Int, receiverNs: Long?, shortCircuit: Boolean, rationalRows: Boolean,
            suffixBounds: Boolean, windows: Int, keepCursor: Boolean,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): JointRankedReplay {
            val elapsed = TimeSource.Monotonic.markNow()
            val wall = ExecutionControl.after(wallNs.nanoseconds)
            var receiver: ExecutionControl? = null
            val funding = SourceLpFunding(work, allocation)
            funding.grant(work)
            val stop = object : ExecutionControl() {
                override fun isCancelled() = wall() || receiver?.invoke() == true || funding.exhausted
                override fun deadline() = receiver?.deadline() ?: wall.deadline()
                override val accounting = WorkMeter { units -> funding.charge(units) }
            }
            val poses = linkedMapOf<String, String>()
            val model = prepare(source, center, funding, stop)
            val projectionNs = elapsed.elapsedNow().inWholeNanoseconds
            val receiving = receiverNs?.let { TimeSource.Monotonic.markNow() }
            if (windows == 0) receiver = receiverNs?.let { ExecutionControl.after(it.nanoseconds) }
            val cutoffLong = requireNotNull(whole(cutoff))
            val projectionWork = funding.spent
            val columns = center.numIntVars
            var bits = 0L
            var pinBits = 0L
            for (id in 0 until minOf(columns, 62)) {
                val value = center.exactIntValue(id)
                require(value == BigFraction.ZERO.num || value == BIG_ONE)
                if (value == BIG_ONE) bits = bits or (1L shl id)
            }
            val orderedPins = linkedMapOf<SourceCoordinate, BigFraction>()
            for (id in pins) {
                require(id in 0 until columns && bits and (1L shl id) == 0L)
                pinBits = pinBits or (1L shl id)
                orderedPins[integer(id)] = BigFraction.ZERO
            }
            require(orderedPins.size == pins.size)
            val condition = source.scope.condition.copy(lower = orderedPins, upper = orderedPins)
            val scoped = source.atScope(source.scope.copy(condition = condition))
            val verifier = SourceEvidenceVerifier(
                if (rationalRows) scoped.withRationalWitnessAuthority() else scoped.withLinearAuthority())
            var originalAttempts = 0
            var originalAccepts = 0
            var originalWork = 0L
            fun verifies(sample: Sample, objective: BigFraction): Boolean {
                if (verifier.verify(SourceEvidence(scoped.scope, SourceClaim.Witness(sample),
                        SourceDerivation.SourceWitness), stop) != SourceEvidenceCheck.Checked) return false
                val before = funding.spent
                originalAttempts++
                val accepted = originalCheck(sample, objective, stop)
                originalWork += funding.spent - before
                if (accepted) originalAccepts++
                return accepted
            }
            val beforeCenter = funding.spent
            val pinWork = 1L + pins.size * 16L
            val checkedCenter = model != null && funding.availableWork > pinWork &&
                funding.reserveAllocation(1024L + pins.size * 192L) && run {
                    funding.charge(pinWork)
                    model.residuals(bits).maxOf(::abs) == cutoffLong && verifies(center, cutoff)
                }
            val centerWork = funding.spent - beforeCenter
            var visited = 0
            var recourseWork = 0L
            var recourseBytes = 0L
            var recourseAttempts = 0
            var proposalsWork = 0L
            var scoredRows = 0L
            var scoreSetupWork = 0L
            var boundSetupWork = 0L
            var boundWork = 0L
            var prunedPrefixes = 0
            var witness: Sample? = null
            var checkedValue: BigFraction? = null
            var best = Long.MAX_VALUE
            var bestFlip = 0L
            var complete = false
            var chainSteps = 0
            var widePasses = 0
            var chainSetupWork = 0L
            var chainStop = "not-requested"
            var frontierWork = 0L
            var completedFrontiers = 0
            val passes = linkedMapOf<String, String>()
            if (checkedCenter && model != null) {
                val movable = (0 until columns).filter { pinBits and (1L shl it) == 0L }
                var origin = LongArray(0)
                var rowOrder = model.rows.indices.toList()
                val flip = IntArray(4)
                var target = cutoff
                fun check(mask: Long, estimate: Long): Boolean {
                    val before = funding.spent
                    val beforeBytes = funding.allocated
                    val price = 1L + model.rows.size.toLong() * (2L + columns) + model.reals
                    val bytes = 256L + 64L * (columns + model.reals)
                    if (stop() || funding.availableWork <= price || !funding.reserveAllocation(bytes)) return false
                    funding.charge(price)
                    recourseAttempts++
                    val (sample, value) = model.witness(bits xor mask)
                    check(value == BigFraction.ofLong(estimate))
                    val accepted = value < target && verifies(sample, value) && !stop()
                    recourseWork += funding.spent - before
                    recourseBytes += funding.allocated - beforeBytes
                    val ids = (0 until columns).filter { mask and (1L shl it) != 0L }
                    val key = ids.joinToString(",")
                    poses[if (chainWider == null && frontierPasses == 0) key else "$target/$key"] =
                        if (accepted) "original-checked:$value" else "unresolved:$value"
                    if (accepted) {
                        witness = sample
                        checkedValue = value
                    }
                    return accepted
                }
                fun score(radius: Int, mask: Long): Boolean {
                    val rowCost = 2L + 2L * radius
                    val cost = 1L + model.rows.size.toLong() * rowCost
                    if (funding.availableWork <= cost) return false
                    visited++
                    var value = 0L
                    var evaluated = 0L
                    for (i in rowOrder) {
                        val row = model.rows[i]
                        var residual = origin[i]
                        for (position in 0 until radius) {
                            val id = flip[position]
                            if (bits and (1L shl id) != 0L) residual += row.weights[id] else residual -= row.weights[id]
                        }
                        value = maxOf(value, abs(residual))
                        evaluated++
                        if (shortCircuit && value >= cutoffLong) break
                    }
                    val paid = 1L + evaluated * rowCost
                    funding.charge(paid)
                    proposalsWork += paid
                    scoredRows += evaluated
                    if (value < best) {
                        best = value
                        bestFlip = mask
                    }
                    if (windows == 0 && !ranked && value < cutoffLong) check(mask, value)
                    return ranked || witness == null
                }
                fun enumerate(start: Int, depth: Int, radius: Int, mask: Long): Boolean {
                    if (stop() || (!ranked && witness != null)) return false
                    if (depth == radius) return score(radius, mask)
                    for (i in start..(movable.size - radius + depth)) {
                        flip[depth] = movable[i]
                        if (!enumerate(i + 1, depth + 1, radius, mask or (1L shl movable[i]))) return false
                    }
                    return true
                }
                fun enumerateBounded(): Boolean {
                    val work = 1L + (movable.size + 1L) * 2L * 5L * 8L
                    val bytes = 128L + (movable.size + 1L) * 2L * 11L * 8L
                    if (stop() || funding.availableWork <= work || !funding.reserveAllocation(bytes)) return false
                    funding.charge(work)
                    boundSetupWork += work
                    val first = rowOrder.first()
                    val second = rowOrder.getOrElse(1) { first }
                    val left = RowSuffixBound(model.rows[first], bits, movable)
                    val right = RowSuffixBound(model.rows[second], bits, movable)
                    fun open(start: Int, depth: Int, radius: Int, mask: Long, a: Long, b: Long): Boolean {
                        if (stop() || witness != null || funding.availableWork <= 8L) return false
                        funding.charge(8L)
                        boundWork += 8L
                        val remaining = radius - depth
                        if (!left.allows(start, remaining, a, cutoffLong) ||
                            !right.allows(start, remaining, b, cutoffLong)) {
                            prunedPrefixes++
                            return true
                        }
                        if (remaining == 0) return score(radius, mask)
                        for (i in start..(movable.size - remaining)) {
                            flip[depth] = movable[i]
                            if (!open(i + 1, depth + 1, radius, mask or (1L shl movable[i]),
                                    a + left.delta[i], b + right.delta[i])) return false
                        }
                        return true
                    }
                    return (1..minOf(4, movable.size)).all { radius ->
                        open(0, 0, radius, 0L, origin[first], origin[second])
                    }
                }
                fun enumerateWindows(): Boolean {
                    val nanos = requireNotNull(receiverNs)
                    if (stop() || funding.availableWork <= 1L || !funding.reserveAllocation(160L)) return false
                    funding.charge(1L)
                    val cursor = ResidualCursor(movable)
                    for (window in 0 until windows) {
                        if (wall() || funding.availableWork <= 64L || witness != null) break
                        if (!keepCursor) {
                            cursor.reset()
                            best = Long.MAX_VALUE
                            bestFlip = 0L
                        }
                        val before = funding.spent
                        val beforePoses = visited
                        val mark = TimeSource.Monotonic.markNow()
                        receiver = ExecutionControl.after(nanos.nanoseconds)
                        funding.charge(8L)
                        while (!stop()) {
                            if (best < cutoffLong) {
                                if (check(bestFlip, best) || stop()) break
                                best = Long.MAX_VALUE
                                bestFlip = 0L
                            }
                            if (cursor.exhausted || funding.availableWork <= 64L) break
                            funding.charge(1L + 2L * cursor.radius)
                            if (!score(cursor.radius, cursor.mask(flip))) break
                            cursor.advance()
                        }
                        passes["receiver/$window"] = "${funding.spent - before}/${visited - beforePoses}/" +
                            "${best.takeIf { it < cutoffLong } ?: "none"}/${checkedValue ?: "none"}/" +
                            "${mark.elapsedNow().inWholeNanoseconds}/${requireNotNull(receiver).invoke()}"
                        if (cursor.exhausted && best >= cutoffLong) return true
                    }
                    return false
                }
                if (frontierPasses > 0) {
                    require(frontierPasses <= 2)
                    val before = funding.spent
                    for (pass in 0 until frontierPasses) {
                        var nextCenter = bits
                        val stage = if (pass == 0) "frontier" else "frontier-recenter"
                        chainStop = model.searchFrontier(bits, movable, funding, stop, { depth, count, score, finished ->
                            visited += count
                            passes["$stage/$depth"] = "$count/${score ?: "none"}/$finished"
                        }) { mask, score ->
                            if (score >= requireNotNull(whole(target))) true
                            else if (check(mask, score)) {
                                nextCenter = bits xor mask
                                target = requireNotNull(checkedValue)
                                best = score
                                chainSteps++
                                true
                            } else false
                        }
                        if (chainStop != "frontier-depth") break
                        completedFrontiers++
                        if (bits == nextCenter) break
                        bits = nextCenter
                    }
                    frontierWork = funding.spent - before - recourseWork
                } else if (chainWider == null) {
                    val setup = 1L + model.rows.size.toLong() * (2L + columns) +
                        if (shortCircuit) model.rows.size.toLong() * model.rows.size else 0L
                    if (receiverNs == null || (!stop() && funding.availableWork > setup &&
                            funding.reserveAllocation(64L + 32L * model.rows.size))) {
                        if (receiverNs != null) {
                            scoreSetupWork = setup
                            funding.charge(setup)
                        }
                        origin = model.residuals(bits)
                        if (shortCircuit) rowOrder = rowOrder.sortedByDescending { abs(origin[it]) }
                        complete = when {
                            windows > 0 -> enumerateWindows()
                            suffixBounds -> enumerateBounded()
                            else -> (1..4).all { enumerate(0, 0, it, 0L) }
                        }
                        if (ranked && bestFlip != 0L && best < cutoffLong) check(bestFlip, best)
                    }
                } else {
                    require(ranked)
                    chainStop = "step-limit"
                    while (chainSteps < 3) {
                        val setupWork = 1L + model.rows.size.toLong() * (2L + columns)
                        val setupBytes = 32L + 8L * model.rows.size
                        if (stop() || funding.availableWork <= setupWork || !funding.reserveAllocation(setupBytes)) {
                            chainStop = "center-preparation-stopped"
                            break
                        }
                        funding.charge(setupWork)
                        chainSetupWork += setupWork
                        origin = model.residuals(bits)
                        best = Long.MAX_VALUE
                        bestFlip = 0L
                        val stepCutoff = requireNotNull(whole(target))
                        fun rank(radii: IntRange): Boolean {
                            val before = visited
                            val finished = radii.all { enumerate(0, 0, it, 0L) }
                            passes["$chainSteps/$target/${radii.last}"] =
                                "${visited - before}/${best.takeIf { bestFlip != 0L } ?: "none"}/$finished"
                            return finished
                        }
                        if (!rank(1..2)) {
                            chainStop = "pair-ranking-stopped"
                            break
                        }
                        if (best >= stepCutoff && chainWider && chainSteps > 0 && widePasses == 0) {
                            widePasses++
                            if (!rank(3..4)) {
                                chainStop = "wider-ranking-stopped"
                                break
                            }
                        }
                        if (best >= stepCutoff || bestFlip == 0L) {
                            chainStop = "support-closed"
                            break
                        }
                        if (!check(bestFlip, best)) {
                            chainStop = "recourse-unavailable"
                            break
                        }
                        target = requireNotNull(checkedValue)
                        bits = bits xor bestFlip
                        chainSteps++
                    }
                }
            }
            return JointRankedReplay(mapOf(
                "projectionVerified" to (model != null).toString(), "checkedCenter" to checkedCenter.toString(),
                "mixedRows" to (model?.rows?.size ?: 0).toString(), "pins" to pins.size.toString(),
                "workLimit" to work.toString(), "allocationLimit" to allocation.toString(),
                "operationLimit" to operations.toString(), "wallLimitNs" to wallNs.toString(), "lpOperations" to "0",
                "projectionWork" to projectionWork.toString(), "centerCheckWork" to centerWork.toString(),
                "proposalWork" to proposalsWork.toString(), "recourseWork" to recourseWork.toString(),
                "recourseAttempts" to recourseAttempts.toString(), "scoredRows" to scoredRows.toString(),
                "originalAttempts" to originalAttempts.toString(), "originalAccepts" to originalAccepts.toString(),
                "originalWork" to originalWork.toString(),
                "scoreSetupWork" to scoreSetupWork.toString(),
                "boundSetupWork" to boundSetupWork.toString(), "boundWork" to boundWork.toString(),
                "prunedPrefixes" to prunedPrefixes.toString(),
                "projectionNs" to projectionNs.toString(), "receiverLimitNs" to (receiverNs?.toString() ?: "none"),
                "receiverWindows" to windows.toString(), "retainsCursor" to keepCursor.toString(),
                "receiverElapsedNs" to (receiving?.elapsedNow()?.inWholeNanoseconds?.toString() ?: "none"),
                "receiverExpired" to (receiver?.invoke() == true).toString(),
                "recourseAllocation" to recourseBytes.toString(), "totalWork" to funding.spent.toString(),
                "totalAllocation" to funding.allocated.toString(), "visited" to visited.toString(),
                "exhaustiveRadiusFour" to complete.toString(), "wallExpired" to wall().toString(),
                "bestScore" to (best.takeIf { visited > 0 }?.toString() ?: "none"),
                "checkedObjective" to (checkedValue?.toString() ?: "none"),
                "chainSteps" to chainSteps.toString(), "chainWidePasses" to widePasses.toString(),
                "chainCenterWork" to chainSetupWork.toString(), "chainStop" to chainStop,
                "frontierWork" to frontierWork.toString(),
                "completedFrontiers" to completedFrontiers.toString(),
                "elapsedNs" to elapsed.elapsedNow().inWholeNanoseconds.toString(),
            ) + passes.mapKeys { (key, _) -> "chainPass/$key" }, poses, witness)
        }
    }
}
