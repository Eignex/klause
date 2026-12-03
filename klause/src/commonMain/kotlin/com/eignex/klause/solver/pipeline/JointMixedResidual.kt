package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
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
import com.eignex.klause.solver.evidence.SourceObjective
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceScope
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

    private fun optimizeProjection(
        origin: SourceScope, center: Long, movable: List<Int>, cutoff: Long, operationLimit: Int,
        funding: SourceLpFunding, stop: ExecutionControl, seed: Pair<Long, Long>?, deliverSeed: Boolean,
        onPoint: (Long, Long) -> Unit,
    ): LinearInvocationResult? {
        val entries = 2L * rows.size * (movable.size + 1L) + 2L * movable.size + 2L
        val construction = 64L + 16L * entries
        if (stop() || funding.availableWork <= construction || !funding.reserveAllocation(512L + 144L * entries)) {
            return null
        }
        funding.charge(construction)
        val cap = real(0)
        val coordinates = movable.indices.map(::integer)
        val positive = BigFraction.ONE
        val negative = BigFraction.MINUS_ONE
        val zero = BigFraction.ZERO
        val upper = BigFraction.ofLong(cutoff - 1L)
        val premises = linkedMapOf<String, SourcePremise>()
        fun add(id: String, terms: Map<SourceCoordinate, BigFraction>, rhs: BigFraction) {
            premises[id] = SourcePremise(SourceInequality(terms, rhs))
        }
        for ((i, coordinate) in coordinates.withIndex()) {
            add("binary/$i/lower", mapOf(coordinate to negative), zero)
            add("binary/$i/upper", mapOf(coordinate to positive), positive)
        }
        add("cap/lower", mapOf(cap to negative), zero)
        add("cap/upper", mapOf(cap to positive), upper)
        val fixedCenter = movable.fold(center) { mask, id -> mask and (1L shl id).inv() }
        val rhs = residuals(fixedCenter)
        for ((index, row) in rows.withIndex()) {
            if (stop()) return null
            val terms = linkedMapOf(cap to negative)
            val opposite = linkedMapOf(cap to negative)
            for ((i, id) in movable.withIndex()) {
                val value = row.weights[id]
                if (value == 0L) continue
                terms[coordinates[i]] = BigFraction.ofLong(value)
                opposite[coordinates[i]] = BigFraction.ofLong(-value)
            }
            add("residual/$index/upper", terms, BigFraction.ofLong(rhs[index]))
            add("residual/$index/lower", opposite, BigFraction.ofLong(-rhs[index]))
        }
        val revision = origin.revision.copy(identity = "${origin.revision.identity}/mixed-projection")
        val scope = SourceScope(revision, objective = SourceObjective("residual-cap", ObjectiveSense.MINIMIZE))
        val reduced = SourceProofContext(scope, (coordinates + cap).toSet(), premises, mapOf(cap to positive))
        val limits = TheoryParams(cancellation = stop, sourceLpOperations = operationLimit)
        val offered = seed?.let { (bits, score) ->
            if (stop() || funding.availableWork <= 64L + movable.size ||
                !funding.reserveAllocation(512L + 16L * movable.size)
            ) return null
            funding.charge(64L + movable.size)
            Sample(BooleanArray(0), LongArray(movable.size) { i -> (bits ushr movable[i]) and 1L },
                doubleArrayOf(score.toDouble()), exactReals = listOf(BigFraction.ofLong(score)))
        }.takeIf { deliverSeed }
        return LinearAuthorityInvocation(reduced, limits, external = { offered }, funding = funding,
            boundOrdered = true, guidance = true, guideIncumbent = true, observeExternalIncumbents = true,
            useSourceGap = false).use { invocation ->
            invocation.run { point, _ ->
                if (stop() || point === offered) return@run
                var bits = fixedCenter
                for ((i, id) in movable.withIndex()) {
                    if (point.exactIntValue(i) == BIG_ONE) bits = bits or (1L shl id)
                }
                val cost = 1L + rows.size.toLong() * (columns + 2L)
                if (funding.availableWork <= cost) return@run
                funding.charge(cost)
                onPoint(bits xor center, residuals(bits).maxOf(::abs))
            }
        }
    }

    private fun searchFrontier(
        center: Long,
        movable: List<Int>,
        funding: SourceLpFunding,
        stop: ExecutionControl,
        layers: Int = 4,
        report: (depth: Int, scored: Int, score: Long?, complete: Boolean) -> Unit,
        verifyBest: (Long, Long) -> Boolean,
    ): String {
        val width = 24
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

        fun compare(source: SourceProofContext, center: Sample, pins: IntArray, cutoff: BigFraction,
            work: Long, allocation: Long, operations: Int, wallNs: Long, ranked: Boolean,
            chainWider: Boolean?, frontierPasses: Int,
            originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean,
            projected: Boolean = false, seedDelivery: Boolean? = null): JointRankedReplay {
            val elapsed = TimeSource.Monotonic.markNow()
            val wall = ExecutionControl.after(wallNs.nanoseconds)
            val funding = SourceLpFunding(work, allocation)
            funding.grant(work)
            val stop = object : ExecutionControl() {
                override fun isCancelled() = wall() || funding.exhausted
                override fun deadline() = wall.deadline()
                override val accounting = WorkMeter { units -> funding.charge(units) }
            }
            val poses = linkedMapOf<String, String>()
            val model = prepare(source, center, funding, stop)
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
            val verifier = SourceEvidenceVerifier(scoped.withLinearAuthority())
            fun verifies(sample: Sample, objective: BigFraction) =
                verifier.verify(SourceEvidence(scoped.scope, SourceClaim.Witness(sample),
                    SourceDerivation.SourceWitness), stop) == SourceEvidenceCheck.Checked &&
                    originalCheck(sample, objective, stop)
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
            var proposalsWork = 0L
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
            var lpOperations = 0L
            var projectionSeed: Pair<Long, Long>? = null
            var projectionSeedWork = 0L
            var projectionImports = 0L
            val passes = linkedMapOf<String, String>()
            if (checkedCenter && model != null) {
                val movable = (0 until columns).filter { pinBits and (1L shl it) == 0L }
                var origin = LongArray(0)
                val flip = IntArray(4)
                var target = cutoff
                fun check(mask: Long, estimate: Long): Boolean {
                    val before = funding.spent
                    val beforeBytes = funding.allocated
                    val price = 1L + model.rows.size.toLong() * (2L + columns) + model.reals
                    val bytes = 256L + 64L * (columns + model.reals)
                    if (stop() || funding.availableWork <= price || !funding.reserveAllocation(bytes)) return false
                    funding.charge(price)
                    val (sample, value) = model.witness(bits xor mask)
                    check(value == BigFraction.ofLong(estimate))
                    val accepted = value < target && verifies(sample, value)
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
                fun enumerate(start: Int, depth: Int, radius: Int, mask: Long): Boolean {
                    if (stop() || (!ranked && witness != null)) return false
                    if (depth < radius) {
                        for (i in start..(movable.size - radius + depth)) {
                            flip[depth] = movable[i]
                            if (!enumerate(i + 1, depth + 1, radius, mask or (1L shl movable[i]))) return false
                        }
                        return true
                    }
                    val cost = 1L + model.rows.size.toLong() * (2L + 2L * radius)
                    if (funding.availableWork <= cost) return false
                    funding.charge(cost)
                    proposalsWork += cost
                    visited++
                    var value = 0L
                    for ((i, row) in model.rows.withIndex()) {
                        var residual = origin[i]
                        for (position in 0 until radius) {
                            val id = flip[position]
                            if (bits and (1L shl id) != 0L) residual += row.weights[id] else residual -= row.weights[id]
                        }
                        value = maxOf(value, abs(residual))
                    }
                    if (value < best) {
                        best = value
                        bestFlip = mask
                    }
                    if (!ranked && value < cutoffLong) check(mask, value)
                    return ranked || witness == null
                }
                if (projected) {
                    if (seedDelivery != null) {
                        val before = funding.spent
                        model.searchFrontier(bits, movable, funding, stop, layers = 1, report = { _, count, _, _ ->
                            visited += count
                        }) { mask, score ->
                            if (score >= cutoffLong || !check(mask, score)) false
                            else {
                                projectionSeed = (bits xor mask) to score
                                target = requireNotNull(checkedValue)
                                best = score
                                true
                            }
                        }
                        projectionSeedWork = funding.spent - before - recourseWork
                    }
                    val before = funding.spent
                    val recourseBefore = recourseWork
                    val result = model.optimizeProjection(scoped.scope, bits, movable, cutoffLong, operations,
                        funding, stop, projectionSeed, seedDelivery == true) { mask, estimate ->
                        visited++
                        if (estimate < requireNotNull(whole(target)) && check(mask, estimate)) {
                            target = requireNotNull(checkedValue)
                            best = estimate
                        }
                    }
                    chainStop = result?.reason?.toString() ?: "projection-unavailable"
                    lpOperations = result?.stats?.smt?.sourceLp?.operations ?: 0L
                    projectionImports = result?.stats?.smt?.completeSearchStages
                        ?.get("numericalImportedIncumbents") ?: 0L
                    proposalsWork = funding.spent - before - (recourseWork - recourseBefore)
                } else if (frontierPasses > 0) {
                    require(frontierPasses <= 2)
                    val before = funding.spent
                    for (pass in 0 until frontierPasses) {
                        var nextCenter = bits
                        val stage = if (pass == 0) "frontier" else "frontier-recenter"
                        chainStop = model.searchFrontier(bits, movable, funding, stop, report = { depth, count, score, finished ->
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
                    origin = model.residuals(bits)
                    complete = (1..4).all { enumerate(0, 0, it, 0L) }
                    if (ranked && bestFlip != 0L && best < cutoffLong) check(bestFlip, best)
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
                "operationLimit" to operations.toString(), "wallLimitNs" to wallNs.toString(),
                "lpOperations" to lpOperations.toString(),
                "projectionWork" to projectionWork.toString(), "centerCheckWork" to centerWork.toString(),
                "proposalWork" to proposalsWork.toString(), "recourseWork" to recourseWork.toString(),
                "recourseAllocation" to recourseBytes.toString(), "totalWork" to funding.spent.toString(),
                "totalAllocation" to funding.allocated.toString(), "visited" to visited.toString(),
                "exhaustiveRadiusFour" to complete.toString(), "wallExpired" to wall().toString(),
                "bestScore" to (best.takeIf { visited > 0 }?.toString() ?: "none"),
                "checkedObjective" to (checkedValue?.toString() ?: "none"),
                "chainSteps" to chainSteps.toString(), "chainWidePasses" to widePasses.toString(),
                "chainCenterWork" to chainSetupWork.toString(), "chainStop" to chainStop,
                "frontierWork" to frontierWork.toString(),
                "completedFrontiers" to completedFrontiers.toString(),
                "projectionSeed" to (projectionSeed?.second?.toString() ?: "none"),
                "projectionSeedWork" to projectionSeedWork.toString(),
                "projectionImports" to projectionImports.toString(),
                "elapsedNs" to elapsed.elapsedNow().inWholeNanoseconds.toString(),
            ) + passes.mapKeys { (key, _) -> "chainPass/$key" }, poses, witness)
        }
    }
}
