package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.basis.RationalBasisOrder
import com.eignex.klause.simplex.basis.isPermutation
import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
data class ExactBasisLimits(
    val factor: RationalBasisLimits = RationalBasisLimits(),
    val verification: ReconstructionLimits = ReconstructionLimits(
        maxWork = Long.MAX_VALUE,
        maxAllocation = Long.MAX_VALUE,
    ),
) {
    fun fundedFor(
        work: Long? = null,
        allocation: Long? = null,
    ): ExactBasisLimits {
        if (work == null && allocation == null) return this
        val workLimit = work?.coerceAtLeast(0L) ?: factor.work
        val allocationLimit = allocation?.coerceAtLeast(0L) ?: fundedAllocation(workLimit)
        return copy(
            factor = factor.copy(
                work = minOf(factor.work, workLimit),
                allocationBytes = minOf(factor.allocationBytes, allocationLimit),
            ),
            verification = verification.copy(
                maxWork = minOf(verification.maxWork, workLimit),
                maxAllocation = minOf(verification.maxAllocation, allocationLimit),
            ),
        )
    }
}

@InternalKlauseApi
enum class ExactBasisPhase {
    ASSEMBLY,
    ORDER_IDENTITY,
    ORDER_EXPORT,
    ORDER_VALIDATION,
    FACTOR,
    PRIMAL,
    DUAL,
    RAY,
    VERIFICATION,
    PROJECTION,
}

@InternalKlauseApi
enum class ExactBasisDecline {
    INVALID_INPUT,
    INVALID_BASIS,
    SINGULAR,
    DIMENSION,
    WORK,
    MEMORY,
    FILL,
    BITS,
    TIME,
    CANCELLED,
    CANDIDATE,
    PROJECTION,
}

@InternalKlauseApi
data class ExactBasisWork(val phase: ExactBasisPhase, val work: Long, val allocation: Long)

@InternalKlauseApi
enum class ExactBasisOrderDecline { UNSUPPORTED, UPDATED, STALE, INVALID }

@InternalKlauseApi
data class ExactBasisMetrics(
    val eligible: Boolean,
    val factoryCalls: Int,
    val builds: Int,
    val reuse: Int,
    val solves: Int,
    val restarts: Int,
    val verificationChecks: Int,
    val maxBits: Int,
    val peakFill: Int,
    val operations: List<ExactBasisWork>,
    val decline: ExactBasisDecline?,
    val phase: ExactBasisPhase,
    val orderOffers: Int = 0,
    val orderProposals: Int = 0,
    val orderAttempts: Int = 0,
    val orderFallbacks: Int = 0,
    val orderDecline: ExactBasisOrderDecline? = null,
) {
    val work: Long get() = operations.sumOf { it.work }
    val allocation: Long get() = operations.sumOf { it.allocation }
}

@InternalKlauseApi
class ExactBasisVerification(
    val witness: ExactLpWitness?,
    val bound: CertifiedLpBound?,
    val conflict: BigRationalConflict?,
    val conflictSupport: LpExactSupport?,
    val integerRay: LongArray?,
    val complementary: Boolean,
    val singularRank: Int?,
    val metrics: ExactBasisMetrics,
    val pointRejection: LpPointRejection? = null,
)

private class CachedExactBasis(
    val n: Int,
    val m: Int,
    val state: LpExactState?,
    val matrix: List<List<Pair<Int, BigFraction>>>,
    val headings: IntArray,
    val factors: LogicalBasisCore,
)

// A cache belongs to one numerical owner. Failed builds spend only their enclosing invocation budget.
@InternalKlauseApi
class ExactBasisCache(
    private val propose: ((ExactBasisAuthority) -> RationalBasisOrder?)? = null,
) : LpExactBasisAttachment {
    private var cached: CachedExactBasis? = null

    override fun clear() {
        cached = null
    }

    private fun proposedOrder(current: ExactBasisAuthority): RationalBasisOrder? {
        val previousPhase = current.meter.phase
        val order = readProposedOrder(current)
        current.meter.phase = previousPhase
        return order
    }

    private fun readProposedOrder(current: ExactBasisAuthority): RationalBasisOrder? {
        val provider = propose ?: return null
        val meter = current.meter
        meter.poll()
        meter.orderOffers++
        val proposed = provider(current)
        meter.poll()
        if (proposed == null) {
            if (meter.orderDecline == null) meter.orderDecline = ExactBasisOrderDecline.UNSUPPORTED
            return null
        }
        meter.phase = ExactBasisPhase.ORDER_VALIDATION
        val n = current.model.m
        if (proposed.rows.size != n || proposed.columns.size != n) {
            meter.orderDecline = ExactBasisOrderDecline.INVALID
            return null
        }
        meter.charge(6L * n, 256L + 18L * n)
        val rows = proposed.rows.copyOf()
        val columns = proposed.columns.copyOf()
        if (!rows.isPermutation(n) || !columns.isPermutation(n)) {
            meter.orderDecline = ExactBasisOrderDecline.INVALID
            return null
        }
        meter.orderProposals++
        return RationalBasisOrder(rows, columns)
    }

    fun find(current: ExactBasisAuthority): LogicalBasisCore? {
        val previous = cached ?: return null
        current.meter.charge(current.model.numVars.toLong() + current.matrix.sumOf { it.size.toLong() })
        val oldState = previous.state
        val state = current.model.exactState
        val sameState = if (oldState == null) state == null else state != null && oldState.sameMatrix(state)
        if (!sameState || previous.n != current.model.n || previous.m != current.model.m ||
            !previous.headings.contentEquals(current.headings) || previous.matrix != current.matrix
        ) {
            clear()
            return null
        }
        return previous.factors
    }

    private fun install(current: ExactBasisAuthority, completed: LogicalBasisCore) {
        current.meter.charge(bytes = 64L + current.headings.size * 4L)
        cached = CachedExactBasis(
            current.model.n,
            current.model.m,
            current.model.exactState,
            current.matrix,
            current.headings.copyOf(),
            completed,
        )
    }

    fun build(current: ExactBasisAuthority, primalOnly: Boolean = false): LogicalBasisCore {
        val completed = LogicalBasisCore.build(current, primalOnly) {
            if (primalOnly) null else proposedOrder(current)
        }
        if (!primalOnly) install(current, completed)
        return completed
    }
}

@InternalKlauseApi
val LpSolver.exactBasisCache: ExactBasisCache?
    get() = exactBasisAttachment { simplex ->
        ExactBasisCache(
            if (simplex.reuseRationalOrder) { authority -> proposedRationalOrder(simplex, authority) } else null,
        )
    } as ExactBasisCache?

@InternalKlauseApi
val RevisedSimplex.exactBasisCache: ExactBasisCache
    get() = requireNotNull((this as LpSolver).exactBasisCache)

private fun proposedRationalOrder(simplex: RevisedSimplex, authority: ExactBasisAuthority): RationalBasisOrder? {
    val meter = authority.meter
    val state = simplex.model.exactState
    val original = simplex.constructionState
    if (state == null || original == null) return null
    val m = simplex.m
    val n = simplex.n
    val numVars = simplex.numVars
    meter.phase = ExactBasisPhase.ORDER_IDENTITY
    val availabilityWork = if (m == 0) 0L else 1L
    meter.charge(availabilityWork)
    val current = simplex.basisLifecycle.current
    // Updated factors cannot offer LU pivots, independently of the requested identity.
    if (simplex.basisLifecycle.factorized && current != null && current.updateCount != 0) {
        meter.orderDecline = ExactBasisOrderDecline.UPDATED
        return null
    }
    meter.charge(2L * state.model.keySize + numVars + 8L * m - availabilityWork, 256L + 8L * numVars + 8L * m)
    if (authority.model.exactState !== state || !original.sameMatrix(state) ||
        !authority.headings.contentEquals(simplex.basicVar) || !simplex.basisLifecycle.factorized ||
        !simplex.trackedHeadingsConsistent()
    ) {
        meter.orderDecline = ExactBasisOrderDecline.STALE
        return null
    }
    if (current == null) return null
    // Reserve the owner's snapshot, all four copy getters, translation and validation scratch.
    meter.phase = ExactBasisPhase.ORDER_EXPORT
    meter.charge(16L * m + numVars, 768L + 48L * m + 4L * numVars)
    val order = current.ordering() ?: return null
    meter.poll()
    val sourceColumns = order.columns
    val units = order.unitRows
    val rows = order.rows
    val slots = order.slots
    if (sourceColumns.size != m || units.size != m || rows.size != m || slots.size != m) {
        meter.orderDecline = ExactBasisOrderDecline.INVALID
        return null
    }
    val positions = IntArray(numVars) { -1 }
    for (slot in authority.headings.indices) positions[authority.headings[slot]] = slot
    val translated = IntArray(m)
    for (slot in 0 until m) {
        val column = sourceColumns[slot]
        val unit = units[slot]
        if ((column !in 0 until numVars || unit != -1) && (column != -1 || unit !in 0 until m)) {
            meter.orderDecline = ExactBasisOrderDecline.INVALID
            return null
        }
        val heading = if (column >= 0) column else n + unit
        if (heading != simplex.basicVar[slot] || slots[slot] !in 0 until m) {
            meter.orderDecline = ExactBasisOrderDecline.STALE
            return null
        }
    }
    for (pivot in 0 until m) {
        val slot = slots[pivot]
        val heading = if (sourceColumns[slot] >= 0) sourceColumns[slot] else n + units[slot]
        translated[pivot] = positions[heading]
    }
    return RationalBasisOrder(rows, translated)
}

// This report contains no model, basis, policy or retained allowance. Eligibility is checked afresh before reuse.
private val dimensionDeclinedBasis = ExactBasisVerification(
    null,
    null,
    null,
    null,
    null,
    false,
    null,
    ExactBasisMetrics(
        false, 0, 0, 0, 0, 0, 0, 0, 0,
        object : AbstractList<ExactBasisWork>() {
            private val phases = ExactBasisPhase.entries.map {
                ExactBasisWork(it, if (it == ExactBasisPhase.ASSEMBLY) 1L else 0L, 0L)
            }
            override val size: Int get() = phases.size
            override fun get(index: Int): ExactBasisWork = phases[index]
        },
        ExactBasisDecline.DIMENSION, ExactBasisPhase.ASSEMBLY,
    ),
)

internal fun ExactBasisLimits.admitsDimensions(model: LpModel): Boolean =
    model.m <= factor.dimension && model.numVars.toLong() <= verification.maxCoordinates

@InternalKlauseApi
fun verifyExactBasis(
    model: LpModel,
    basis: Basis,
    rayRow: Int? = null,
    cache: ExactBasisCache = ExactBasisCache(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ExactBasisLimits = ExactBasisLimits(),
    observer: LpCertificationObserver? = null,
    primalOnly: Boolean = false,
): ExactBasisVerification {
    require(!primalOnly || rayRow == null)
    val meter = ExactBasisMeter(limits, cancellation)
    if (!limits.admitsDimensions(model)) {
        val declined = try {
            meter.charge()
            dimensionDeclinedBasis
        } catch (stop: ExactBasisStop) {
            ExactBasisVerification(null, null, null, null, null, false, null, meter.snapshot(stop.reason))
        }
        observeBasisVerification(declined, rayRow, observer)
        return declined
    }
    var witness: ExactLpWitness? = null
    var bound: CertifiedLpBound? = null
    var conflict: BigRationalConflict? = null
    var support: LpExactSupport? = null
    var integerRay: LongArray? = null
    var complementary = false
    var decline: ExactBasisDecline? = null
    try {
        val authority = ExactBasisAuthority(model, basis, meter, primalOnly = primalOnly && rayRow == null)
        if (rayRow != null && rayRow !in 0 until model.m) meter.stop(ExactBasisDecline.INVALID_BASIS)
        val cached = if (primalOnly) null else cache.find(authority)
        if (cached != null) meter.reuse++
        val factors = cached ?: cache.build(authority, primalOnly)
        if (rayRow == null) {
            val primal = if (authority.hasStrictNonbasicSeat) {
                null
            } else {
                meter.phase = ExactBasisPhase.ASSEMBLY
                val rhs = authority.primalRhs()
                meter.phase = ExactBasisPhase.PRIMAL
                val basics = factors.solve(authority, rhs, false, meter)
                val sourcePrimal = authority.sourcePrimal(basics)
                // Publish this complete independent witness before BTRAN can exhaust the remaining budget.
                val point = verifyBasisCandidates(model, authority, sourcePrimal, null, null, meter)
                witness = point.witness
                if (witness == null) meter.pointRejection = point.pointRejection
                point.metrics.decline?.takeUnless { !primalOnly && it == ReconstructionDecline.CANDIDATE }
                    ?.let { meter.stop(it) }
                sourcePrimal
            }
            if (!primalOnly) {
                meter.phase = ExactBasisPhase.DUAL
                val dual = factors.solve(authority, authority.costs, true, meter)
                val checked = verifyBasisCandidates(model, authority, primal, dual, null, meter)
                witness = checked.witness ?: witness
                bound = checked.bound
                complementary = checked.complementary
                checked.metrics.decline?.let { meter.stop(it) }
            }
        } else {
            meter.phase = ExactBasisPhase.RAY
            meter.charge(model.m.toLong(), model.m * 32L)
            val rhs = List(model.m) { if (it == rayRow) BigFraction.ONE else BigFraction.ZERO }
            val ray = factors.solve(authority, rhs, true, meter)
            val checked = verifyBasisCandidates(model, authority, null, null, ray, meter)
            conflict = checked.conflict
            support = checked.conflictSupport
            checked.metrics.decline?.let { meter.stop(it) }
            if (conflict != null) integerRay = projectBasisConflict(model.m, conflict, meter)
        }
        meter.poll()
    } catch (stop: ExactBasisStop) {
        decline = stop.reason
        if (decline == ExactBasisDecline.CANCELLED) {
            witness = null
            bound = null
            conflict = null
            support = null
            integerRay = null
            complementary = false
            meter.singularRank = null
            meter.pointRejection = null
        }
    }
    val result = ExactBasisVerification(
        witness,
        bound,
        conflict,
        support,
        integerRay,
        complementary,
        meter.singularRank,
        meter.snapshot(decline),
        pointRejection = meter.pointRejection.takeIf { witness == null && decline == ExactBasisDecline.CANDIDATE },
    )
    observeBasisVerification(result, rayRow, observer)
    return result
}

private fun observeBasisVerification(
    result: ExactBasisVerification,
    rayRow: Int?,
    observer: LpCertificationObserver?,
) {
    observer?.observeBasisVerification(result.metrics)
    observer?.observe(
        if (rayRow == null) LpCertifier.EXACT_BASIS else LpCertifier.EXACT_FARKAS,
        if (rayRow == null) result.witness != null else result.conflict != null,
        LpCertifierCost.Reported,
    )
    if (rayRow == null) observer?.observe(LpCertifier.RATIONAL, result.bound != null, LpCertifierCost.Reported)
}

private fun verifyBasisCandidates(
    model: LpModel,
    authority: ExactBasisAuthority,
    primal: List<BigFraction>?,
    dual: List<BigFraction>?,
    ray: List<BigFraction>?,
    meter: ExactBasisMeter,
): ReconstructedCertificate {
    meter.phase = ExactBasisPhase.VERIFICATION
    val result = verifyRationalCertificate(
        model,
        primal,
        dual,
        ray,
        meter.token,
        meter.verificationLimits(),
    )
    meter.record(result.metrics)
    return result
}

// The Long ray is a live integer-consumer projection; the rational conflict survives projection decline.
private fun projectBasisConflict(rows: Int, conflict: BigRationalConflict, meter: ExactBasisMeter): LongArray {
    meter.phase = ExactBasisPhase.PROJECTION
    var denominator = BIG_ONE
    for (value in conflict.multipliers) {
        meter.fraction(BigFraction.ofInteger(denominator))
        meter.fraction(value)
        val bits = denominator.magnitudeBitLength().toLong() + value.denominatorBitLength()
        meter.charge((bits + 63L) / 64L, 1024L + bits * 64L)
        denominator = denominator.lcm(value.den)
        meter.fraction(BigFraction.ofInteger(denominator))
    }
    meter.charge(rows.toLong(), rows * 16L)
    val result = LongArray(rows)
    val lower = bigIntOf(Long.MIN_VALUE)
    val upper = bigIntOf(Long.MAX_VALUE)
    for (i in conflict.rows.indices) {
        val value = conflict.multipliers[i]
        val bits = denominator.magnitudeBitLength().toLong() + value.numeratorBitLength()
        meter.charge((bits + 63L) / 64L, 1024L + bits * 64L)
        val scaled = -(denominator / value.den * value.num)
        meter.fraction(BigFraction.ofInteger(scaled))
        if (scaled < lower || scaled > upper) throw ExactBasisStop(ExactBasisDecline.PROJECTION)
        result[conflict.rows[i]] = scaled.toLongExact()
    }
    return result
}
