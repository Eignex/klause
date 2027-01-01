package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.basis.RationalBasisStats
import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ExactSimplexBound
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLong
import kotlin.jvm.JvmField

@InternalKlauseApi
data class ReconstructionLimits(
    val maxCoordinates: Int = Int.MAX_VALUE,
    val maxEntries: Int = Int.MAX_VALUE,
    val maxBits: Int = Int.MAX_VALUE,
    val maxWork: Long = Long.MAX_VALUE,
    val maxAllocation: Long = Long.MAX_VALUE,
    val maxAttempts: Int = Int.MAX_VALUE,
    // Threshold above which BasisDualReconstruction switches from full component solves to
    // partial open-direction repair.
    val maxBasisDimension: Int = 128,
    val maxBasisFill: Int = 16384,
) {
    init {
        require(maxCoordinates >= 0 && maxEntries >= 0 && maxBits >= 24)
        require(maxBasisDimension >= 0 && maxBasisFill >= 0)
        require(maxWork >= 0L && maxAllocation >= 0L && maxAttempts >= 0)
    }

    fun sizedFor(
        model: LpModel,
        work: Long? = null,
        allocation: Long? = null,
    ): ReconstructionLimits {
        val workLimit = work?.coerceAtLeast(0L) ?: maxWork
        val allocationLimit = allocation?.coerceAtLeast(0L)
            ?: if (work == null) maxAllocation else fundedAllocation(workLimit)
        return copy(
            maxCoordinates = model.numVars,
            maxEntries = model.reconstructionEntries(),
            maxWork = workLimit,
            maxAllocation = allocationLimit,
        )
    }
}

// Allocation that a work limit pays for, saturated for an unlimited one.
internal fun fundedAllocation(workLimit: Long): Long =
    if (workLimit >= Long.MAX_VALUE / RECONSTRUCTION_BYTES_PER_WORK) Long.MAX_VALUE
    else workLimit * RECONSTRUCTION_BYTES_PER_WORK

internal fun LpModel.reconstructionEntries(): Int {
    val nonzeros = exactState?.model?.layoutStorage?.totalNonzeros
        ?: (doubleView?.colVal?.size ?: csc.colVal.size).toLong()
    return (nonzeros + m).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
}

@InternalKlauseApi
fun solveCertificationWork(
    workLimit: Long,
    spentWork: Long,
    cancellation: ExecutionControl,
): Long? {
    val solveRemaining = if (workLimit > 0L) (workLimit - spentWork).coerceAtLeast(0L) else null
    val quotaRemaining = cancellation.admission?.quotaRemaining?.coerceAtLeast(0L)
    return when {
        solveRemaining == null -> quotaRemaining
        quotaRemaining == null -> solveRemaining
        else -> minOf(solveRemaining, quotaRemaining)
    }
}

@InternalKlauseApi
enum class ReconstructionDecline {
    INVALID_INPUT,
    NONFINITE,
    DIMENSION,
    BITS,
    WORK,
    ALLOCATION,
    CANCELLED,
    CANDIDATE,
}

@InternalKlauseApi
enum class LpPointRejection {
    STRICT_COLUMN_ENDPOINT,
    STRICT_LOGICAL_ENDPOINT,
    COLUMN_BOUND,
    LOGICAL_BOUND,
}

internal val LpPointRejection.isStrictEndpoint: Boolean
    get() = this == LpPointRejection.STRICT_COLUMN_ENDPOINT || this == LpPointRejection.STRICT_LOGICAL_ENDPOINT

@InternalKlauseApi
enum class ReconstructionPhase { INPUT, POINT, DUAL, RAY, SUPPORT, VIOLATION, VECTOR, BASIS, SCHEDULE }

@InternalKlauseApi
data class ReconstructionDualRejection(
    val column: Int, val upper: Boolean, val reduced: BigFraction, val basic: Boolean? = null,
)

@InternalKlauseApi
data class ReconstructionVectorRejection(val commonDenominator: BigInt, val limit: BigInt)

@InternalKlauseApi
data class ReconstructionEntryRejection(val row: Int, val value: BigFraction)

@InternalKlauseApi
data class ReconstructionBasisMetrics(
    val peeledRows: Int = 0,
    val peeledColumns: Int = 0,
    val coreRows: Int = 0,
    val components: Int = 0,
    val largestComponent: Int = 0,
    val solvedComponents: Int = 0,
    val factorWork: Long = 0L,
    val factorAllocation: Long = 0L,
    val openBasicColumns: Int = 0,
    val decline: String? = null,
    val restrictedComponents: Int = 0,
    val restrictedColumns: Int = 0,
    val largestRestrictedColumns: Int = 0,
)

@InternalKlauseApi
data class ReconstructionMetrics(
    val attempts: Int,
    val pointChecks: Int,
    val dualChecks: Int,
    val rayChecks: Int,
    val pointSuccesses: Int,
    val dualSuccesses: Int,
    val raySuccesses: Int,
    val vectorRestarts: Int,
    val work: Long,
    val allocation: Long,
    val maxBits: Int,
    val decline: ReconstructionDecline?,
    val phase: ReconstructionPhase,
    val dualRejection: ReconstructionDualRejection? = null,
    val vectorRejection: ReconstructionVectorRejection? = null,
    val entryRejection: ReconstructionEntryRejection? = null,
    val basisRepair: ReconstructionBasisMetrics? = null,
    val basisWork: Long = 0L,
    val basisDualRejection: ReconstructionDualRejection? = null,
)

@InternalKlauseApi
class ReconstructedCertificate(
    val witness: ExactLpWitness?,
    val bound: CertifiedLpBound?,
    val conflict: BigRationalConflict?,
    val conflictSupport: LpExactSupport?,
    val complementary: Boolean,
    val metrics: ReconstructionMetrics,
    val pointRejection: LpPointRejection? = null,
    val boundUsesBasis: Boolean = false,
)

internal class ReconstructionOverflow : RuntimeException()

@InternalKlauseApi
class ReconstructionStop(val reason: ReconstructionDecline) : RuntimeException()
internal class ReconstructionLayoutStop(val reason: LogicalBasisLayoutDecline) : RuntimeException()

@InternalKlauseApi
class ReconstructionMeter(
    val limits: ReconstructionLimits = ReconstructionLimits(),
    val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    var phase = ReconstructionPhase.INPUT
    var attempts = 0
    var pointChecks = 0
    var dualChecks = 0
    var rayChecks = 0
    var pointSuccesses = 0
    var dualSuccesses = 0
    var raySuccesses = 0
    var vectorRestarts = 0
    var dualRejection: ReconstructionDualRejection? = null
    var vectorRejection: ReconstructionVectorRejection? = null
    var entryRejection: ReconstructionEntryRejection? = null
    var basisRepair: ReconstructionBasisMetrics? = null
    var basisWork = 0L
    var basisDualRejection: ReconstructionDualRejection? = null
    val spentWork: Long get() = work

    @JvmField var work = 0L
    private var allocation = 0L
    var maxBits = 0
        private set

    @JvmField val workLimit = limits.maxWork

    @JvmField var admittedUntil = 0L

    @Suppress("NOTHING_TO_INLINE") // The admitted work total also schedules the cold stop path.
    inline fun step(units: Long = 1L) {
        if (units > admittedUntil - work) admit(units)
        work += units
    }

    @PublishedApi
    internal fun admit(units: Long) {
        poll()
        if (units > workLimit - work) throw ReconstructionStop(ReconstructionDecline.WORK)
        if (units > admittedUntil - work) admittedUntil =
            work + units
    }

    fun require(condition: Boolean, reason: ReconstructionDecline) {
        if (!condition) throw ReconstructionStop(reason)
    }

    fun poll() {
        if (cancellation()) throw ReconstructionStop(ReconstructionDecline.CANCELLED)
        admittedUntil = work + minOf(4096L, workLimit - work)
    }

    fun storage(bytes: Long) {
        step()
        if (bytes > limits.maxAllocation - allocation) throw ReconstructionStop(ReconstructionDecline.ALLOCATION)
        allocation += bytes
    }

    fun integer(value: BigInt): BigInt {
        integerBits(value)
        return value
    }

    fun integerBits(value: BigInt): Int = integerBits(value.magnitudeBitLength())

    fun integerBits(bits: Int): Int {
        step()
        maxBits = maxOf(maxBits, bits)
        if (bits > limits.maxBits) throw ReconstructionStop(ReconstructionDecline.BITS)
        if (shortensPollInterval(bits)) {
            admittedUntil -= bits.toLong() / Long.SIZE_BITS
        }
        storage(integerBytes(bits))
        return bits
    }

    private fun shortensPollInterval(bits: Int): Boolean = bits > 128

    private fun integerBytes(bits: Int): Long = 32L + (bits.toLong() + 7L) / 8L

    fun accountExportedInteger(value: Long) {
        integerBits(signedMagnitudeBits(value))
        integerBits(1)
    }

    fun fraction(value: BigFraction): BigFraction {
        if (value.isZero) chargeFraction(0, 1)
        else chargeFraction(value.numeratorBitLength(), value.denominatorBitLength())
        return value
    }

    private fun chargeFraction(numerator: Int, denominator: Int) {
        val bits = maxOf(numerator, denominator)
        val bytes = integerBytes(numerator) + integerBytes(denominator)
        // Each integer costs one width check and one storage charge. Keep their order at any stop boundary.
        if (admittedUntil - work >= 4L && !shortensPollInterval(bits) &&
            bits <= limits.maxBits && bytes <= limits.maxAllocation - allocation
        ) {
            work += 4L
            allocation += bytes
            maxBits = maxOf(maxBits, bits)
        } else {
            integerBits(numerator)
            integerBits(denominator)
        }
    }

    fun admitFixedBits(bits: Int) {
        maxBits = maxOf(maxBits, bits)
        if (bits > limits.maxBits) throw ReconstructionStop(ReconstructionDecline.BITS)
        storage(48L)
    }

    fun recordIntegralActivity(product: Long, activity: Long) {
        val bits = maxOf(signedMagnitudeBits(product), signedMagnitudeBits(activity))
        maxBits = maxOf(maxBits, bits)
    }

    private fun signedMagnitudeBits(value: Long): Int {
        val magnitude = if (value < 0L) 0uL - value.toULong() else value.toULong()
        return Long.SIZE_BITS - magnitude.countLeadingZeroBits()
    }

    fun snapshot(decline: ReconstructionDecline?) = ReconstructionMetrics(
        attempts, pointChecks, dualChecks, rayChecks, pointSuccesses, dualSuccesses, raySuccesses,
        vectorRestarts, work, allocation, maxBits, decline, phase, dualRejection, vectorRejection,
        entryRejection, basisRepair, basisWork, basisDualRejection,
    )

    fun basisLimits(): RationalBasisLimits = RationalBasisLimits(
        dimension = limits.maxBasisDimension,
        work = (limits.maxWork - work) / 2L,
        allocationBytes = (limits.maxAllocation - allocation) / 2L,
        fill = minOf(limits.maxEntries, limits.maxBasisFill),
        bits = limits.maxBits,
    )

    internal fun recordBasis(stats: RationalBasisStats) {
        // The nested grant already reserved this spend. Record it even if the stop predicate fired there.
        check(stats.work <= workLimit - work && stats.allocationBytes <= limits.maxAllocation - allocation)
        work += stats.work
        allocation += stats.allocationBytes
        maxBits = maxOf(maxBits, stats.maxBits)
    }
}

@InternalKlauseApi
class ReconstructionAuthority private constructor(
    private val state: LpExactState?,
    private val floating: LpModel?,
    val meter: ReconstructionMeter,
    private val includePremises: Boolean,
) {
    constructor(model: LpModel, meter: ReconstructionMeter, includePremises: Boolean = true) :
        this(model.exactState, model, meter, includePremises)
    constructor(state: LpExactState, meter: ReconstructionMeter) : this(state, null, meter, true)

    private val source = state?.model
    val n = source?.n ?: requireNotNull(floating).n
    val m = source?.m ?: requireNotNull(floating).m
    val size = source?.numVars ?: requireNotNull(floating).numVars
    val matrix: List<List<Pair<Int, BigFraction>>>
    val bounds: List<ExactLpBounds>
    val hasOpenStructuralBounds: Boolean
    val costs: List<BigFraction>
    val rhs: List<BigFraction>
    val constant: BigFraction
    val scale: BigFraction
    val external: BigFraction

    init {
        meter.step()
        if (n < 0 || m < 0 || n.toLong() + m > meter.limits.maxCoordinates) {
            throw ReconstructionStop(ReconstructionDecline.DIMENSION)
        }
        if (source != null && source.layoutStorage.totalNonzeros + m > meter.limits.maxEntries) {
            throw ReconstructionStop(ReconstructionDecline.DIMENSION)
        }
        meter.storage(size.toLong() * 96L)
        val captureSize = source?.keySize ?: requireNotNull(floating).let {
            (it.doubleView?.colVal?.size ?: it.csc.colVal.size).toLong() * 3L
        }
        meter.step(captureSize)
        meter.storage(captureSize * 8L)
        if (floating?.finiteExactInput() == false) throw ReconstructionStop(ReconstructionDecline.INVALID_INPUT)
        if (source == null) {
            val floatingEntries = (requireNotNull(floating).doubleView?.colVal?.size
                ?: floating.csc.colVal.size).toLong() + m
            if (floatingEntries > meter.limits.maxEntries) {
                throw ReconstructionStop(ReconstructionDecline.DIMENSION)
            }
        }
        var entries = 0
        matrix = rationalColumns(source, floating, retain = true, onColumn = { meter.step() }) { _, value ->
            if (++entries > meter.limits.maxEntries) throw ReconstructionStop(ReconstructionDecline.DIMENSION)
            meter.storage(32L)
            meter.fraction(value)
        }
        var openStructuralBounds = false
        bounds = List(size) { j ->
            (source?.effectiveBounds(j) ?: requireNotNull(floating).exactBounds(j)).also { b ->
                if (j < n && (b.lower == null || b.upper == null)) openStructuralBounds = true
                b.lower?.let { side ->
                    meter.fraction(side.number.value)
                    if (includePremises) chargePremises(side.premises)
                }
                b.upper?.let { side ->
                    meter.fraction(side.number.value)
                    if (includePremises) chargePremises(side.premises)
                }
            }
        }
        meter.storage(8L)
        hasOpenStructuralBounds = openStructuralBounds
        if (includePremises) for (i in 0 until m) {
            meter.step()
            chargePremises(source?.row(i)?.premises)
        }
        costs = List(size) {
            meter.fraction(source?.objective?.cost(it)?.value ?: requireNotNull(floating).exactCost(it))
        }
        rhs = List(m) { meter.fraction(source?.rhs(it)?.value ?: requireNotNull(floating).exactRhs(it)) }
        constant = meter.fraction(source?.objective?.constant?.value ?: requireNotNull(floating).exactConstant())
        scale = meter.fraction(source?.objective?.scale?.value ?: BigFraction.ONE)
        external = meter.fraction(source?.objective?.externalConstant?.value ?: BigFraction.ZERO)
    }

    fun witness(primal: List<BigFraction>, objective: BigFraction): ExactLpWitness =
        ExactLpWitness(primal, objective, checkedState = state, checkedBits = meter.maxBits)

    private fun chargePremises(premises: ExactLpPremises?) {
        if (premises == null) return
        meter.step(premises.size)
        meter.storage(premises.size * 16L)
        for (bound in premises.boundEntries()) meter.fraction(bound.threshold.value)
    }

    fun support(y: List<BigFraction>, selected: List<ExactSimplexBound>): LpExactSupport? {
        meter.phase = ReconstructionPhase.SUPPORT
        val state = state ?: return null
        meter.storage((m.toLong() + selected.size) * 32L)
        val rows = BooleanArray(m)
        for (i in y.indices) {
            meter.step()
            rows[i] = !y[i].isZero
        }
        val sides = selected.map { cited ->
            meter.step()
            if (cited.column >= n) rows[cited.column - n] = true
            val side = requireNotNull(if (cited.upper) bounds[cited.column].upper else bounds[cited.column].lower)
            state.cite(cited.column, cited.upper, side)
        }
        return LpExactSupport(state, rows.indices.filter { rows[it] }.map { it to state.model.row(it) }, sides)
    }
}

// Only reconstruction retains columns. Each consumer still admits every entry against its own budget.
internal inline fun rationalColumns(
    source: ExactLpModel?,
    floating: LpModel? = null,
    retain: Boolean = false,
    onColumn: () -> Unit = {},
    admit: (Int, BigFraction) -> Unit,
): List<List<Pair<Int, BigFraction>>> {
    source?.reconstructionColumns()?.let { columns ->
        for (j in columns.indices) {
            onColumn()
            for (entry in columns[j]) admit(j, entry.second)
        }
        return columns
    }
    val columns = List(source?.numVars ?: requireNotNull(floating).numVars) { j ->
        onColumn()
        if (source != null) {
            if (j < source.n) source.columnEntries(j).map {
                admit(j, it.number.value)
                it.row to it.number.value
            } else {
                admit(j, BigFraction.ONE)
                listOf(j - source.n to BigFraction.ONE)
            }
        } else {
            buildList {
                requireNotNull(floating).forEachRationalColumn(j) { row, value ->
                    admit(j, value)
                    add(row to value)
                }
            }
        }
    }
    if (retain) source?.retainReconstructionColumns(columns)
    return columns
}
