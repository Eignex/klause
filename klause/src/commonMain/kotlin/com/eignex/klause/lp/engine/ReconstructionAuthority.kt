package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.simplex.basis.RationalBasisStats
import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ExactSimplexBound
import com.eignex.klause.simplex.exact.Frac128
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLong
import kotlin.jvm.JvmField

internal data class ReconstructionLimits(
    val maxCoordinates: Int = 4096,
    val maxEntries: Int = 65536,
    val maxBits: Int = 4096,
    val maxWork: Long = 250000L,
    val maxAllocation: Long = 16L * 1024L * 1024L,
    val maxAttempts: Int = 4,
    val maxBasisDimension: Int = 128,
    val maxBasisFill: Int = 16384,
) {
    init {
        require(maxCoordinates >= 0 && maxEntries >= 0 && maxBits >= 24)
        require(maxBasisDimension >= 0 && maxBasisFill >= 0)
        require(maxWork >= 0L && maxAllocation >= 0L && maxAttempts in 0..64)
    }
}

internal enum class ReconstructionDecline {
    INVALID_INPUT,
    NONFINITE,
    DIMENSION,
    BITS,
    WORK,
    ALLOCATION,
    CANCELLED,
    CANDIDATE,
}

internal enum class LpPointRejection {
    STRICT_COLUMN_ENDPOINT,
    STRICT_LOGICAL_ENDPOINT,
    COLUMN_BOUND,
    LOGICAL_BOUND,
}

internal enum class ReconstructionPhase { INPUT, POINT, DUAL, RAY, SUPPORT, VIOLATION, VECTOR, BASIS, SCHEDULE }

internal data class ReconstructionDualRejection(
    val column: Int, val upper: Boolean, val reduced: BigFraction, val basic: Boolean? = null,
)
internal data class ReconstructionVectorRejection(val commonDenominator: BigInt, val limit: BigInt)
internal data class ReconstructionEntryRejection(val row: Int, val value: BigFraction)
internal data class ReconstructionBasisMetrics(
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

internal data class ReconstructionMetrics(
    val attempts: Int,
    val pointChecks: Int,
    val dualChecks: Int,
    val rayChecks: Int,
    val pointSuccesses: Int,
    val dualSuccesses: Int,
    val raySuccesses: Int,
    val vectorRestarts: Int,
    val verificationRestarts: Int,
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
    val parentMatrixReused: Boolean = false,
    val matrixScaleReused: Boolean = false,
    val wideProbeColumns: Int = 0,
)

internal class ReconstructedCertificate(
    val witness: ExactLpWitness?,
    val bound: CertifiedLpBound?,
    val conflict: BigRationalConflict?,
    val conflictSupport: LpExactSupport?,
    val nonbasicStatusesMatch: Boolean,
    val complementary: Boolean,
    val metrics: ReconstructionMetrics,
    val pointRejection: LpPointRejection? = null,
    val boundUsesBasis: Boolean = false,
    val probeDual: List<BigFraction>? = null,
)

internal class ReconstructionOverflow : RuntimeException()
internal class ReconstructionStop(val reason: ReconstructionDecline) : RuntimeException()
internal class ReconstructionLayoutStop(val reason: LogicalBasisLayoutDecline) : RuntimeException()

internal class ReconstructionMeter(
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
    var verificationRestarts = 0
    var dualRejection: ReconstructionDualRejection? = null
    var vectorRejection: ReconstructionVectorRejection? = null
    var entryRejection: ReconstructionEntryRejection? = null
    var basisRepair: ReconstructionBasisMetrics? = null
    var basisWork = 0L
    var basisDualRejection: ReconstructionDualRejection? = null
    var parentMatrixReused = false
    var matrixScaleReused = false
    var wideProbeColumns = 0
    val spentWork: Long get() = work
    val spentAllocation: Long get() = allocation

    @JvmField var work = 0L
    private var allocation = 0L
    private var maxBits = 0

    @JvmField val workLimit = limits.maxWork

    @JvmField var admittedUntil = 0L

    @Suppress("NOTHING_TO_INLINE") // The admitted work total also schedules the cold stop path.
    inline fun step(units: Long = 1L) {
        if (units > admittedUntil - work) admit(units)
        work += units
    }

    private fun admit(units: Long) {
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

    fun integerBits(value: BigInt): Int {
        step()
        val bits = value.magnitudeBitLength()
        maxBits = maxOf(maxBits, bits)
        if (bits > limits.maxBits) throw ReconstructionStop(ReconstructionDecline.BITS)
        if (bits > 128) {
            admittedUntil -= bits.toLong() / Long.SIZE_BITS
        }
        storage(32L + (bits.toLong() + 7L) / 8L)
        return bits
    }

    fun fraction(value: BigFraction): BigFraction {
        integerBits(value.num)
        integerBits(value.den)
        return value
    }

    fun fixed(value: Frac128): Frac128 {
        val low = if (value.nHi < 0L) 0uL - value.nLo.toULong() else value.nLo.toULong()
        val high = if (value.nHi <
            0L
        ) {
            value.nHi.toULong().inv() + if (value.nLo == 0L) 1uL else 0uL
        } else {
            value.nHi.toULong()
        }
        val numerator = if (high == 0uL) 64 - low.countLeadingZeroBits() else 128 - high.countLeadingZeroBits()
        val denominator = if (value.dHi ==
            0L
        ) {
            64 - value.dLo.countLeadingZeroBits()
        } else {
            128 - value.dHi.countLeadingZeroBits()
        }
        admitFixedBits(maxOf(numerator, denominator))
        return value
    }

    fun admitFixedBits(bits: Int) {
        maxBits = maxOf(maxBits, bits)
        if (bits > limits.maxBits) throw ReconstructionStop(ReconstructionDecline.BITS)
        storage(48L)
    }

    fun admitRetainedBits(bits: Int) {
        step()
        require(bits <= limits.maxBits, ReconstructionDecline.BITS)
        maxBits = maxOf(maxBits, bits)
    }

    fun payRetainedMatrix(matrix: AdmittedReconstructionMatrix): Boolean {
        if (matrix.entries > limits.maxEntries || matrix.maximumBits > limits.maxBits ||
            matrix.work > workLimit - work || matrix.allocationBytes > limits.maxAllocation - allocation
        ) return false
        poll()
        step(matrix.work)
        allocation += matrix.allocationBytes
        maxBits = maxOf(maxBits, matrix.maximumBits)
        return true
    }

    fun snapshot(decline: ReconstructionDecline?) = ReconstructionMetrics(
        attempts, pointChecks, dualChecks, rayChecks, pointSuccesses, dualSuccesses, raySuccesses,
        vectorRestarts, verificationRestarts, work, allocation, maxBits, decline, phase, dualRejection, vectorRejection,
        entryRejection, basisRepair, basisWork, basisDualRejection, parentMatrixReused, matrixScaleReused,
        wideProbeColumns,
    )

    fun basisLimits(): RationalBasisLimits = RationalBasisLimits(
        dimension = limits.maxBasisDimension,
        work = (limits.maxWork - work) / 2L,
        allocationBytes = (limits.maxAllocation - allocation) / 2L,
        fill = minOf(limits.maxEntries, limits.maxBasisFill),
        bits = limits.maxBits,
    )

    fun recordBasis(stats: RationalBasisStats) {
        // The nested grant already reserved this spend. Record it even if the stop predicate fired there.
        check(stats.work <= workLimit - work && stats.allocationBytes <= limits.maxAllocation - allocation)
        work += stats.work
        allocation += stats.allocationBytes
        maxBits = maxOf(maxBits, stats.maxBits)
    }
}

// A probe can verify multiple child boxes against the same immutable coefficient matrix.
internal class ProbeReconstructionMatrix {
    private var columns: List<List<Pair<Int, BigFraction>>>? = null
    private var entries = 0
    private var bits = 0
    private var coefficientScale: BigInt? = null
    private var retainedScale = 0L

    fun coefficientScale(matrix: List<List<Pair<Int, BigFraction>>>, meter: ReconstructionMeter): BigInt {
        val cached = coefficientScale.takeIf { columns === matrix }
        if (cached != null) {
            meter.admitRetainedBits(cached.magnitudeBitLength())
            return cached
        }
        if (columns === matrix && retainedScale > 0L) {
            meter.matrixScaleReused = true
            return meter.integer(bigIntOf(retainedScale)).also { coefficientScale = it }
        }
        meter.storage(96L)
        val denominators = hashSetOf<BigInt>()
        var scale = BIG_ONE
        for (column in matrix) {
            for ((_, value) in column) {
                meter.step()
                if (value.den != BIG_ONE && denominators.add(value.den)) {
                    meter.storage(48L)
                    scale = extendScale(scale, value.den, meter)
                }
            }
        }
        if (columns === matrix) coefficientScale = scale
        return scale
    }

    fun admit(matrix: List<List<Pair<Int, BigFraction>>>, meter: ReconstructionMeter): Boolean {
        if (columns !== matrix) return false
        meter.require(entries <= meter.limits.maxEntries, ReconstructionDecline.DIMENSION)
        meter.admitRetainedBits(bits)
        return true
    }

    fun coefficientsFitLong(matrix: List<List<Pair<Int, BigFraction>>>): Boolean = columns === matrix && bits <= 63

    fun remember(matrix: List<List<Pair<Int, BigFraction>>>, entryCount: Int, maximumBits: Int, exactScale: Long) {
        if (columns !== matrix) coefficientScale = null
        columns = matrix
        entries = entryCount
        bits = maximumBits
        retainedScale = exactScale
    }
}

internal class ReconstructionAuthority private constructor(
    private val state: LpExactState?,
    private val floating: LpModel?,
    val meter: ReconstructionMeter,
    private val probeMatrix: ProbeReconstructionMatrix?,
) {
    constructor(model: LpModel, meter: ReconstructionMeter, probeMatrix: ProbeReconstructionMatrix? = null) :
        this(model.exactState, model, meter, probeMatrix)
    constructor(state: LpExactState, meter: ReconstructionMeter) : this(state, null, meter, null)

    private val source = state?.model
    val n = source?.n ?: requireNotNull(floating).n
    val m = source?.m ?: requireNotNull(floating).m
    val size = source?.numVars ?: requireNotNull(floating).numVars
    val matrix: List<List<Pair<Int, BigFraction>>>
    val bounds: List<ExactLpBounds>
    val hasOpenStructuralBounds: Boolean
    val costs: List<BigFraction>
    val rhs: List<BigFraction>
    val origins: List<BigFraction>
    val constant: BigFraction
    val scale: BigFraction
    val external: BigFraction

    init {
        meter.step()
        if (n < 0 || m < 0 || n.toLong() + m > meter.limits.maxCoordinates) {
            throw ReconstructionStop(ReconstructionDecline.DIMENSION)
        }
        meter.storage(size.toLong() * 96L)
        val captureSize = source?.keySize ?: requireNotNull(floating).let {
            (it.doubleView?.colVal?.size ?: it.csc.colVal.size).toLong() * 3L
        }
        meter.step(captureSize)
        meter.storage(captureSize * 8L)
        if (floating?.finiteExactInput() == false) throw ReconstructionStop(ReconstructionDecline.INVALID_INPUT)
        matrix = admitMatrix()
        var openStructuralBounds = false
        bounds = List(size) { j ->
            (source?.effectiveBounds(j) ?: requireNotNull(floating).exactBounds(j)).also { b ->
                if (j < n && (b.lower == null || b.upper == null)) openStructuralBounds = true
                b.lower?.let { side ->
                    meter.fraction(side.number.value)
                    if (probeMatrix == null) chargePremises(side.premises)
                }
                b.upper?.let { side ->
                    meter.fraction(side.number.value)
                    if (probeMatrix == null) chargePremises(side.premises)
                }
            }
        }
        meter.storage(8L)
        hasOpenStructuralBounds = openStructuralBounds
        if (probeMatrix == null) for (i in 0 until m) {
            meter.step()
            chargePremises(source?.row(i)?.premises)
        }
        costs = List(size) {
            meter.fraction(source?.objective?.cost(it)?.value ?: requireNotNull(floating).exactCost(it))
        }
        rhs = List(m) { meter.fraction(source?.rhs(it)?.value ?: requireNotNull(floating).exactRhs(it)) }
        origins = if (probeMatrix != null) emptyList() else List(n) {
            meter.fraction(source?.column(it)?.origin?.value ?: requireNotNull(floating).exactShift(it))
        }
        constant = meter.fraction(source?.objective?.constant?.value ?: requireNotNull(floating).exactConstant())
        scale = meter.fraction(source?.objective?.scale?.value ?: BigFraction.ONE)
        external = meter.fraction(source?.objective?.externalConstant?.value ?: BigFraction.ZERO)
    }

    fun probeCoefficientScale(): BigInt = checkNotNull(probeMatrix).coefficientScale(matrix, meter)

    fun probeCoefficientsFitLong(): Boolean = checkNotNull(probeMatrix).coefficientsFitLong(matrix)

    private fun admitMatrix(): List<List<Pair<Int, BigFraction>>> {
        val retained = source?.reconstructionColumns()
        if (retained != null) {
            val admitted = probeMatrix?.admit(retained.columns, meter) ?: meter.payRetainedMatrix(retained)
            if (admitted) return retained.columns
            if (probeMatrix != null) {
                // Exact model copies retain this receipt only when their coefficient storage stays shared.
                meter.poll()
                meter.require(retained.entries <= meter.limits.maxEntries, ReconstructionDecline.DIMENSION)
                meter.admitRetainedBits(retained.maximumBits)
                probeMatrix.remember(retained.columns, retained.entries, retained.maximumBits,
                    retained.coefficientScale)
                meter.parentMatrixReused = true
                return retained.columns
            }
        }
        var entries = 0
        var maximumBits = 0
        var exactScale = 1L
        fun admit(value: BigFraction) {
            if (++entries > meter.limits.maxEntries) throw ReconstructionStop(ReconstructionDecline.DIMENSION)
            meter.storage(32L)
            val numeratorBits = meter.integerBits(value.num)
            val denominatorBits = meter.integerBits(value.den)
            maximumBits = maxOf(maximumBits, numeratorBits, denominatorBits)
            if (exactScale > 0L && denominatorBits > 1) {
                exactScale = if (denominatorBits <= 63) extendCoefficientScale(exactScale, value.den.toLong()) else 0L
            }
        }
        if (retained != null) {
            for (column in retained.columns) {
                meter.step()
                for ((_, value) in column) admit(value)
            }
            return retained.columns
        }
        val workStart = meter.spentWork
        val allocationStart = meter.spentAllocation
        val columns = List(size) { index ->
            meter.step()
            val column = ArrayList<Pair<Int, BigFraction>>()
            forEachColumn(index) { row, value ->
                admit(value)
                column += row to value
            }
            column.toList()
        }
        source?.retainReconstructionColumns(AdmittedReconstructionMatrix(
            columns, entries, maximumBits, meter.spentWork - workStart, meter.spentAllocation - allocationStart,
            exactScale,
        ))
        if (entries > 0) probeMatrix?.remember(columns, entries, maximumBits, exactScale)
        return columns
    }

    private fun extendCoefficientScale(current: Long, denominator: Long): Long {
        if (current % denominator == 0L) return current
        meter.step()
        val missing = denominator / gcdLong(current, denominator)
        return if (current <= Long.MAX_VALUE / missing) current * missing else 0L
    }

    private inline fun forEachColumn(column: Int, action: (Int, BigFraction) -> Unit) {
        val exact = source
        if (exact == null) {
            requireNotNull(floating).forEachRationalColumn(column, action)
        } else {
            exact.forEachRationalColumn(column, action)
        }
    }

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
            val witness = state.activeSide(cited.column, cited.upper)?.takeIf { it.side == side }?.witness
            LpExactCitedSide(cited.column, cited.upper, side, witness)
        }
        return LpExactSupport(state, rows.indices.filter { rows[it] }.map { it to state.model.row(it) }, sides)
    }
}
