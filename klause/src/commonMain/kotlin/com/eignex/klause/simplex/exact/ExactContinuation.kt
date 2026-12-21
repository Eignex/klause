package com.eignex.klause.simplex.exact

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.time.TimeSource.Monotonic

internal enum class ContinuationStatus { BASIC, LOWER, UPPER, FIXED, FREE }
internal enum class ContinuationPhase { ADMISSION, INPUT, IMPORT, PROMOTION, REPAIR, FEASIBILITY, VERIFY }
internal enum class ContinuationDecline {
    INVALID_INPUT,
    INVALID_BASIS,
    NO_BASIS,
    RESUME_KEY,
    DIMENSION,
    WORK,
    ALLOCATION,
    BITS,
    TIME,
    CANCELLED,
    IMPORT_LIMIT,
    PIVOTS,
    CANDIDATE,
}

internal data class ExactContinuationLimits(
    val maxRows: Int = Int.MAX_VALUE,
    val maxColumns: Int = 4096,
    val maxCells: Int = 65536,
    val maxBits: Int = 4096,
    val maxWork: Long = 100_000_000L,
    val maxAllocation: Long = 256L * 1024L * 1024L,
    // Unset by default: the limits above are deterministic, and only a caller that asks for one gets a clock cap.
    val maxTimeNs: Long? = null,
    val maxImportPivots: Int = 128,
    val maxPivots: Int = 10000,
    val startArbitraryPrecision: Boolean = false,
    val preserveOverflowCheckpoint: Boolean = true,
) {
    init {
        require(maxRows >= 0 && maxColumns >= 0 && maxCells >= 0 && maxBits >= 24)
        require(maxWork >= 0 && maxAllocation >= 0 && (maxTimeNs ?: 0) >= 0 && maxImportPivots >= 0 && maxPivots >= 0)
    }

    fun admitsDimensions(rows: Int, columns: Int): Boolean =
        rows in 0..maxRows && columns in rows..maxColumns && columns < Int.MAX_VALUE &&
            rows.toLong() * (columns.toLong() + 1L) <= maxCells
}

internal data class ExactContinuationMetrics(
    val eligible: Boolean = false,
    val builds: Int = 0,
    val imports: Int = 0,
    val pivots: Int = 0,
    val repairs: Int = 0,
    val restarts: Int = 0,
    val work: Long = 0,
    val allocation: Long = 0,
    val elapsedNs: Long = 0,
    val phase: ContinuationPhase = ContinuationPhase.INPUT,
    val decline: ContinuationDecline? = null,
    val retainedPivots: Int = 0,
    val importPosition: Int = 0,
    val resumed: Boolean = false,
    val invalidated: Boolean = false,
    val checks: Int = 0,
    val success: Boolean = false,
    val workByPhase: Map<ContinuationPhase, Long> = emptyMap(),
    val allocationByPhase: Map<ContinuationPhase, Long> = emptyMap(),
)

// Logical columns are implicit units. All lists belong to the immutable import checkpoint.
internal class ExactContinuationInput(
    columns: List<List<Pair<Int, BigFraction>>>,
    rhs: List<BigFraction>,
    lower: List<BigFraction?>,
    upper: List<BigFraction?>,
    headings: List<Int>,
    statuses: List<ContinuationStatus>,
    lowerStrict: List<Boolean> = emptyList(),
    upperStrict: List<Boolean> = emptyList(),
) {
    val columns = columns.map { it.toList() }
    val rhs = rhs.toList()
    val lower = lower.toList()
    val upper = upper.toList()
    val headings = headings.toList()
    val statuses = statuses.toList()
    val lowerStrict = lowerStrict.toList()
    val upperStrict = upperStrict.toList()
    val n = columns.size
    val m = rhs.size
    val total = n + m
    val hasStrictSides = this.lowerStrict.any { it } || this.upperStrict.any { it }

    fun lowerIsStrict(column: Int): Boolean = lowerStrict.getOrElse(column) { false }
    fun upperIsStrict(column: Int): Boolean = upperStrict.getOrElse(column) { false }
}

internal class ExactContinuationResult(
    val values: List<BigFraction>?,
    val ray: List<BigFraction>?,
    val headings: List<Int>?,
    val statuses: List<ContinuationStatus>?,
    val metrics: ExactContinuationMetrics,
)

internal class ContinuationStop(val reason: ContinuationDecline) : RuntimeException()
private class ContinuationOverflow : RuntimeException()

internal class ContinuationBudget(val limits: ExactContinuationLimits, val token: ExecutionControl) {
    private val started = Monotonic.markNow()
    private val boundedPolling = token.stopPolling != null
    private var pollingCredit = 0L
    var work = 0L
        private set
    var allocation = 0L
        private set
    var phase = ContinuationPhase.INPUT
    private val phaseWork = LongArray(ContinuationPhase.entries.size)
    private val phaseAllocation = LongArray(ContinuationPhase.entries.size)
    private val phaseSeen = BooleanArray(ContinuationPhase.entries.size)
    private val phaseOrder = IntArray(ContinuationPhase.entries.size)
    private var phaseCount = 0
    val workByPhase: Map<ContinuationPhase, Long> get() = phaseSnapshot(phaseWork)
    val allocationByPhase: Map<ContinuationPhase, Long> get() = phaseSnapshot(phaseAllocation)
    val elapsedNs get() = started.elapsedNow().inWholeNanoseconds

    @Suppress("ThrowsCount")
    fun step(units: Long = 1L, bytes: Long = 0L) {
        val observedUnits = units.coerceAtLeast(1L)
        if (!boundedPolling || observedUnits > pollingCredit || bytes >= 4096L) {
            checkpoint()
        }
        if (units > limits.maxWork - work) {
            checkpoint()
            throw ContinuationStop(ContinuationDecline.WORK)
        }
        if (bytes > limits.maxAllocation - allocation) {
            checkpoint()
            throw ContinuationStop(ContinuationDecline.ALLOCATION)
        }
        work += units
        allocation += bytes
        val index = phase.ordinal
        if (!phaseSeen[index]) {
            phaseSeen[index] = true
            phaseOrder[phaseCount++] = index
        }
        phaseWork[index] += units
        phaseAllocation[index] += bytes
        pollingCredit = (pollingCredit - observedUnits).coerceAtLeast(0L)
        if (boundedPolling && observedUnits >= 256L) checkpoint()
    }

    fun checkpoint() {
        if (token()) throw ContinuationStop(ContinuationDecline.CANCELLED)
        if (!token.workScheduled()) {
            limits.maxTimeNs?.let { if (elapsedNs >= it) throw ContinuationStop(ContinuationDecline.TIME) }
        }
        pollingCredit = 256L
    }

    private fun phaseSnapshot(values: LongArray): Map<ContinuationPhase, Long> = buildMap {
        for (position in 0 until phaseCount) {
            val index = phaseOrder[position]
            put(ContinuationPhase.entries[index], values[index])
        }
    }

    fun fraction(value: BigFraction): BigFraction {
        step()
        val bits = value.maxBitLength()
        if (bits > limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
        // Compact BigFraction stores two Longs without BigInt allocation; wide adds two BigInts.
        val bytes = if (bits <= 63) 40L else 64L + (bits.toLong() + 7L) / 4L
        step(bytes = bytes)
        return value
    }

    fun preflight(a: BigFraction, b: BigFraction) {
        val bits = a.maxBitLength().toLong() + b.maxBitLength().toLong() + 2L
        if (bits > limits.maxBits * 2L + 2L) throw ContinuationStop(ContinuationDecline.BITS)
        if (bits > 4096L) checkpoint()
        // Multiplying and gcd-normalising a fraction costs about the square of its word length, so a charge linear
        // in bits lets the work limit admit far more wall time on wide values than on narrow ones.
        val words = bits / Long.SIZE_BITS + 1L
        // Compact Long arithmetic allocates no BigInt intermediates; the output itself is charged in fraction().
        val bytes = if (bits <= Long.SIZE_BITS.toLong()) 0L else 128L + bits / 2L
        step(bits + words * words, bytes)
    }
}

// Totals belong to one authority, including abandoned fixed-width operations. Tokens are invocation-local.
internal class ExactContinuation(private var input: ExactContinuationInput) {
    private var lane: ContinuationLane? = null
    private var big = false
    private var work = 0L
    private var allocation = 0L
    private var elapsed = 0L
    private var imports = 0
    private var pivots = 0
    private var attempts = 0
    private var eligible = false
    private var scalarHistory = 0

    val usedWork get() = work
    val usedAllocation get() = allocation
    val usedTimeNs get() = elapsed
    val usedImportPivots get() = imports
    val usedPivots get() = pivots
    val normalizedScalarPeak get() = maxOf(scalarHistory, lane?.normalizedScalarPeak ?: 0)
    val canRebind get() = lane?.ready == true

    fun account(work: Long, allocation: Long, elapsedNs: Long) {
        require(work >= 0L && allocation >= 0L && elapsedNs >= 0L)
        this.work = saturatedAdd(this.work, work)
        this.allocation = saturatedAdd(this.allocation, allocation)
        elapsed = saturatedAdd(elapsed, elapsedNs)
    }

    fun resume(
        limits: ExactContinuationLimits = ExactContinuationLimits(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        replacement: ExactContinuationInput? = null,
    ): ExactContinuationResult {
        val budget = ContinuationBudget(
            limits.copy(
                maxWork = (limits.maxWork - work).coerceAtLeast(0),
                maxAllocation = (limits.maxAllocation - allocation).coerceAtLeast(0),
                maxTimeNs = limits.maxTimeNs?.let { (it - elapsed).coerceAtLeast(0) },
            ),
            cancellation,
        )
        val oldImports = imports
        val oldPivots = pivots
        var builds = 0
        var restarts = 0
        var repairs = 0
        var stop: ContinuationDecline? = null
        var result: LaneResult? = null
        try {
            val next = replacement ?: input
            validate(next, budget)
            restarts += rebind(next, budget)
            eligible = true
            if (lane == null && limits.startArbitraryPrecision) big = true
            while (result == null) {
                try {
                    val current = lane ?: run {
                        builds++
                        (
                            if (big) {
                                RationalContinuationLane(input, BigFracOps, budget, ::admitScalarPeak)
                            } else {
                                RationalContinuationLane(input, Frac128Ops(), budget, ::admitScalarPeak)
                            }
                            ).also { lane = it }
                    }
                    result = current.advance(
                        budget,
                        beforeImport = {
                            if (imports >= limits.maxImportPivots) {
                                throw ContinuationStop(
                                    ContinuationDecline.IMPORT_LIMIT,
                                )
                            }
                        },
                        imported = { imports++ },
                        beforePivot = {
                            if (pivots >= limits.maxPivots) throw ContinuationStop(ContinuationDecline.PIVOTS)
                        },
                        pivoted = { pivots++ },
                        repaired = { repairs++ },
                    )
                } catch (_: ContinuationOverflow) {
                    check(!big)
                    val current = lane
                    admitScalarPeak(current?.normalizedScalarPeak ?: 0)
                    val promoted = if (limits.preserveOverflowCheckpoint) current?.promote(budget) else null
                    lane = promoted
                    big = true
                    if (promoted != null) builds++
                    restarts++
                }
            }
        } catch (declined: ContinuationStop) {
            result = null
            stop = declined.reason
        }
        try {
            budget.checkpoint()
        } catch (declined: ContinuationStop) {
            result = null
            stop = declined.reason
        }
        account(budget.work, budget.allocation, budget.elapsedNs)
        val metrics = ExactContinuationMetrics(
            eligible, builds, imports - oldImports, pivots - oldPivots, repairs, restarts,
            budget.work, budget.allocation, budget.elapsedNs, budget.phase, stop,
            lane?.pivots ?: 0, lane?.position ?: 0, attempts++ > 0,
            workByPhase = budget.workByPhase.toMap(), allocationByPhase = budget.allocationByPhase.toMap(),
        )
        return ExactContinuationResult(result?.values, result?.ray, result?.headings, result?.statuses, metrics)
    }

    private fun rebind(next: ExactContinuationInput, budget: ContinuationBudget): Int {
        if (next === input) return 0
        budget.phase = ContinuationPhase.INPUT
        budget.step(input.m.toLong() + input.total + input.columns.sumOf { it.size.toLong() })
        if (next.columns != input.columns || next.rhs != input.rhs) {
            throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
        }
        var restarts = 0
        if (next.lower != input.lower || next.upper != input.upper ||
            next.lowerStrict != input.lowerStrict || next.upperStrict != input.upperStrict
        ) {
            val current = lane
            if (current == null || !current.ready) throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
            try {
                current.rebind(next, budget)
            } catch (_: ContinuationOverflow) {
                check(!big)
                admitScalarPeak(current.normalizedScalarPeak)
                val promoted = if (budget.limits.preserveOverflowCheckpoint) current.promote(budget) else null
                promoted?.rebind(next, budget)
                lane = promoted
                big = true
                restarts++
            }
        }
        input = next
        return restarts
    }

    private fun admitScalarPeak(bits: Int) {
        scalarHistory = maxOf(scalarHistory, bits)
    }

    @Suppress("ThrowsCount")
    private fun validate(input: ExactContinuationInput, budget: ContinuationBudget) {
        if (normalizedScalarPeak > budget.limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
        var oversized = false
        fun visit(value: BigFraction): BigFraction {
            val bits = value.maxBitLength()
            if (bits > 127) oversized = true
            return budget.fraction(value).also { admitScalarPeak(bits) }
        }
        budget.step()
        val limits = budget.limits
        if (!limits.admitsDimensions(input.m, input.total)) {
            throw ContinuationStop(ContinuationDecline.DIMENSION)
        }
        if (input.lower.size != input.total || input.upper.size != input.total ||
            input.headings.size != input.m || input.statuses.size != input.total ||
            (input.lowerStrict.isNotEmpty() && input.lowerStrict.size != input.total) ||
            (input.upperStrict.isNotEmpty() && input.upperStrict.size != input.total)
        ) {
            throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
        }
        budget.step(bytes = input.total.toLong())
        val seen = BooleanArray(input.total)
        for (column in input.headings) {
            budget.step()
            if (column !in seen.indices || seen[column]) throw ContinuationStop(ContinuationDecline.INVALID_BASIS)
            seen[column] = true
        }
        for (j in 0 until input.total) {
            budget.step()
            val lower = input.lower[j]?.let(::visit)
            val upper = input.upper[j]?.let(::visit)
            if ((input.lowerIsStrict(j) && lower == null) || (input.upperIsStrict(j) && upper == null)) {
                throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
            }
            if (lower != null && upper != null && lower > upper) {
                throw ContinuationStop(
                    ContinuationDecline.INVALID_INPUT,
                )
            }
            if (lower != null && lower == upper && (input.lowerIsStrict(j) || input.upperIsStrict(j))) {
                throw ContinuationStop(ContinuationDecline.CANDIDATE)
            }
            val valid = when (input.statuses[j]) {
                ContinuationStatus.BASIC -> seen[j]
                ContinuationStatus.LOWER -> !seen[j] && lower != null
                ContinuationStatus.UPPER -> !seen[j] && upper != null
                ContinuationStatus.FIXED -> !seen[j] && lower != null && lower == upper
                ContinuationStatus.FREE -> !seen[j] && lower == null && upper == null
            }
            if (!valid) throw ContinuationStop(ContinuationDecline.INVALID_BASIS)
        }
        for (column in input.columns) {
            var previous = -1
            for ((row, value) in column) {
                budget.step()
                if (row !in 0 until input.m || row <= previous) {
                    throw ContinuationStop(
                        ContinuationDecline.INVALID_INPUT,
                    )
                }
                visit(value)
                previous = row
            }
        }
        input.rhs.forEach(::visit)
        if (lane == null && oversized) big = true
    }
}

private class LaneResult(
    val values: List<BigFraction>? = null,
    val ray: List<BigFraction>? = null,
    val headings: List<Int>? = null,
    val statuses: List<ContinuationStatus>? = null,
)

private interface ContinuationLane {
    val normalizedScalarPeak: Int
    val pivots: Int
    val position: Int
    val ready: Boolean
    fun promote(budget: ContinuationBudget): ContinuationLane
    fun rebind(input: ExactContinuationInput, budget: ContinuationBudget)
    fun advance(
        budget: ContinuationBudget,
        beforeImport: () -> Unit,
        imported: () -> Unit,
        beforePivot: () -> Unit,
        pivoted: () -> Unit,
        repaired: () -> Unit,
    ): LaneResult
}

private class ContinuationCheckpoint<F>(
    val table: List<MutableList<F>>,
    val headings: MutableList<Int>,
    val seats: MutableList<F>,
    val seatEpsilon: MutableList<F>?,
    val statuses: MutableList<ContinuationStatus>,
    val lower: List<F?>,
    val upper: List<F?>,
    val position: Int,
    val pivots: Int,
    val ordered: Boolean,
    val scalarPeak: Int,
)

// Bounded-variable feasibility simplex with Bland's smallest-index rule on both the leaving and entering choice
// (R. G. Bland, "New finite pivoting rules for the simplex method", Math. Oper. Res. 2(2), 1977,
// https://doi.org/10.1287/moor.2.2.103). Strict sides carry a symbolic infinitesimal as in B. Dutertre and
// L. de Moura, "A fast linear-arithmetic solver for DPLL(T)", CAV 2006, https://doi.org/10.1007/11817963_11.
private class RationalContinuationLane<F>(
    private var input: ExactContinuationInput,
    private val ops: FracOps<F>,
    budget: ContinuationBudget,
    private val admitScalarPeak: (Int) -> Unit,
    checkpoint: ContinuationCheckpoint<F>? = null,
) : ContinuationLane {
    private val width = input.total + 1
    private var table: List<MutableList<F>>
    private var headings: MutableList<Int>
    private var seats: MutableList<F>
    private var seatEpsilon: MutableList<F>?
    private var statuses: MutableList<ContinuationStatus>
    private var lower: List<F?>
    private var upper: List<F?>
    override var position = 0
        private set
    override var pivots = 0
        private set
    private var ordered = false
    override val ready get() = position == input.m && ordered
    private var scalarPeak = 0
        set(value) {
            field = value
            admitScalarPeak(value)
        }
    override val normalizedScalarPeak get() = scalarPeak

    init {
        if (checkpoint != null) {
            table = checkpoint.table
            headings = checkpoint.headings
            seats = checkpoint.seats
            seatEpsilon = checkpoint.seatEpsilon
            statuses = checkpoint.statuses
            lower = checkpoint.lower
            upper = checkpoint.upper
            position = checkpoint.position
            pivots = checkpoint.pivots
            ordered = checkpoint.ordered
            scalarPeak = checkpoint.scalarPeak
        } else {
            budget.step(input.m.toLong() * width, input.m.toLong() * width * 8L + input.total * 48L)
            headings = MutableList(input.m) { input.n + it }
            statuses = MutableList(input.total, ::canonical)
            lower = input.lower.map { it?.let { value -> fromBig(value, budget) } }
            upper = input.upper.map { it?.let { value -> fromBig(value, budget) } }
            table = List(input.m) { row ->
                MutableList(width) { j ->
                    when (j) {
                        input.n + row -> ops.one
                        width - 1 -> fromBig(input.rhs[row], budget)
                        else -> ops.zero
                    }
                }
            }
            for (j in input.columns.indices) {
                for ((row, value) in input.columns[j]) table[row][j] = fromBig(value, budget)
            }
            seats = MutableList(input.total) { j ->
                val status = input.statuses[j].takeUnless { it == ContinuationStatus.BASIC } ?: canonical(j)
                statuses[j] = if (j >= input.n) ContinuationStatus.BASIC else status
                endpoint(j, status)
            }
            seatEpsilon = if (input.hasStrictSides) {
                budget.step(input.total.toLong(), input.total * 8L)
                MutableList(input.total) { j -> endpointEpsilon(j, statuses[j]) }
            } else {
                null
            }
        }
    }

    override fun promote(budget: ContinuationBudget): ContinuationLane {
        check(ops !== BigFracOps)
        budget.phase = ContinuationPhase.PROMOTION
        // Pivots and rebinds publish atomically, so overflow leaves this checkpoint authoritative.
        budget.step(input.m.toLong() * width + input.total * 6L, input.m.toLong() * width * 8L + input.total * 64L)
        val checkpoint = ContinuationCheckpoint(
            table.map { row -> row.map { toBig(it, budget) }.toMutableList() },
            headings.toMutableList(),
            seats.map { toBig(it, budget) }.toMutableList(),
            seatEpsilon?.map { toBig(it, budget) }?.toMutableList(),
            statuses.toMutableList(),
            lower.map { it?.let { value -> toBig(value, budget) } },
            upper.map { it?.let { value -> toBig(value, budget) } },
            position, pivots, ordered, scalarPeak,
        )
        return RationalContinuationLane(input, BigFracOps, budget, admitScalarPeak, checkpoint)
    }

    override fun rebind(input: ExactContinuationInput, budget: ContinuationBudget) {
        check(ready)
        budget.step(input.total.toLong() * 6L, input.total * 64L)
        val nextLower = input.lower.map { it?.let { value -> fromBig(value, budget) } }
        val nextUpper = input.upper.map { it?.let { value -> fromBig(value, budget) } }
        val nextStatuses = statuses.mapIndexed { j, status ->
            if (status == ContinuationStatus.BASIC) status else when {
                input.lower[j] != null && input.lower[j] == input.upper[j] -> ContinuationStatus.FIXED
                status == ContinuationStatus.UPPER && input.upper[j] != null -> ContinuationStatus.UPPER
                input.lower[j] != null -> ContinuationStatus.LOWER
                input.upper[j] != null -> ContinuationStatus.UPPER
                else -> ContinuationStatus.FREE
            }
        }.toMutableList()
        val nextSeats = nextStatuses.mapIndexed { j, status ->
            when (status) {
                ContinuationStatus.LOWER, ContinuationStatus.FIXED -> requireNotNull(nextLower[j])
                ContinuationStatus.UPPER -> requireNotNull(nextUpper[j])
                else -> ops.zero
            }
        }.toMutableList()
        val nextEpsilon = if (input.hasStrictSides) {
            nextStatuses.mapIndexed { j, status ->
                when {
                    status == ContinuationStatus.LOWER && input.lowerIsStrict(j) -> ops.one
                    status == ContinuationStatus.UPPER && input.upperIsStrict(j) -> ops.minusOne
                    else -> ops.zero
                }
            }.toMutableList()
        } else null
        budget.step()
        this.input = input
        lower = nextLower
        upper = nextUpper
        statuses = nextStatuses
        seats = nextSeats
        seatEpsilon = nextEpsilon
    }

    override fun advance(
        budget: ContinuationBudget,
        beforeImport: () -> Unit,
        imported: () -> Unit,
        beforePivot: () -> Unit,
        pivoted: () -> Unit,
        repaired: () -> Unit,
    ): LaneResult {
        budget.step()
        if (scalarPeak > budget.limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
        budget.phase = ContinuationPhase.IMPORT
        while (position < input.m) {
            findConflict(budget)?.let { return it }
            val target = input.headings[position]
            if (target !in headings) {
                val row = headings.indices.firstOrNull {
                    budget.step()
                    headings[it] !in input.headings && !ops.isZero(table[it][target])
                }
                if (row == null) {
                    budget.phase = ContinuationPhase.REPAIR
                    repaired()
                } else {
                    beforeImport()
                    val leave = headings[row]
                    val seat = input.statuses[leave].takeUnless { it == ContinuationStatus.BASIC } ?: canonical(leave)
                    pivot(row, target, seat, budget)
                    imported()
                }
            }
            position++
        }
        findConflict(budget)?.let { return it }
        if (!ordered) {
            budget.phase = ContinuationPhase.REPAIR
            budget.step(input.m.toLong(), input.m * 32L)
            val remaining = headings.filter { it !in input.headings }.sorted().iterator()
            val order = input.headings.map { if (it in headings) it else remaining.next() }
            table = order.map { table[headings.indexOf(it)] }
            headings = order.toMutableList()
            ordered = true
        }
        budget.phase = ContinuationPhase.FEASIBILITY
        while (true) {
            val values = values(budget)
            val epsilon = epsilonValues(budget)
            val row = headings.indices.filter { violation(it, values, epsilon, budget) != 0 }
                .minByOrNull { headings[it] }
            if (row == null) {
                return LaneResult(
                    materialize(values, epsilon, budget),
                    // Finite strict points need not sit at the original nonbasic endpoints.
                    headings = if (epsilon == null) headings.toList() else null,
                    statuses = if (epsilon == null) statuses.toList() else null,
                )
            }
            val direction = violation(row, values, epsilon, budget)
            val enter = entering(row, direction, budget)
            if (enter == null) return conflict(row, direction, budget)
            beforePivot()
            pivot(row, enter, if (direction > 0) ContinuationStatus.LOWER else ContinuationStatus.UPPER, budget)
            pivots++
            pivoted()
        }
    }

    private fun findConflict(budget: ContinuationBudget): LaneResult? {
        val values = values(budget)
        val epsilon = epsilonValues(budget)
        for (row in headings.indices) {
            budget.step()
            val direction = violation(row, values, epsilon, budget)
            if (direction != 0 && entering(row, direction, budget) == null) return conflict(row, direction, budget)
        }
        return null
    }

    private fun violation(row: Int, values: List<F>, epsilon: List<F>?, budget: ContinuationBudget): Int {
        val column = headings[row]
        val value = values[column]
        if (lower[column]?.let {
                compareValue(value, epsilon?.get(column), it, lowerEpsilon(column), budget) < 0
            } == true
        ) return 1
        if (upper[column]?.let {
                compareValue(value, epsilon?.get(column), it, upperEpsilon(column), budget) > 0
            } == true
        ) return -1
        return 0
    }

    private fun compare(a: F, b: F, budget: ContinuationBudget): Int {
        preflight(a, b, budget)
        val result = ops.compare(a, b)
        if (ops.overflowed()) throw ContinuationOverflow()
        return result
    }

    private fun compareValue(value: F, epsilon: F?, bound: F, boundEpsilon: F, budget: ContinuationBudget): Int {
        val comparison = compare(value, bound, budget)
        return if (comparison == 0 && epsilon != null) compare(epsilon, boundEpsilon, budget) else comparison
    }

    private fun entering(row: Int, direction: Int, budget: ContinuationBudget): Int? {
        for (j in 0 until input.total) {
            budget.step()
            if (statuses[j] == ContinuationStatus.BASIC) continue
            val sign = ops.signum(table[row][j])
            if (sign == 0) continue
            val increasing = -sign == direction
            val movable = if (increasing) {
                upper[j]?.let { compareValue(seats[j], seatEpsilon?.get(j), it, upperEpsilon(j), budget) < 0 } ?: true
            } else {
                lower[j]?.let { compareValue(seats[j], seatEpsilon?.get(j), it, lowerEpsilon(j), budget) > 0 } ?: true
            }
            if (movable) return j
        }
        return null
    }

    private fun values(budget: ContinuationBudget): List<F> {
        budget.step(bytes = input.total * 8L)
        val result = seats.toMutableList()
        for (row in headings.indices) {
            var value = table[row][width - 1]
            for (j in 0 until input.total) {
                budget.step()
                if (statuses[j] != ContinuationStatus.BASIC && !ops.isZero(seats[j])) {
                    value = subtract(value, multiply(table[row][j], seats[j], budget), budget)
                }
            }
            result[headings[row]] = value
        }
        return result
    }

    private fun epsilonValues(budget: ContinuationBudget): List<F>? {
        val epsilon = seatEpsilon ?: return null
        budget.step(bytes = input.total * 8L)
        val result = epsilon.toMutableList()
        for (row in headings.indices) {
            var value = ops.zero
            for (j in 0 until input.total) {
                budget.step()
                if (statuses[j] != ContinuationStatus.BASIC && !ops.isZero(epsilon[j])) {
                    value = subtract(value, multiply(table[row][j], epsilon[j], budget), budget)
                }
            }
            result[headings[row]] = value
        }
        return result
    }

    private fun materialize(values: List<F>, epsilon: List<F>?, budget: ContinuationBudget): List<BigFraction> {
        if (epsilon == null) return values.map { toBig(it, budget) }
        var step = ops.one
        for (j in values.indices) {
            budget.step()
            lower[j]?.let {
                step = finiteStep(step, subtract(values[j], it, budget), epsilon[j], input.lowerIsStrict(j), budget)
            }
            upper[j]?.let {
                step = finiteStep(
                    step, subtract(it, values[j], budget), multiply(ops.minusOne, epsilon[j], budget),
                    input.upperIsStrict(j), budget,
                )
            }
        }
        budget.step(input.total.toLong(), input.total * 8L)
        return values.mapIndexed { j, value ->
            val point = add(value, multiply(step, epsilon[j], budget), budget)
            lower[j]?.let {
                val comparison = compare(point, it, budget)
                if (comparison < 0 || (comparison == 0 && input.lowerIsStrict(j))) {
                    throw ContinuationStop(ContinuationDecline.CANDIDATE)
                }
            }
            upper[j]?.let {
                val comparison = compare(point, it, budget)
                if (comparison > 0 || (comparison == 0 && input.upperIsStrict(j))) {
                    throw ContinuationStop(ContinuationDecline.CANDIDATE)
                }
            }
            toBig(point, budget)
        }
    }

    private fun finiteStep(step: F, slack: F, slope: F, strict: Boolean, budget: ContinuationBudget): F {
        val sign = compare(slack, ops.zero, budget)
        val direction = compare(slope, ops.zero, budget)
        if (sign < 0 || (sign == 0 && (direction < 0 || (strict && direction == 0)))) {
            throw ContinuationStop(ContinuationDecline.CANDIDATE)
        }
        if (sign == 0 || direction >= 0) return step
        // Stay below every slack crossing, preserving both strict and closed source sides.
        val crossing = multiply(slack, reciprocal(multiply(ops.minusOne, slope, budget), budget), budget)
        val limit = multiply(ops.half, crossing, budget)
        return if (compare(limit, step, budget) < 0) limit else step
    }

    private fun conflict(row: Int, direction: Int, budget: ContinuationBudget): LaneResult = LaneResult(
        ray = List(input.m) { i ->
            // Transformed logical columns are B^-1 I, including when a logical enters the basis.
            val value = table[row][input.n + i]
            toBig(if (direction > 0) multiply(ops.minusOne, value, budget) else value, budget)
        },
    )

    // Publish only a complete pivot. Resource failure leaves the previous basis and tableau usable.
    private fun pivot(row: Int, enter: Int, seat: ContinuationStatus, budget: ContinuationBudget) {
        budget.step(input.m.toLong() * width, input.m.toLong() * width * 8L)
        val next = table.map { it.toMutableList() }
        val inverse = reciprocal(table[row][enter], budget)
        for (j in 0 until width) next[row][j] = multiply(table[row][j], inverse, budget)
        for (i in headings.indices) {
            if (i == row || ops.isZero(table[i][enter])) continue
            for (j in 0 until width) {
                next[i][j] = subtract(table[i][j], multiply(table[i][enter], next[row][j], budget), budget)
            }
        }
        budget.step()
        val leaving = headings[row]
        seats[leaving] = endpoint(leaving, seat)
        seatEpsilon?.set(leaving, endpointEpsilon(leaving, seat))
        statuses[leaving] = seat
        statuses[enter] = ContinuationStatus.BASIC
        headings[row] = enter
        table = next
    }

    private fun canonical(j: Int): ContinuationStatus = when {
        input.lower[j] != null && input.lower[j] == input.upper[j] -> ContinuationStatus.FIXED
        input.lower[j] != null -> ContinuationStatus.LOWER
        input.upper[j] != null -> ContinuationStatus.UPPER
        else -> ContinuationStatus.FREE
    }

    private fun endpoint(j: Int, status: ContinuationStatus): F = when (status) {
        ContinuationStatus.LOWER, ContinuationStatus.FIXED -> requireNotNull(lower[j])
        ContinuationStatus.UPPER -> requireNotNull(upper[j])
        else -> ops.zero
    }

    private fun lowerEpsilon(j: Int): F = if (input.lowerIsStrict(j)) ops.one else ops.zero
    private fun upperEpsilon(j: Int): F = if (input.upperIsStrict(j)) ops.minusOne else ops.zero

    private fun endpointEpsilon(j: Int, status: ContinuationStatus): F = when (status) {
        ContinuationStatus.LOWER -> lowerEpsilon(j)
        ContinuationStatus.UPPER -> upperEpsilon(j)
        else -> ops.zero
    }

    private fun checked(value: F, budget: ContinuationBudget): F {
        if (ops.overflowed()) throw ContinuationOverflow()
        if (value is BigFraction) {
            budget.fraction(value)
            scalarPeak = maxOf(scalarPeak, value.maxBitLength())
        } else {
            value as Frac128
            val negative = value.nHi < 0L
            val low = if (negative) 0uL - value.nLo.toULong() else value.nLo.toULong()
            val high = if (negative) value.nHi.toULong().inv() + if (low == 0uL) 1uL else 0uL else value.nHi.toULong()
            fun bits(hi: ULong, lo: ULong) = if (hi == 0uL) {
                64 - lo.countLeadingZeroBits()
            } else {
                128 - hi.countLeadingZeroBits()
            }
            val size = maxOf(bits(high, low), bits(value.dHi.toULong(), value.dLo.toULong()))
            if (size > budget.limits.maxBits) {
                throw ContinuationStop(ContinuationDecline.BITS)
            }
            budget.step(bytes = 48L)
            scalarPeak = maxOf(scalarPeak, size)
        }
        return value
    }

    private fun preflight(a: F, b: F, budget: ContinuationBudget) {
        if (a is BigFraction && b is BigFraction) budget.preflight(a, b) else budget.step()
    }

    private fun multiply(a: F, b: F, budget: ContinuationBudget): F {
        preflight(a, b, budget)
        return checked(ops.times(a, b), budget)
    }

    private fun subtract(a: F, b: F, budget: ContinuationBudget): F {
        preflight(a, b, budget)
        return checked(ops.minus(a, b), budget)
    }

    private fun add(a: F, b: F, budget: ContinuationBudget): F {
        preflight(a, b, budget)
        return checked(ops.plus(a, b), budget)
    }

    private fun reciprocal(a: F, budget: ContinuationBudget): F {
        preflight(a, a, budget)
        return checked(ops.reciprocal(a), budget)
    }

    @Suppress("UNCHECKED_CAST")
    private fun fromBig(value: BigFraction, budget: ContinuationBudget): F {
        budget.fraction(value)
        val bits = value.maxBitLength()
        scalarPeak = maxOf(scalarPeak, bits)
        if (ops === BigFracOps) return value as F
        if (bits > 127) throw ContinuationOverflow()
        val smallNum = value.numeratorLongOrNull()
        val smallDen = value.denominatorLongOrNull()
        if (smallNum != null && smallDen != null) {
            return Frac128(if (smallNum < 0L) -1L else 0L, smallNum, 0L, smallDen) as F
        }
        val negative = value.signum() < 0
        val magnitude = value.num.abs()
        val low = magnitude.toLong()
        val high = (magnitude shr 64).toLong()
        return Frac128(
            if (negative) high.inv() + if (low == 0L) 1L else 0L else high,
            if (negative) -low else low,
            (value.den shr 64).toLongExact(),
            value.den.toLong(),
        ) as F
    }

    private fun toBig(value: F, budget: ContinuationBudget): BigFraction {
        if (value is BigFraction) return budget.fraction(value)
        value as Frac128
        val negative = value.nHi < 0
        val low = if (negative) 0uL - value.nLo.toULong() else value.nLo.toULong()
        val high = if (negative) value.nHi.toULong().inv() + if (value.nLo == 0L) 1uL else 0uL else value.nHi.toULong()
        budget.step(256, 256)
        val magnitude = (bigIntOf(high) shl 64) + bigIntOf(low)
        return budget.fraction(
            BigFraction.of(
                if (negative) -magnitude else magnitude,
                (bigIntOf(value.dHi) shl 64) + bigIntOf(value.dLo.toULong()),
            ),
        )
    }
}
