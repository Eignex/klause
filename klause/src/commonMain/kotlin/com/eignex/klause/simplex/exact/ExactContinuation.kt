package com.eignex.klause.simplex.exact

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.TimeSource.Monotonic

internal enum class ContinuationStatus { BASIC, LOWER, UPPER, FIXED, FREE }
internal enum class ContinuationPhase { ADMISSION, INPUT, IMPORT, REPAIR, FEASIBILITY, VERIFY }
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
    // Bounded by funded work, allocation, and cancellation rather than fixed ceilings.
    val maxRows: Int = Int.MAX_VALUE,
    val maxColumns: Int = Int.MAX_VALUE,
    val maxCells: Int = Int.MAX_VALUE,
    val maxBits: Int = Int.MAX_VALUE,
    val maxWork: Long = Long.MAX_VALUE,
    val maxAllocation: Long = Long.MAX_VALUE,
    // Unset by default: the limits above are deterministic, and only a caller that asks for one gets a clock cap.
    val maxTimeNs: Long? = null,
    val maxImportPivots: Int = Int.MAX_VALUE,
    val maxPivots: Int = Int.MAX_VALUE,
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
    val importPosition: Int = 0,
    val resumed: Boolean = false,
    val invalidated: Boolean = false,
    val checks: Int = 0,
    val success: Boolean = false,
    val workByPhase: Map<ContinuationPhase, Long> = emptyMap(),
    val allocationByPhase: Map<ContinuationPhase, Long> = emptyMap(),
)

internal class ExactContinuationBoundUpdate(
    lower: List<BigFraction?>,
    upper: List<BigFraction?>,
    lowerStrict: List<Boolean> = emptyList(),
    upperStrict: List<Boolean> = emptyList(),
) {
    val lower = lower.toList()
    val upper = upper.toList()
    val lowerStrict = lowerStrict.toList()
    val upperStrict = upperStrict.toList()

    fun lowerIsStrict(column: Int): Boolean = lowerStrict.getOrElse(column) { false }
    fun upperIsStrict(column: Int): Boolean = upperStrict.getOrElse(column) { false }
}

// Logical columns are implicit units. All lists belong to the immutable import checkpoint.
@Suppress("LongParameterList")
internal class ExactContinuationInput private constructor(
    columns: List<List<Pair<Int, BigFraction>>>,
    rhs: List<BigFraction>,
    lower: List<BigFraction?>,
    upper: List<BigFraction?>,
    headings: List<Int>,
    statuses: List<ContinuationStatus>,
    lowerStrict: List<Boolean>,
    upperStrict: List<Boolean>,
    copyLists: Boolean,
) {
    constructor(
        columns: List<List<Pair<Int, BigFraction>>>,
        rhs: List<BigFraction>,
        lower: List<BigFraction?>,
        upper: List<BigFraction?>,
        headings: List<Int>,
        statuses: List<ContinuationStatus>,
        lowerStrict: List<Boolean> = emptyList(),
        upperStrict: List<Boolean> = emptyList(),
    ) : this(
        columns = columns,
        rhs = rhs,
        lower = lower,
        upper = upper,
        headings = headings,
        statuses = statuses,
        lowerStrict = lowerStrict,
        upperStrict = upperStrict,
        copyLists = true,
    )

    val columns = if (copyLists) columns.map { it.toList() } else columns
    val rhs = if (copyLists) rhs.toList() else rhs
    val lower = if (copyLists) lower.toList() else lower
    val upper = if (copyLists) upper.toList() else upper
    val headings = if (copyLists) headings.toList() else headings
    val statuses = if (copyLists) statuses.toList() else statuses
    val lowerStrict = if (copyLists) lowerStrict.toList() else lowerStrict
    val upperStrict = if (copyLists) upperStrict.toList() else upperStrict
    val n = this.columns.size
    val m = this.rhs.size
    val total = n + m
    val hasStrictSides = this.lowerStrict.any { it } || this.upperStrict.any { it }

    fun lowerIsStrict(column: Int): Boolean = lowerStrict.getOrElse(column) { false }
    fun upperIsStrict(column: Int): Boolean = upperStrict.getOrElse(column) { false }

    // Shares the already-validated immutable matrix, RHS and basis headings across bound-only rebinds,
    // canonicalizing nonbasic statuses against the replacement bounds so `validate` stays consistent.
    fun withBounds(update: ExactContinuationBoundUpdate): ExactContinuationInput = ExactContinuationInput(
        columns = columns,
        rhs = rhs,
        lower = update.lower,
        upper = update.upper,
        headings = headings,
        statuses = List(total) { j ->
            val current = statuses[j]
            if (current == ContinuationStatus.BASIC) {
                ContinuationStatus.BASIC
            } else {
                val lo = update.lower[j]
                val hi = update.upper[j]
                when {
                    lo != null && hi != null && lo == hi -> ContinuationStatus.FIXED
                    current == ContinuationStatus.LOWER && lo != null -> ContinuationStatus.LOWER
                    current == ContinuationStatus.UPPER && hi != null -> ContinuationStatus.UPPER
                    lo != null -> ContinuationStatus.LOWER
                    hi != null -> ContinuationStatus.UPPER
                    else -> ContinuationStatus.FREE
                }
            }
        },
        lowerStrict = update.lowerStrict,
        upperStrict = update.upperStrict,
        copyLists = false,
    )
}

internal class ExactContinuationResult(
    val values: List<BigFraction>?,
    val ray: List<BigFraction>?,
    val headings: List<Int>?,
    val statuses: List<ContinuationStatus>?,
    val metrics: ExactContinuationMetrics,
)

internal class ContinuationStop(val reason: ContinuationDecline) : RuntimeException()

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
        chargeFraction(value)
        return value
    }

    fun chargeFraction(value: BigFraction): Int {
        step()
        val bits = value.maxBitLength()
        if (bits > limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
        // Compact BigFraction stores two Longs without BigInt allocation; wide adds two BigInts.
        val bytes = if (bits <= 63) 40L else 64L + (bits.toLong() + 7L) / 4L
        step(bytes = bytes)
        return bits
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

// Totals belong to one authority. Tokens are invocation-local.
internal class ExactContinuation(private var input: ExactContinuationInput) {
    private var lane: RationalContinuationLane? = null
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
    val normalizedScalarPeak get() = maxOf(scalarHistory, lane?.normalizedScalarPeak ?: 0)
    val canRebind get() = lane != null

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
        var repairs = 0
        var stop: ContinuationDecline? = null
        var result: LaneResult? = null
        try {
            val next = replacement ?: input
            validate(next, budget)
            rebind(next, budget)
            eligible = true
            val current = lane ?: run {
                builds++
                RationalContinuationLane(input, budget, ::admitScalarPeak).also { lane = it }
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
            eligible, builds, imports - oldImports, pivots - oldPivots, repairs, 0,
            budget.work, budget.allocation, budget.elapsedNs, budget.phase, stop,
            lane?.position ?: 0, attempts++ > 0,
            workByPhase = budget.workByPhase.toMap(), allocationByPhase = budget.allocationByPhase.toMap(),
        )
        return ExactContinuationResult(result?.values, result?.ray, result?.headings, result?.statuses, metrics)
    }

    // Rebinds only the variable bounds on an existing tableau without re-copying or re-validating the matrix.
    // A null update continues the already-rebound tableau under a larger limit slice without re-checking bounds.
    @Suppress("ThrowsCount")
    fun resumeBounds(
        update: ExactContinuationBoundUpdate?,
        limits: ExactContinuationLimits = ExactContinuationLimits(),
        cancellation: ExecutionControl = ExecutionControl.Never,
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
        var repairs = 0
        var stop: ContinuationDecline? = null
        var result: LaneResult? = null
        try {
            val current = lane ?: throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
            if (update != null) {
                validateBounds(update, budget)
                if (boundsChanged(update)) {
                    val next = input.withBounds(update)
                    current.rebind(next, budget)
                    input = next
                }
            } else {
                admitBoundResume(budget)
            }
            eligible = true
            result = current.advance(
                budget,
                beforeImport = {
                    if (imports >= limits.maxImportPivots) {
                        throw ContinuationStop(ContinuationDecline.IMPORT_LIMIT)
                    }
                },
                imported = { imports++ },
                beforePivot = {
                    if (pivots >= limits.maxPivots) throw ContinuationStop(ContinuationDecline.PIVOTS)
                },
                pivoted = { pivots++ },
                repaired = { repairs++ },
            )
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
            eligible, 0, imports - oldImports, pivots - oldPivots, repairs, 0,
            budget.work, budget.allocation, budget.elapsedNs, budget.phase, stop,
            lane?.position ?: 0, attempts++ > 0,
            workByPhase = budget.workByPhase.toMap(), allocationByPhase = budget.allocationByPhase.toMap(),
        )
        return ExactContinuationResult(result?.values, result?.ray, result?.headings, result?.statuses, metrics)
    }

    private fun boundsChanged(update: ExactContinuationBoundUpdate): Boolean =
        update.lower != input.lower || update.upper != input.upper ||
            update.lowerStrict != input.lowerStrict || update.upperStrict != input.upperStrict

    private fun admitBoundResume(budget: ContinuationBudget) {
        if (normalizedScalarPeak > budget.limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
        budget.step()
        if (!budget.limits.admitsDimensions(input.m, input.total)) {
            throw ContinuationStop(ContinuationDecline.DIMENSION)
        }
    }

    @Suppress("ThrowsCount")
    private fun validateBounds(update: ExactContinuationBoundUpdate, budget: ContinuationBudget) {
        admitBoundResume(budget)
        if (update.lower.size != input.total || update.upper.size != input.total ||
            (update.lowerStrict.isNotEmpty() && update.lowerStrict.size != input.total) ||
            (update.upperStrict.isNotEmpty() && update.upperStrict.size != input.total)
        ) {
            throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
        }
        for (j in 0 until input.total) {
            budget.step()
            val lower = update.lower[j]?.also { admitScalarPeak(budget.chargeFraction(it)) }
            val upper = update.upper[j]?.also { admitScalarPeak(budget.chargeFraction(it)) }
            if ((update.lowerIsStrict(j) && lower == null) || (update.upperIsStrict(j) && upper == null)) {
                throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
            }
            if (lower != null && upper != null) {
                budget.preflight(lower, upper)
                val cmp = lower.compareTo(upper)
                if (cmp > 0) throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
                if (cmp == 0 && (update.lowerIsStrict(j) || update.upperIsStrict(j))) {
                    throw ContinuationStop(ContinuationDecline.CANDIDATE)
                }
            }
        }
    }

    private fun rebind(next: ExactContinuationInput, budget: ContinuationBudget) {
        if (next === input) return
        budget.phase = ContinuationPhase.INPUT
        budget.step(input.m.toLong() + input.total + input.columns.sumOf { it.size.toLong() })
        if (next.columns != input.columns || next.rhs != input.rhs) {
            throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
        }
        val boundsChanged = next.lower != input.lower || next.upper != input.upper ||
            next.lowerStrict != input.lowerStrict || next.upperStrict != input.upperStrict
        val targetChanged = lane?.ready == false && next.headings != input.headings
        if (boundsChanged || targetChanged) {
            val current = lane ?: throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
            current.rebind(next, budget)
        }
        input = next
    }

    private fun admitScalarPeak(bits: Int) {
        scalarHistory = maxOf(scalarHistory, bits)
    }

    @Suppress("ThrowsCount")
    private fun validate(input: ExactContinuationInput, budget: ContinuationBudget) {
        if (normalizedScalarPeak > budget.limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
        fun visit(value: BigFraction): BigFraction {
            admitScalarPeak(budget.chargeFraction(value))
            return value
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
    }
}

private class LaneResult(
    val values: List<BigFraction>? = null,
    val ray: List<BigFraction>? = null,
    val headings: List<Int>? = null,
    val statuses: List<ContinuationStatus>? = null,
)

private class IncrementalValues(
    val primary: MutableList<BigFraction>,
    val epsilon: MutableList<BigFraction>?,
)

private class CoordinateUpdate(
    val target: MutableList<BigFraction>,
    val newLeaving: BigFraction,
    val newEnter: BigFraction,
    val delta: BigFraction,
    val scratch: Array<BigFraction?>,
)

private class PivotValueUpdate(
    val primary: CoordinateUpdate,
    val epsilon: CoordinateUpdate?,
)

// Bounded-variable feasibility simplex with Bland's smallest-index rule on both the leaving and entering choice
// (R. G. Bland, "New finite pivoting rules for the simplex method", Math. Oper. Res. 2(2), 1977,
// https://doi.org/10.1287/moor.2.2.103). Strict sides carry a symbolic infinitesimal as in B. Dutertre and
// L. de Moura, "A fast linear-arithmetic solver for DPLL(T)", CAV 2006, https://doi.org/10.1007/11817963_11.
private class RationalContinuationLane(
    private var input: ExactContinuationInput,
    budget: ContinuationBudget,
    private val admitScalarPeak: (Int) -> Unit,
) {
    private val width = input.total + 1
    private var table: List<List<BigFraction>>
    private var headings: MutableList<Int>
    private val targetHeadings: BooleanArray
    private var seats: MutableList<BigFraction>
    private var seatEpsilon: MutableList<BigFraction>?
    private var statuses: MutableList<ContinuationStatus>
    private var lower: List<BigFraction?>
    private var upper: List<BigFraction?>
    var position = 0
        private set
    private var ordered = false
    private var cachedValues: IncrementalValues? = null
    private val dirtyConflict = BooleanArray(input.m) { true }
    private val dirtyConflictRows = IntArray(input.m) { it }
    private var dirtyConflictHead = 0
    private var dirtyConflictCount = input.m
    private val pivotModifiedRows = IntArray(input.m)
    private val pivotNonZeros = IntArray(width)
    private val pivotUpdatedValues = arrayOfNulls<BigFraction>(input.m)
    private var pivotUpdatedEpsilon: Array<BigFraction?>? = null
    val ready get() = position == input.m && ordered
    private var scalarPeak = 0
    val normalizedScalarPeak get() = scalarPeak

    init {
        budget.step(
            input.m.toLong() * width,
            input.m.toLong() * width * 8L + input.total * 48L + input.m * 17L,
        )
        headings = MutableList(input.m) { input.n + it }
        targetHeadings = BooleanArray(input.total).also { mask ->
            for (column in input.headings) mask[column] = true
        }
        statuses = MutableList(input.total, ::canonical)
        lower = input.lower.map { it?.let { value -> admit(value, budget) } }
        upper = input.upper.map { it?.let { value -> admit(value, budget) } }
        val initial = List(input.m) { row ->
            MutableList(width) { j ->
                when (j) {
                    input.n + row -> BigFraction.ONE
                    width - 1 -> admit(input.rhs[row], budget)
                    else -> BigFraction.ZERO
                }
            }
        }
        for (j in input.columns.indices) {
            for ((row, value) in input.columns[j]) initial[row][j] = admit(value, budget)
        }
        table = initial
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

    fun rebind(input: ExactContinuationInput, budget: ContinuationBudget) {
        budget.step(input.total.toLong() * 6L, input.total * 64L)
        val nextLower = input.lower.map { it?.let { value -> admit(value, budget) } }
        val nextUpper = input.upper.map { it?.let { value -> admit(value, budget) } }
        budget.step()
        if (!ready && input.headings != this.input.headings) {
            targetHeadings.fill(false)
            for (column in input.headings) targetHeadings[column] = true
            position = 0
        }
        this.input = input
        lower = nextLower
        upper = nextUpper
        statuses = MutableList(input.total) { j ->
            val status = statuses[j]
            val next = if (status == ContinuationStatus.BASIC) status else canonical(j)
            val stays = status == ContinuationStatus.UPPER && next == ContinuationStatus.LOWER && input.upper[j] != null
            if (stays) status else next
        }
        seats = MutableList(input.total) { j -> endpoint(j, statuses[j]) }
        seatEpsilon = if (input.hasStrictSides) MutableList(input.total) { endpointEpsilon(it, statuses[it]) } else null
        cachedValues = null
        markAllConflictDirty()
    }

    fun advance(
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
            budget.step()
            ensureNoConflict(budget)?.let { return it }
            val target = input.headings[position]
            if (statuses[target] != ContinuationStatus.BASIC) {
                val row = headings.indices.firstOrNull {
                    budget.step()
                    !targetHeadings[headings[it]] && !table[it][target].isZero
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
        ensureNoConflict(budget)?.let { return it }
        if (!ordered) {
            budget.phase = ContinuationPhase.REPAIR
            budget.step(input.total.toLong(), input.total * 4L + input.m * 32L)
            val rowOf = IntArray(input.total) { -1 }
            for (r in headings.indices) rowOf[headings[r]] = r
            val remaining = headings.filter { !targetHeadings[it] }.sorted().iterator()
            val order = input.headings.map { if (statuses[it] == ContinuationStatus.BASIC) it else remaining.next() }
            table = order.map { table[rowOf[it]] }
            headings = order.toMutableList()
            ordered = true
        }
        budget.phase = ContinuationPhase.FEASIBILITY
        while (true) {
            val current = ensureValues(budget)
            val values = current.primary
            val epsilon = current.epsilon
            val violated = firstViolation(values, epsilon, budget)
            if (violated == null) {
                return LaneResult(
                    materialize(values, epsilon, budget),
                    // Finite strict points need not sit at the original nonbasic endpoints.
                    headings = if (epsilon == null) headings.toList() else null,
                    statuses = if (epsilon == null) statuses.toList() else null,
                )
            }
            val (row, direction) = violated
            val enter = entering(row, direction, budget)
            if (enter == null) return conflict(row, direction, budget)
            beforePivot()
            pivot(row, enter, if (direction > 0) ContinuationStatus.LOWER else ContinuationStatus.UPPER, budget)
            pivoted()
        }
    }

    private fun markAllConflictDirty() {
        dirtyConflict.fill(true)
        for (row in 0 until input.m) dirtyConflictRows[row] = row
        dirtyConflictHead = 0
        dirtyConflictCount = input.m
    }

    private fun markConflictDirty(row: Int) {
        if (dirtyConflict[row]) return
        dirtyConflict[row] = true
        val slot = dirtyConflictHead + dirtyConflictCount
        dirtyConflictRows[if (slot < input.m) slot else slot - input.m] = row
        dirtyConflictCount++
    }

    private fun ensureValues(budget: ContinuationBudget): IncrementalValues {
        cachedValues?.let { return it }
        val nextPrimary = rowValues(seats, budget) { table[it][width - 1] }
        val nextEpsilon = seatEpsilon?.let { epsilon -> rowValues(epsilon, budget) { BigFraction.ZERO } }
        return IncrementalValues(nextPrimary, nextEpsilon).also { cachedValues = it }
    }

    private fun ensureNoConflict(budget: ContinuationBudget): LaneResult? {
        if (dirtyConflictCount == 0) return null
        val current = ensureValues(budget)
        val values = current.primary
        val epsilon = current.epsilon
        while (dirtyConflictCount > 0) {
            budget.step()
            val row = dirtyConflictRows[dirtyConflictHead]
            val direction = violation(row, values, epsilon, budget)
            if (direction != 0 && entering(row, direction, budget) == null) return conflict(row, direction, budget)
            dirtyConflict[row] = false
            dirtyConflictHead++
            if (dirtyConflictHead == input.m) dirtyConflictHead = 0
            dirtyConflictCount--
        }
        return null
    }

    private fun firstViolation(
        values: List<BigFraction>,
        epsilon: List<BigFraction>?,
        budget: ContinuationBudget,
    ): Pair<Int, Int>? {
        var bestRow = -1
        var bestHeading = Int.MAX_VALUE
        var bestDirection = 0
        for (row in headings.indices) {
            budget.step()
            val direction = violation(row, values, epsilon, budget)
            if (direction != 0 && headings[row] < bestHeading) {
                bestRow = row
                bestHeading = headings[row]
                bestDirection = direction
            }
        }
        return if (bestRow >= 0) bestRow to bestDirection else null
    }

    private fun violation(
        row: Int,
        values: List<BigFraction>,
        epsilon: List<BigFraction>?,
        budget: ContinuationBudget,
    ): Int {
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

    private fun compare(a: BigFraction, b: BigFraction, budget: ContinuationBudget): Int {
        budget.preflight(a, b)
        return a.compareTo(b)
    }

    private fun compareValue(
        value: BigFraction,
        epsilon: BigFraction?,
        bound: BigFraction,
        boundEpsilon: BigFraction,
        budget: ContinuationBudget,
    ): Int {
        val comparison = compare(value, bound, budget)
        return if (comparison == 0 && epsilon != null) compare(epsilon, boundEpsilon, budget) else comparison
    }

    private fun entering(row: Int, direction: Int, budget: ContinuationBudget): Int? {
        for (j in 0 until input.total) {
            budget.step()
            if (statuses[j] == ContinuationStatus.BASIC) continue
            val sign = table[row][j].signum()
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

    // Basic columns read off their rows, with every other column at its seat.
    private inline fun rowValues(
        seated: List<BigFraction>,
        budget: ContinuationBudget,
        constant: (Int) -> BigFraction,
    ): MutableList<BigFraction> {
        budget.step(input.total.toLong(), input.total * 12L)
        val active = IntArray(input.total)
        var activeCount = 0
        for (j in 0 until input.total) {
            if (statuses[j] != ContinuationStatus.BASIC && !seated[j].isZero) {
                active[activeCount++] = j
            }
        }
        val result = seated.toMutableList()
        for (row in headings.indices) {
            budget.step()
            var value = constant(row)
            val tableRow = table[row]
            for (k in 0 until activeCount) {
                budget.step()
                val j = active[k]
                val entry = tableRow[j]
                if (!entry.isZero) {
                    value = subtract(value, multiply(entry, seated[j], budget), budget)
                }
            }
            result[headings[row]] = value
        }
        return result
    }

    private fun materialize(
        values: List<BigFraction>,
        epsilon: List<BigFraction>?,
        budget: ContinuationBudget,
    ): List<BigFraction> {
        if (epsilon == null) return values.map { budget.fraction(it) }
        var step = BigFraction.ONE
        for (j in values.indices) {
            budget.step()
            lower[j]?.let {
                step = finiteStep(step, subtract(values[j], it, budget), epsilon[j], input.lowerIsStrict(j), budget)
            }
            upper[j]?.let {
                step = finiteStep(
                    step, subtract(it, values[j], budget), multiply(BigFraction.MINUS_ONE, epsilon[j], budget),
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
            budget.fraction(point)
        }
    }

    private fun finiteStep(
        step: BigFraction,
        slack: BigFraction,
        slope: BigFraction,
        strict: Boolean,
        budget: ContinuationBudget,
    ): BigFraction {
        val sign = compare(slack, BigFraction.ZERO, budget)
        val direction = compare(slope, BigFraction.ZERO, budget)
        if (sign < 0 || (sign == 0 && (direction < 0 || (strict && direction == 0)))) {
            throw ContinuationStop(ContinuationDecline.CANDIDATE)
        }
        if (sign == 0 || direction >= 0) return step
        // Stay below every slack crossing, preserving both strict and closed source sides.
        val crossing = multiply(slack, reciprocal(multiply(BigFraction.MINUS_ONE, slope, budget), budget), budget)
        val limit = multiply(HALF, crossing, budget)
        return if (compare(limit, step, budget) < 0) limit else step
    }

    private fun conflict(row: Int, direction: Int, budget: ContinuationBudget): LaneResult = LaneResult(
        ray = List(input.m) { i ->
            // Transformed logical columns are B^-1 I, including when a logical enters the basis.
            val value = table[row][input.n + i]
            budget.fraction(if (direction > 0) multiply(BigFraction.MINUS_ONE, value, budget) else value)
        },
    )

    // Publish only a complete pivot. Resource failure leaves the previous basis and tableau usable.
    // Published row lists are never mutated, so unmodified rows can be shared across pivots.
    private fun pivot(row: Int, enter: Int, seat: ContinuationStatus, budget: ContinuationBudget) {
        budget.step(input.m.toLong(), input.m.toLong() * 8L)
        val next = table.toMutableList()
        val sourcePivot = table[row]
        val pivotCoeff = sourcePivot[enter]
        val unitPivot = pivotCoeff == BigFraction.ONE
        val inverse = if (unitPivot) BigFraction.ONE else reciprocal(pivotCoeff, budget)
        val pivotRow = if (unitPivot) sourcePivot else scaleRow(sourcePivot, inverse, budget)
        next[row] = pivotRow
        var pivotNonZeroCount = 0
        for (j in 0 until width) {
            if (!pivotRow[j].isZero) pivotNonZeros[pivotNonZeroCount++] = j
        }
        val leaving = headings[row]
        val valueUpdate = prepareValueUpdate(leaving, enter, seat, inverse, budget)
        var modifiedCount = 0
        for (i in headings.indices) {
            budget.step()
            if (i == row) {
                pivotModifiedRows[modifiedCount++] = row
                continue
            }
            val factor = table[i][enter]
            if (factor.isZero) continue
            next[i] = eliminateRow(table[i], pivotRow, pivotNonZeroCount, factor, budget)
            if (valueUpdate != null) {
                stageCoordinate(valueUpdate.primary, i, factor, budget)
                valueUpdate.epsilon?.let { stageCoordinate(it, i, factor, budget) }
            }
            pivotModifiedRows[modifiedCount++] = i
        }
        budget.step()
        seats[leaving] = endpoint(leaving, seat)
        seatEpsilon?.set(leaving, endpointEpsilon(leaving, seat))
        statuses[leaving] = seat
        statuses[enter] = ContinuationStatus.BASIC
        headings[row] = enter
        table = next
        if (valueUpdate != null) {
            publishCoordinate(valueUpdate.primary, leaving, enter, row, modifiedCount)
            valueUpdate.epsilon?.let { publishCoordinate(it, leaving, enter, row, modifiedCount) }
        }
        if (dirtyConflictCount == 0) dirtyConflictHead = 0
        for (k in 0 until modifiedCount) markConflictDirty(pivotModifiedRows[k])
    }

    private fun scaleRow(
        source: List<BigFraction>,
        inverse: BigFraction,
        budget: ContinuationBudget,
    ): List<BigFraction> {
        budget.step(width.toLong(), width.toLong() * 8L)
        if (inverse == BigFraction.MINUS_ONE) {
            return List(width) { j ->
                val entry = source[j]
                if (entry.isZero) BigFraction.ZERO else negate(entry, budget)
            }
        }
        return List(width) { j ->
            val entry = source[j]
            if (entry.isZero) BigFraction.ZERO else multiply(entry, inverse, budget)
        }
    }

    private fun eliminateRow(
        source: List<BigFraction>,
        pivotRow: List<BigFraction>,
        pivotNonZeroCount: Int,
        factor: BigFraction,
        budget: ContinuationBudget,
    ): List<BigFraction> {
        budget.step(width.toLong(), width.toLong() * 8L)
        val updated = source.toMutableList()
        val unitFactor = factor == BigFraction.ONE
        val negUnitFactor = factor == BigFraction.MINUS_ONE
        for (k in 0 until pivotNonZeroCount) {
            val j = pivotNonZeros[k]
            val pivotEntry = pivotRow[j]
            val delta = when {
                unitFactor -> pivotEntry
                negUnitFactor -> negate(pivotEntry, budget)
                pivotEntry == BigFraction.ONE -> factor
                pivotEntry == BigFraction.MINUS_ONE -> negate(factor, budget)
                else -> multiply(factor, pivotEntry, budget)
            }
            val cur = updated[j]
            updated[j] = if (cur.isZero) {
                negate(delta, budget)
            } else {
                subtract(cur, delta, budget)
            }
        }
        return updated
    }

    private fun enteringDelta(
        oldLeaving: BigFraction,
        newLeaving: BigFraction,
        inverse: BigFraction,
        budget: ContinuationBudget,
    ): BigFraction {
        if (oldLeaving === newLeaving) return BigFraction.ZERO
        val diff = subtract(oldLeaving, newLeaving, budget)
        return if (diff.isZero) BigFraction.ZERO else multiply(diff, inverse, budget)
    }

    private fun prepareValueUpdate(
        leaving: Int,
        enter: Int,
        seat: ContinuationStatus,
        inverse: BigFraction,
        budget: ContinuationBudget,
    ): PivotValueUpdate? {
        val current = cachedValues ?: return null
        val newLeaving = endpoint(leaving, seat)
        val delta = enteringDelta(current.primary[leaving], newLeaving, inverse, budget)
        val newEnter = if (delta.isZero) current.primary[enter] else add(current.primary[enter], delta, budget)
        val primary = CoordinateUpdate(current.primary, newLeaving, newEnter, delta, pivotUpdatedValues)
        val epsilonTarget = current.epsilon ?: return PivotValueUpdate(primary, null)
        val newLeavingEps = endpointEpsilon(leaving, seat)
        val deltaEps = enteringDelta(epsilonTarget[leaving], newLeavingEps, inverse, budget)
        val newEnterEps = if (deltaEps.isZero) {
            epsilonTarget[enter]
        } else {
            add(epsilonTarget[enter], deltaEps, budget)
        }
        val epsScratch = pivotUpdatedEpsilon ?: run {
            budget.step(bytes = input.m.toLong() * 8L)
            arrayOfNulls<BigFraction>(input.m).also { pivotUpdatedEpsilon = it }
        }
        return PivotValueUpdate(
            primary,
            CoordinateUpdate(epsilonTarget, newLeavingEps, newEnterEps, deltaEps, epsScratch),
        )
    }

    private fun stageCoordinate(
        update: CoordinateUpdate,
        row: Int,
        factor: BigFraction,
        budget: ContinuationBudget,
    ) {
        if (update.delta.isZero) return
        update.scratch[row] = subtract(update.target[headings[row]], multiply(factor, update.delta, budget), budget)
    }

    private fun publishCoordinate(
        update: CoordinateUpdate,
        leaving: Int,
        enter: Int,
        pivotRow: Int,
        modifiedCount: Int,
    ) {
        update.target[leaving] = update.newLeaving
        update.target[enter] = update.newEnter
        if (update.delta.isZero) return
        for (k in 0 until modifiedCount) {
            val r = pivotModifiedRows[k]
            if (r == pivotRow) continue
            update.scratch[r]?.let { update.target[headings[r]] = it }
            update.scratch[r] = null
        }
    }

    private fun canonical(j: Int): ContinuationStatus = when {
        input.lower[j] != null && input.lower[j] == input.upper[j] -> ContinuationStatus.FIXED
        input.lower[j] != null -> ContinuationStatus.LOWER
        input.upper[j] != null -> ContinuationStatus.UPPER
        else -> ContinuationStatus.FREE
    }

    private fun endpoint(j: Int, status: ContinuationStatus): BigFraction = when (status) {
        ContinuationStatus.LOWER, ContinuationStatus.FIXED -> requireNotNull(lower[j])
        ContinuationStatus.UPPER -> requireNotNull(upper[j])
        else -> BigFraction.ZERO
    }

    private fun lowerEpsilon(j: Int): BigFraction = if (input.lowerIsStrict(j)) BigFraction.ONE else BigFraction.ZERO
    private fun upperEpsilon(j: Int): BigFraction =
        if (input.upperIsStrict(j)) BigFraction.MINUS_ONE else BigFraction.ZERO

    private fun endpointEpsilon(j: Int, status: ContinuationStatus): BigFraction = when (status) {
        ContinuationStatus.LOWER -> lowerEpsilon(j)
        ContinuationStatus.UPPER -> upperEpsilon(j)
        else -> BigFraction.ZERO
    }

    private fun admit(value: BigFraction, budget: ContinuationBudget): BigFraction {
        val bits = budget.chargeFraction(value)
        if (bits > scalarPeak) {
            scalarPeak = bits
            admitScalarPeak(bits)
        }
        return value
    }

    private fun multiply(a: BigFraction, b: BigFraction, budget: ContinuationBudget): BigFraction {
        budget.preflight(a, b)
        return admit(a * b, budget)
    }

    private fun subtract(a: BigFraction, b: BigFraction, budget: ContinuationBudget): BigFraction {
        budget.preflight(a, b)
        return admit(a - b, budget)
    }

    private fun add(a: BigFraction, b: BigFraction, budget: ContinuationBudget): BigFraction {
        budget.preflight(a, b)
        return admit(a + b, budget)
    }

    private fun reciprocal(a: BigFraction, budget: ContinuationBudget): BigFraction {
        budget.preflight(a, a)
        return admit(a.reciprocal(), budget)
    }

    private fun negate(a: BigFraction, budget: ContinuationBudget): BigFraction = admit(a.negated(), budget)

    private companion object {
        val HALF: BigFraction = BigFraction.of(1L, 2L)
    }
}
