package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveInvocationStats
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStats
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.klause.util.withQuota
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import kotlin.math.abs

/**
 * Tracks presolve work, invocation statistics, and an optional outer work ceiling.
 *
 * The round engine uses [slice] to enforce per-pass deterministic work limits bounded by [remaining].
 * Work charged through tokens handed out by [slice] and [orSpent] lands here via [ExecutionControl.accounting].
 * Elapsed cancellation supplied by callers can stop a pass before its work limit is reached.
 *
 * Presolve runs on one thread, and so does every charge.
 */
class PresolveBudget(
    /** Outer work ceiling for the phase; [Long.MAX_VALUE] leaves the outer ceiling unbounded. */
    val allowance: Long = Long.MAX_VALUE,
) : WorkMeter {
    /** Whether an explicit finite outer ceiling is active on this budget. */
    val isBounded: Boolean get() = allowance < Long.MAX_VALUE
    private var spent = 0L
    private var reserved = 0L
    private var automaticOuterCap: Boolean = allowance == Long.MAX_VALUE
    private var outerSafetyLimit: Long = Long.MAX_VALUE

    @InternalKlauseApi
    var tuning: PresolveTuning = PresolveTuning.DEFAULT

    @InternalKlauseApi
    var activeInvocation: PresolveInvocation? = null
    private val observations = ArrayList<PresolveInvocationStats>()
    private val preparation = ArrayList<PresolvePreparationStats>()

    /** Effective outer work cap in force (explicit allowance or armed automatic safety net), or null if unlimited. */
    internal val effectiveOuterLimit: Long?
        get() = when {
            isBounded -> allowance
            outerSafetyLimit < Long.MAX_VALUE -> outerSafetyLimit
            else -> null
        }

    // Arms the O(1) outer safety net once on automatic budgets; explicit bounded and unlimited budgets ignore it.
    @InternalKlauseApi
    fun armOuterSafetyLimit(entries: Long, effortScale: Double, tuning: PresolveTuning) {
        if (!automaticOuterCap || isBounded || effortScale <= 0.0 || outerSafetyLimit < Long.MAX_VALUE) return
        outerSafetyLimit = tuning.outerSafetyLimit(entries, effortScale)
    }

    @InternalKlauseApi
    fun outerSafetyExhausted(): Boolean = remainingOptionalWork() <= 0L

    private fun remainingOptionalWork(): Long = when {
        isBounded -> remaining()
        outerSafetyLimit < Long.MAX_VALUE -> (outerSafetyLimit - spent).coerceAtLeast(0L)
        else -> Long.MAX_VALUE
    }

    /** Factory for budgets with no outer safety ceiling (per-pass effort caps still apply). */
    companion object {
        /** Create a budget with no outer safety limit; per-pass effort caps remain in effect. */
        fun unlimited(): PresolveBudget = PresolveBudget(Long.MAX_VALUE).apply { automaticOuterCap = false }
    }

    /** Invocation observations in completion order, including nested construction stages. */
    val invocations: List<PresolveInvocationStats> get() = observations.toList()

    /** Preparation operations outside the elective pass catalogue. */
    val preparationStages: List<PresolvePreparationStats> get() = preparation.toList()

    internal fun recordInvocation(observation: PresolveInvocationStats) {
        observations.add(observation)
    }

    internal val lastInvocation: PresolveInvocationStats? get() = observations.lastOrNull()

    // Whether the source lane's last invocation of `pass` already covered `input`, so a finite run of a
    // `PresolvePass.finiteRepeatsSource` pass would repeat it. Completed runs require identical dimensions;
    // work-spending interrupted runs cover minor reductions below `interruptedRerunChangeFraction`.
    internal fun sourceCovers(
        pass: PresolvePass,
        input: PresolveSizeStats,
        allowUnmeasuredOccurrences: Boolean = false,
    ): Boolean {
        if (!pass.finiteRepeatsSource) return false
        if (input.occurrences == null && !allowUnmeasuredOccurrences) return false
        val last = observations.lastOrNull { it.pass == pass.id && it.lane == PresolveLane.SOURCE } ?: return false
        val output = last.output
        val sourceOccurrences = output.occurrences ?: return false
        val inputOccurrences = input.occurrences ?: observations.lastOrNull {
            it.lane == PresolveLane.SOURCE && it.output.occurrences != null
        }?.output?.occurrences ?: return false
        return when {
            last.outcome == PresolveInvocationOutcome.COMPLETE_MISS ||
                (last.outcome == PresolveInvocationOutcome.CHANGED && pass.timing != PresolveTiming.FAST) ->
                sameDimensions(output, sourceOccurrences, input, inputOccurrences)
            last.outcome == PresolveInvocationOutcome.INTERRUPTED && last.work > 0L ->
                withinInterruptedMargin(output, sourceOccurrences, input, inputOccurrences)
            else -> false
        }
    }

    private fun sameDimensions(
        a: PresolveSizeStats,
        aOccurrences: Long,
        b: PresolveSizeStats,
        bOccurrences: Long,
    ): Boolean = aOccurrences == bOccurrences && a.factors == b.factors &&
        a.booleans == b.booleans && a.integers == b.integers && a.reals == b.reals

    private fun withinInterruptedMargin(
        source: PresolveSizeStats,
        sourceOccurrences: Long,
        input: PresolveSizeStats,
        inputOccurrences: Long,
    ): Boolean {
        val delta = abs(source.factors.toLong() - input.factors) + abs(source.booleans.toLong() - input.booleans) +
            abs(source.integers.toLong() - input.integers) + abs(source.reals.toLong() - input.reals)
        val sourceSize = source.factors.toLong() + source.booleans + source.integers + source.reals
        val occDelta = abs(sourceOccurrences - inputOccurrences)
        val fraction = tuning.interruptedRerunChangeFraction
        return (delta == 0L || delta < fraction * sourceSize) &&
            (occDelta == 0L || occDelta < fraction * sourceOccurrences)
    }

    internal fun recordPreparation(observation: PresolvePreparationStats) {
        preparation.add(observation)
    }

    internal fun preparationCancellation(outer: ExecutionControl): ExecutionControl {
        val meter = outer.accounting
        if (meter === nativeMeter || (meter is PreparationWorkMeter && meter.budget === this)) {
            return observeStops(outer)
        }
        val recording = PreparationWorkMeter(this, meter)
        return observeStops(object : ExecutionControl(outer) {
            override fun isCancelled(): Boolean = outer()
            override fun deadline() = outer.deadline()
            override val accounting: WorkMeter? get() = if (activeInvocation != null) recording else outer.accounting
        })
    }

    internal fun recordPreparationWork(units: Long) {
        activeInvocation?.let { it.nativeWork = saturatedSum(it.nativeWork, units) }
    }

    private val nativeMeter = PresolveRootWorkMeter(this)

    /** Model entries used to construct root and probe propagation states across rebuilds. */
    var rootConstructionEntries: Long = 0L
        private set

    /** Native propagation work across root bakes, probes and repairs. */
    var rootPropagationWork: Long = 0L
        private set

    internal fun recordConstruction(entries: Long) {
        rootConstructionEntries = saturatedSum(rootConstructionEntries, entries)
        val units = saturatedMul(entries, ROOT_CONSTRUCTION_WEIGHT)
        activeInvocation?.let { it.rebuildWork = saturatedSum(it.rebuildWork, minOf(units, Long.MAX_VALUE - spent)) }
        charge(units)
    }

    internal fun recordPropagation(units: Long) {
        rootPropagationWork = saturatedSum(rootPropagationWork, units)
        val work = saturatedMul(units, ROOT_PROPAGATION_WEIGHT)
        activeInvocation?.let { it.rebuildWork = saturatedSum(it.rebuildWork, minOf(work, Long.MAX_VALUE - spent)) }
        charge(work)
    }

    /** Round entries across source and finite schedules, including final empty scans. */
    var rounds: Int = 0
        private set

    /** Calls to each scheduled pass, including calls that changed nothing. */
    val passCalls: Map<String, Int> get() = calls.toMap()
    private val calls = HashMap<String, Int>()

    /** Root-bake propagation probes across reseeds and tiers, including repair calls. */
    var probeCalls: Long = 0
        private set

    internal fun recordRound() {
        rounds++
    }

    internal fun recordPass(pass: PresolvePass) {
        calls[pass.id] = (calls[pass.id] ?: 0) + 1
    }

    internal fun recordProbe() {
        probeCalls++
    }

    /** Work units charged so far; may exceed [allowance] by the last charge before a poll noticed. */
    fun spent(): Long = spent

    /** Work units left in the presolve phase; `0` once it is spent. */
    fun remaining(): Long = (allowance - spent).coerceAtLeast(0L)

    override fun charge(units: Long) {
        if (units <= 0L) return
        val charged = minOf(units, Long.MAX_VALUE - spent)
        spent += charged
        activeInvocation?.let { it.work = saturatedSum(it.work, charged) }
    }

    /**
     * A cancellation that fires once [share] units of the currently-remaining budget have been charged, or
     * the whole budget runs out — whichever comes first. Unspent work remains in the budget.
     */
    fun slice(share: Long): ExecutionControl = observeStops(
        Metered((remaining() - share.coerceAtLeast(0L)).coerceAtLeast(0L)),
    )

    // Enforces [cap] bounded by the remaining outer safety limit (explicit allowance, armed automatic safety
    // net, or unbounded under unlimited()), so one pass can never starve the remaining passes.
    @InternalKlauseApi
    fun passSlice(cap: Long, outer: ExecutionControl): ExecutionControl {
        val effectiveCap = minOf(cap.coerceAtLeast(0L), remainingOptionalWork())
        return slice(effectiveCap) or outer
    }

    /**
     * A cancellation that fires when [outer] does or the whole budget is spent. Work charged through it
     * lands here, whatever meter [outer] carries, and it keeps [outer]'s deadline.
     */
    fun orSpent(outer: ExecutionControl): ExecutionControl {
        if (
            outer is StopObserver && outer.budget === this && (outer.token as? Metered) ?.budget === this) return outer
        return observeStops(Metered( 0L, outer,
        ))
    }

    internal fun observeStops(token: ExecutionControl): ExecutionControl =
        if (token is StopObserver && token.budget === this) token else StopObserver(this, token)

    private class StopObserver(val budget: PresolveBudget, val token: ExecutionControl) : ExecutionControl(token) {
        override val containingStop get() = token
        override fun isCancelled(): Boolean = token().also { stopped ->
            if (stopped) budget.activeInvocation?.interrupted = true
        }
        override fun nonQuotaCancelled(): Boolean = token.nonQuotaCancelled()

        override fun deadline() = token.deadline()
        override val accounting get() = token.accounting
        override val admission get() = admissionFrom(token)
    }

    private inner class Metered(private val floor: Long, private val outer: ExecutionControl =
        ExecutionControl.Never) : ExecutionControl(outer), ArithmeticWorkSource {
        val budget get() = this@PresolveBudget
        override val containingStop get() = outer
        override fun isCancelled(): Boolean = exhausted || outer()
        override fun nonQuotaCancelled(): Boolean = outer.nonQuotaCancelled()

        override fun deadline() = outer.deadline()

        override val accounting: WorkMeter get() = nativeMeter
        private val remainingInSlice get() = (remaining() - floor).coerceAtLeast(0L)
        private val available get() = (remainingInSlice - reserved).coerceAtLeast(0L)
        override val quotaOwner: Any get() = budget
        override val quotaRemaining get() = remainingInSlice
        override val quotaAvailable get() = available
        override val exhausted get() = remaining() <= floor
        override fun reserve(maximum: Int): WorkReservation? {
            require(maximum > 0)
            val granted = minOf(maximum.toLong(), available).toInt()
            if (granted == 0) return null
            reserved += granted
            return WorkReservation(granted) { used ->
                reserved -= granted
                budget.charge(used.toLong())
            }
        }
        override val admission: ArithmeticWorkSource get() {
            val containing = outer.admission
            return if (containing?.quotaOwner === budget) withQuota(containing) else this
        }
    }
}

private class PresolveRootWorkMeter(val budget: PresolveBudget) : RootWorkMeter {
    override fun charge(units: Long) = budget.charge(units)
    override fun construction(entries: Long) = budget.recordConstruction(entries)
    override fun propagation(units: Long) = budget.recordPropagation(units)
}

private class PreparationWorkMeter(val budget: PresolveBudget, private val outer: WorkMeter?) : RootWorkMeter {
    override fun charge(units: Long) {
        budget.recordPreparationWork(units)
        outer?.charge(units)
    }

    override fun construction(entries: Long) {
        budget.recordPreparationWork(entries)
        (outer as? RootWorkMeter)?.construction(entries)
    }

    override fun propagation(units: Long) {
        budget.recordPreparationWork(units)
        (outer as? RootWorkMeter)?.propagation(units)
    }
}

internal fun ExecutionControl.recordPresolveProbe() {
    presolveBudget()?.recordProbe()
}

private fun saturatedSum(total: Long, units: Long): Long =
    saturatedAdd(total, units.coerceAtLeast(0L))

@InternalKlauseApi
fun ExecutionControl.presolveBudget(): PresolveBudget? = when (val meter = accounting) {
    is PresolveRootWorkMeter -> meter.budget
    is PreparationWorkMeter -> meter.budget
    else -> null
}
