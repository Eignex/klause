package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.solver.resources.rootConstructionEntries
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

/**
 * The presolve phase's remaining work allowance, and the means to hand each pass a slice of it.
 *
 * The round engine uses [remaining] to select a per-pass allowance. [slice] binds
 * that allowance's stop, work sink and serial admission to an [ExecutionControl].
 *
 * The allowance is counted in deterministic work units that each pass [charge]s where it polls its
 * cancellation. Elapsed cancellation supplied by callers can stop a pass before its work allowance
 * is spent. The tokens [slice] and [orSpent] hand out carry this budget's native-work adapter as their
 * [ExecutionControl.accounting], so work charged through them lands here without the budget being threaded
 * beside the token.
 *
 * Each budget has one writer. Concurrent passes charge private grants that the coordinator
 * settles against the containing allowance after joining the passes.
 */
class PresolveBudget(
    /** Work units the phase may spend in all. */
    val allowance: Long,
) : WorkMeter {
    private var spent = 0L
    private var reserved = 0L
    internal var tuning: PresolveTuning = PresolveTuning.DEFAULT
    internal var activeInvocation: PresolveInvocation? = null
    private val observations = ArrayList<PresolveInvocationStats>()
    private val preparation = ArrayList<PresolvePreparationStats>()
    private var entryFactors: Array<Factor>? = null
    private var cachedFactorEntries = FactorEntries(0L, 0L)
    private var nativeRootFactors: Array<Factor>? = null
    private var cachedNativeRootEntries = FactorEntries(0L, 0L)

    /** Invocation observations in completion order, including nested construction stages. */
    val invocations: List<PresolveInvocationStats> get() = observations.toList()

    /** Preparation operations outside the elective pass catalogue. */
    val preparationStages: List<PresolvePreparationStats> get() = preparation.toList()

    /** Factors visited solely to compute aggregate entry size, across model revisions. */
    var entrySizeVisits: Long = 0L
        private set

    internal fun entryUnits(factors: Array<Factor>, token: ExecutionControl): Long? {
        if (entryFactors !== factors) {
            val available = token.admission?.takeIf { it.quotaOwner === this }?.quotaAvailable ?: remaining()
            if (factors.size.toLong() >= available) return null
            entrySizeVisits = saturatedSum(entrySizeVisits, factors.size.toLong())
            cachedFactorEntries = measureFactorEntries(factors)
            entryFactors = factors
            charge(factors.size.toLong())
        }
        return cachedFactorEntries.units
    }

    internal fun recordInvocation(observation: PresolveInvocationStats) {
        observations.add(observation)
    }

    internal val lastInvocation: PresolveInvocationStats? get() = observations.lastOrNull()

    // Whether the source lane's last invocation of `pass` completed over a model of `input`'s dimensions, so a
    // finite run of a `PresolvePass.finiteRepeatsSource` pass would repeat it. A reduction counts as completed
    // too, above `PresolveTiming.FAST`: the round engine never reruns a costly pass for its own change alone.
    internal fun sourceCovers(
        pass: PresolvePass,
        input: PresolveSizeStats,
        allowUnmeasuredOccurrences: Boolean = false,
    ): Boolean {
        if (!pass.finiteRepeatsSource) return false
        if (input.occurrences == null && !allowUnmeasuredOccurrences) return false
        val last = observations.lastOrNull { it.pass == pass.id && it.lane == PresolveLane.SOURCE } ?: return false
        val completed = last.outcome == PresolveInvocationOutcome.COMPLETE_MISS ||
            (last.outcome == PresolveInvocationOutcome.CHANGED && pass.timing != PresolveTiming.FAST)
        if (!completed) return false
        val output = last.output
        if (output.occurrences == null) return false
        val occurrencesMatch = if (input.occurrences != null) {
            output.occurrences == input.occurrences
        } else {
            observations.lastOrNull {
                it.lane == PresolveLane.SOURCE && it.output.occurrences != null
            }?.output?.occurrences == output.occurrences
        }
        return occurrencesMatch && output.factors == input.factors &&
            output.booleans == input.booleans && output.integers == input.integers && output.reals == input.reals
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

    internal fun admitsRootConstruction(
        problem: Problem,
        token: ExecutionControl,
        nativeWatches: Boolean = false,
    ): Boolean {
        val quota = token.admission?.takeIf { it.quotaOwner === this }
        fun available(): Long = quota?.quotaAvailable ?: remaining()

        val minimumEntries = problem.rootConstructionEntries(problem.numFactors.toLong())
        if (minimumEntries > available() / ROOT_CONSTRUCTION_WEIGHT) return false
        val mayUseNative = nativeWatches && problem.numBoolVars > 0 && problem.numIntVars == 0 &&
            problem.numRealVars == 0
        val factors = when {
            entryFactors === problem.factors -> cachedFactorEntries
            nativeRootFactors === problem.factors -> cachedNativeRootEntries
            else -> {
                charge(problem.numFactors.toLong())
                if (!mayUseNative) {
                    val units = problem.factors.size.toLong() +
                        problem.factors.sumOf { factor ->
                            if (factor is Clause && !factor.tautological) {
                                factor.literals.size.toLong()
                            } else {
                                factor.structuralKeyWeight.toLong()
                            }
                        }
                    FactorEntries(units, 0L)
                } else {
                    measureFactorEntries(problem.factors).also {
                        cachedNativeRootEntries = it
                        nativeRootFactors = problem.factors
                    }
                }
            }
        }
        val entries = problem.rootConstructionEntries(factors.units)
        val credit = available()
        if (entries > credit / ROOT_CONSTRUCTION_WEIGHT) return false
        val propagationCredit = credit - entries * ROOT_CONSTRUCTION_WEIGHT
        return !mayUseNative || factors.nativeWatches <= propagationCredit / ROOT_PROPAGATION_WEIGHT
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

    // The coordinator owns all accounting. A discarded pass still consumed its grant, but its
    // deductions and invocation history must not suppress a future visit on the published model.
    internal fun settlePass(child: PresolveBudget, retainObservations: Boolean = false) {
        val active = activeInvocation
        if (retainObservations) activeInvocation = null
        try {
            val before = spent
            recordConstruction(child.rootConstructionEntries)
            recordPropagation(child.rootPropagationWork)
            charge(child.spent() - (spent - before))
            probeCalls = saturatedSum(probeCalls, child.probeCalls)
            entrySizeVisits = saturatedSum(entrySizeVisits, child.entrySizeVisits)
            if (retainObservations) {
                observations.addAll(child.observations)
                preparation.addAll(child.preparation)
            }
        } finally {
            activeInvocation = active
        }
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
     * the whole budget runs out — whichever comes first. A pass that finishes early simply leaves the
     * unspent remainder in the pool, so the next slice is taken from a larger base rather than a fixed
     * quantum.
     */
    fun slice(share: Long): ExecutionControl = observeStops(sliceWithoutStopObservation(share))

    // An optional child can report its own stop while its containing preparation continues.
    internal fun sliceWithoutStopObservation(share: Long): ExecutionControl =
        Metered((remaining() - share.coerceAtLeast(0L)).coerceAtLeast(0L))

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
        ExecutionControl.Never) : ExecutionControl(outer) {
        val budget get() = this@PresolveBudget
        override val containingStop get() = outer
        override fun isCancelled(): Boolean = remaining() <= floor || outer()
        override fun nonQuotaCancelled(): Boolean = outer.nonQuotaCancelled()

        override fun deadline() = outer.deadline()

        override val accounting: WorkMeter get() = nativeMeter
        private val source: ArithmeticWorkSource = object : ArithmeticWorkSource {
            override val quotaOwner: Any get() = this@PresolveBudget
            override val quotaRemaining get() = (remaining() - floor).coerceAtLeast(0L)
            override val quotaAvailable get() = (quotaRemaining - reserved).coerceAtLeast(0L)
            override val exhausted get() = remaining() <= floor
            override fun reserve(maximum: Int): WorkReservation? {
                require(maximum > 0)
                val available = quotaAvailable
                val granted = minOf(maximum.toLong(), available).toInt()
                if (granted == 0) return null
                reserved += granted
                return WorkReservation(granted) { used ->
                    reserved -= granted
                    charge(used.toLong())
                }
            }
        }
        override val admission: ArithmeticWorkSource get() {
            val containing = outer.admission
            return if (containing?.quotaOwner === this@PresolveBudget) source.withQuota(containing) else source
        }
    }
}

internal class FactorEntries(val units: Long, val nativeWatches: Long)

internal fun measureFactorEntries(factors: Array<Factor>): FactorEntries {
    var units = factors.size.toLong()
    var watchPostings = 0L
    var allClauses = true
    for (factor in factors) {
        if (factor is Clause) {
            units += if (!factor.tautological) factor.literals.size else factor.boolVars.size
            if (factor.literals.size != 1) watchPostings += 2L
        } else {
            units += factor.structuralKeyWeight
            allClauses = false
        }
    }
    // The native constructor reserves both postings for each non-unit clause before entering BCP.
    return FactorEntries(units, if (allClauses) watchPostings else 0L)
}

private class PresolveRootWorkMeter(val budget: PresolveBudget) : RootWorkMeter {
    override fun charge(units: Long) = budget.charge(units)
    override fun construction(entries: Long) = budget.recordConstruction(entries)
    override fun propagation(units: Long) = budget.recordPropagation(units)

    override fun admitsNativeConstruction(problem: Problem, token: ExecutionControl): Boolean =
        budget.admitsRootConstruction(problem, token, nativeWatches = true).also { admitted ->
            if (!admitted) budget.activeInvocation?.interrupted = true
        }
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

internal fun ExecutionControl.presolveBudget(): PresolveBudget? = when (val meter = accounting) {
    is PresolveRootWorkMeter -> meter.budget
    is PreparationWorkMeter -> meter.budget
    else -> null
}
