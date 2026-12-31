package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration
import kotlin.time.TimeSource

/** Explicit execution inputs: a stop predicate and an independent accounting sink. */
open class ExecutionControl(
    /** Stop predicate evaluated at execution checkpoints. */
    cancellationPredicate: Cancellation = Cancellation.Never,
    /** Accounting owner; charging it never evaluates [cancellationPredicate]. */
    accounting: WorkMeter? = null,
) {
    private val initialPredicate = if (cancellationPredicate === Cancellation.Never) null else cancellationPredicate
    private val initialAccounting = accounting
    private var accountingOwner: ExecutionControl? = null

    /** Explicitly bound work sink, independent of stop observation. */
    open val accounting: WorkMeter? get() = accountingOwner?.accounting ?: initialAccounting

    @InternalKlauseApi
    open val admission: ArithmeticWorkSource? get() = accountingOwner?.admission

    @InternalKlauseApi
    open val workScheduled: Boolean get() = accountingOwner?.workScheduled ?: false

    @InternalKlauseApi
    fun admissionFrom(owner: ExecutionControl): ArithmeticWorkSource? = owner.admission

    @InternalKlauseApi
    open val stopPolling: StopPolling? get() = accountingOwner?.stopPolling

    // The phase whose elapsed ceiling this control observes.
    @InternalKlauseApi
    open val phaseCeiling: PhaseCeiling? get() = accountingOwner?.phaseCeiling

    @InternalKlauseApi
    open val containingStop: ExecutionControl? get() = null

    /** Retain an explicitly selected owner's accounting while adapting its stop predicate. */
    constructor(owner: ExecutionControl) : this() {
        accountingOwner = owner
    }

    /** Bind accounting to [owner] without changing this control's stop predicate. */
    fun withAccounting(owner: ExecutionControl): ExecutionControl = AccountingExecutionControl(this, owner)

    /** Observe the live stop predicate. */
    open fun isCancelled(): Boolean = accountingOwner?.invoke() ?: initialPredicate?.isCancelled() ?: false

    @InternalKlauseApi
    open fun nonQuotaCancelled(): Boolean = isCancelled()

    // Number of checkpoints this control can pass without polling a live limit or meter.
    @InternalKlauseApi
    open fun unmeteredSteps(): Int = 0

    @InternalKlauseApi
    open fun consumeUnmeteredSteps(steps: Int): Unit = Unit

    /** Observe the live stop predicate. */
    @Suppress("NOTHING_TO_INLINE") // Keep callable forwarding out of bounded C1 inlining depth.
    inline operator fun invoke(): Boolean = this !== Never && isCancelled()

    /** Current containing deadline, when one is supplied. */
    open fun deadline(): ComparableTimeMark? = accountingOwner?.deadline() ?: initialPredicate?.deadline()

    /** Record completed accounting without evaluating the stop predicate. */
    @Suppress("NOTHING_TO_INLINE") // Hot callers bind the sink without a forwarding method.
    inline fun charge(units: Long) {
        accounting?.charge(units)
    }

    // The charge lands first, so a stop that reads the meter sees the work it is asked about.
    @InternalKlauseApi
    fun stoppedAfter(units: Long = 1L): Boolean {
        charge(units)
        return this()
    }

    // Hot loops share one worker countdown across nested operations.
    @InternalKlauseApi
    @Suppress("NOTHING_TO_INLINE")
    inline fun pollStop(work: Int = 1): Boolean {
        if (this === Never) return false
        val polling = stopPolling
        return (polling == null || polling.due(work)) && isCancelled()
    }

    /** Add a stop condition while retaining this execution's accounting owner. */
    infix fun or(other: ExecutionControl): ExecutionControl {
        if (other === Never) return this
        if (this === Never && (other is PredicateExecutionControl || other is DeadlineExecutionControl)) return other
        return OrExecutionControl(this, other)
    }

    // Scope plumbing can retain a containing stop without attaching its complete predicate sequence again.
    // Explicit repetition within either sequence is preserved, as are independent quota and polling owners.
    @InternalKlauseApi
    fun includingStop(other: ExecutionControl): ExecutionControl {
        if (this === other || other === ExecutionControl.Never) return this
        if (other.admission != null || (other.workScheduled && !workScheduled) ||
            (other.stopPolling != null && other.stopPolling !== stopPolling)
        ) {
            return this or other
        }
        val end = deadline()
        val otherEnd = other.deadline()
        val deadlineCovered = otherEnd == null || (end != null && sameSourceNoLaterThan(end, otherEnd))
        val own = stopRoot(this)
        val containing = stopRoot(other)
        if (deadlineCovered && containsStop(own, containing)) return this
        if ((end == null || (otherEnd != null && sameSourceNoLaterThan(otherEnd, end))) &&
            workScheduled == other.workScheduled && stopPolling === other.stopPolling && containsStop(containing, own)
        ) {
            return other.withAccounting(this)
        }
        val predicates = (own as? OrExecutionControl)?.predicates ?: arrayOf(own)
        val required = (containing as? OrExecutionControl)?.predicates ?: arrayOf(containing)
        val count = required.size
        for (overlap in minOf(predicates.size, count) downTo 1) {
            val start = predicates.size - overlap
            if (!(0 until overlap).all { containsStop(predicates[start + it], required[it]) }) continue
            var joined = this
            for (index in overlap until count) joined = joined or required[index]
            val joinedEnd = joined.deadline()
            if (otherEnd == null || (joinedEnd != null && sameSourceNoLaterThan(joinedEnd, otherEnd))) return joined
        }
        return this or other
    }

    private val lifetimeScope: ScopedCancellation? get() = unboundStopControl() as? ScopedCancellation

    @InternalKlauseApi
    fun lifetimeCancellation(): ExecutionControl = lifetimeScope?.lifetime ?: Never

    @InternalKlauseApi
    fun forInvocation(invocation: ExecutionControl): ExecutionControl {
        val scope = lifetimeScope ?: return invocation
        val owner = if (invocation.accounting != null) invocation else scope.owner
        return ScopedCancellation(invocation, scope.lifetime, owner)
    }

    @InternalKlauseApi
    fun withLifetime(lifetime: ExecutionControl): ExecutionControl {
        val scope = lifetimeScope
        val invocation = scope?.invocation ?: this
        val owner = if (accounting != null) scope?.owner ?: this else lifetime
        val retained = (scope?.lifetime ?: Never).withAccounting(owner) or lifetime
        return ScopedCancellation(invocation, retained, owner)
    }

    @InternalKlauseApi
    fun ensureBoundedPolling(): ExecutionControl = if (stopPolling == null) withBoundedPolling() else this

    @InternalKlauseApi
    fun encodingPreparationScope(): ExecutionControl =
        if (this is EncodingPreparationCancellation) this else EncodingPreparationCancellation(this)

    // Polling the parent before its scope can consume a transient stop without latching it.
    @InternalKlauseApi
    fun withPreparationStop(stop: ExecutionControl): ExecutionControl =
        if (this === stop || (stop is EncodingPreparationCancellation && this === stop.containingStop)) stop
        else this or stop

    // Count direct charges alone, or include settlements from admitted arithmetic work.
    @InternalKlauseApi
    fun counting(record: (Long) -> Unit): ExecutionControl = CountingControl(this, record, includeAdmitted = false)

    @InternalKlauseApi
    fun countingAdmitted(record: (Long) -> Unit): ExecutionControl =
        CountingControl(this, record, includeAdmitted = true)

    /** Require both stop conditions, retaining this execution's accounting owner. */
    infix fun and(other: ExecutionControl): ExecutionControl {
        val owner = this
        return object : ExecutionControl() {
            override val accounting get() = owner.accounting
            override val admission get() = admissionFrom(owner)
            override val workScheduled get() = owner.workScheduled || other.workScheduled
            override fun isCancelled(): Boolean = owner() && other()
            override fun nonQuotaCancelled(): Boolean = owner.nonQuotaCancelled() && other.nonQuotaCancelled()
        }
    }

    /** Bound execution to a fraction of its remaining deadline. */
    fun shorten(fraction: Double): ExecutionControl {
        require(fraction in 0.0..1.0)
        val end = deadline() ?: return this
        // Read on the deadline's own time source, which need not be the monotonic clock.
        val remaining = -end.elapsedNow()
        if (remaining <= Duration.ZERO || remaining.isInfinite()) return this
        return this or until(end - remaining * (1.0 - fraction))
    }

    /** Standard execution controls. */
    companion object {
        /** Execution without cancellation or accounting. */
        val Never = ExecutionControl()

        /** Execution stopped at [deadline]. */
        fun until(deadline: ComparableTimeMark): ExecutionControl = when (val predicate =
            Cancellation.until(deadline)) {
            is MonotonicDeadline -> MonotonicDeadlineExecutionControl(deadline, predicate)
            else -> GenericDeadlineExecutionControl(deadline, predicate)
        }

        /**
         * Execution of one phase of a run, stopped at [deadline]. The deadline moves later by the time the run spends
         * outside the phase, such as solving one independent block before it prepares the next.
         */
        fun phaseUntil(deadline: ComparableTimeMark): ExecutionControl = PhaseCeiling(deadline)

        /** Execution stopped after [duration]. */
        fun after(duration: Duration): ExecutionControl = until(TimeSource.Monotonic.markNow() + duration)

        /**
         * Execution driven by charged work, keeping [emergencyStop] as an emergency stop while hiding
         * its deadline from worker policy.
         */
        fun workScheduled(emergencyStop: ExecutionControl = Never): ExecutionControl {
            if (emergencyStop.workScheduled && emergencyStop.deadline() == null) return emergencyStop
            return object : ExecutionControl(emergencyStop) {
                override val workScheduled = true
                override fun deadline(): ComparableTimeMark? = null
                override val phaseCeiling: PhaseCeiling? get() = null
            }
        }
    }
}

private class AccountingExecutionControl(val stop: ExecutionControl, owner: ExecutionControl) :
    ExecutionControl(
        owner,
    ) {
    override fun isCancelled(): Boolean = stop()
    override fun nonQuotaCancelled(): Boolean = stop.nonQuotaCancelled()
    override val stopPolling get() = stop.stopPolling
    override val phaseCeiling get() = stop.phaseCeiling
    override val admission: ArithmeticWorkSource? get() {
        val selected = super.admission ?: return null
        val identity = selected.quotaOwner ?: return selected
        val observed = stop.admission
        return if (observed?.quotaOwner === identity) {
            selected.withQuota(observed)
        } else {
            selected
        }
    }
    override fun deadline() = stop.deadline()
    override val workScheduled get() = stop.workScheduled
}

private class OrExecutionControl(owner: ExecutionControl, private val other: ExecutionControl) :
    ExecutionControl(owner) {
    val predicates: Array<ExecutionControl> = combineStops(owner, other)
    private val end = earlierDeadline(owner.deadline(), other.deadline())
    override val admission: ArithmeticWorkSource? get() {
        val selected = super.admission ?: return null
        val identity = selected.quotaOwner ?: return selected
        var bound: ArithmeticWorkSource? = null
        var remaining = selected.quotaRemaining
        val attached = other.admission
        val attachedCredit = if (attached?.quotaOwner === identity) attached.quotaRemaining else null
        if (attachedCredit != null && (remaining == null || attachedCredit < remaining)) {
            remaining = attachedCredit
            bound = attached
        }
        for (predicate in predicates) {
            val observed = predicate.admission ?: continue
            if (observed.quotaOwner !== identity) continue
            val credit = observed.quotaRemaining ?: continue
            if (remaining == null || credit < remaining) {
                remaining = credit
                bound = observed
            }
        }
        return if (bound == null) selected else selected.withQuota(bound)
    }
    override val workScheduled = owner.workScheduled || other.workScheduled
    override fun deadline() = if (phaseCeiling == null) end else earlierDeadline(super.deadline(), other.deadline())
    override val stopPolling get() = super.stopPolling ?: other.stopPolling
    override val phaseCeiling = super.phaseCeiling ?: other.phaseCeiling
    override fun isCancelled(): Boolean {
        for (predicate in predicates) if (predicate()) return true
        return false
    }
    override fun nonQuotaCancelled(): Boolean {
        for (predicate in predicates) if (predicate.nonQuotaCancelled()) return true
        return false
    }
}

@InternalKlauseApi
fun earlierDeadline(first: ComparableTimeMark?, second: ComparableTimeMark?): ComparableTimeMark? = when {
    first == null -> second
    second == null -> first
    first is TimeSource.Monotonic.ValueTimeMark && second is TimeSource.Monotonic.ValueTimeMark ->
        if (first <= second) first else second
    else -> if (-first.elapsedNow() <= -second.elapsedNow()) first else second
}

private fun sameSourceNoLaterThan(first: ComparableTimeMark, second: ComparableTimeMark): Boolean =
    first === second || (
        first is TimeSource.Monotonic.ValueTimeMark && second is TimeSource.Monotonic.ValueTimeMark &&
            first <= second
        )

private fun stopRoot(control: ExecutionControl): ExecutionControl {
    var root = control
    while (root is AccountingExecutionControl) root = root.stop
    return root
}

private fun containsStop(control: ExecutionControl, required: ExecutionControl): Boolean {
    var current = stopRoot(control)
    while (current !== required) {
        val predicates = (current as? OrExecutionControl)?.predicates
        if (predicates != null) {
            val sequence = (required as? OrExecutionControl)?.predicates
                ?: return predicates.any { containsStop(it, required) }
            for (start in 0..predicates.size - sequence.size) {
                if (sequence.indices.all { containsStop(predicates[start + it], sequence[it]) }) return true
            }
            return false
        }
        current = current.containingStop?.let(::stopRoot) ?: return false
    }
    return true
}

private fun combineStops(owner: ExecutionControl, other: ExecutionControl): Array<ExecutionControl> {
    val left = stopRoot(owner)
    val right = stopRoot(other)
    val first = (left as? OrExecutionControl)?.predicates
    val second = (right as? OrExecutionControl)?.predicates
    val firstSize = first?.size ?: if (left === ExecutionControl.Never) 0 else 1
    val secondSize = second?.size ?: if (right === ExecutionControl.Never) 0 else 1
    val last = first?.lastOrNull() ?: left
    val next = second?.firstOrNull() ?: right
    val merge = firstSize > 0 && secondSize > 0 &&
        last is MonotonicDeadlineExecutionControl && next is MonotonicDeadlineExecutionControl
    return Array(firstSize + secondSize - if (merge) 1 else 0) { index ->
        if (merge && index == firstSize - 1) {
            if (last.end <= next.end) {
                last
            } else {
                next
            }
        } else if (index < firstSize) {
            first?.get(index) ?: left
        } else {
            second?.get(index - firstSize + if (merge) 1 else 0) ?: right
        }
    }
}

/** Construct execution controls from a stop predicate without an accounting owner. */
fun ExecutionControl(cancelled: () -> Boolean): ExecutionControl = PredicateExecutionControl(cancelled)

internal class PredicateExecutionControl(
    private val cancelled: () -> Boolean,
    private val deadlineOf: () -> ComparableTimeMark? = { null },
    private val scheduledOf: () -> Boolean = { false },
    private val pollingOf: () -> StopPolling? = { null },
) : ExecutionControl() {
    override fun isCancelled(): Boolean = cancelled()
    override fun deadline() = deadlineOf()
    override val workScheduled get() = scheduledOf()
    override val stopPolling get() = pollingOf()
}

private abstract class DeadlineExecutionControl(val end: ComparableTimeMark) : ExecutionControl() {
    override fun deadline(): ComparableTimeMark = end
}

private class MonotonicDeadlineExecutionControl(end: ComparableTimeMark, private val predicate: MonotonicDeadline) :
    DeadlineExecutionControl(end) {
    override fun isCancelled(): Boolean = predicate.isCancelled()
}

private class GenericDeadlineExecutionControl(end: ComparableTimeMark, private val predicate: Cancellation) :
    DeadlineExecutionControl(end) {
    override fun isCancelled(): Boolean = predicate.isCancelled()
}

private class ScopedCancellation(
    val invocation: ExecutionControl,
    val lifetime: ExecutionControl,
    val owner: ExecutionControl,
) : ExecutionControl(owner) {
    override val stopPolling get() = invocation.stopPolling ?: lifetime.stopPolling
    override val workScheduled: Boolean get() = invocation.workScheduled || lifetime.workScheduled
    override fun isCancelled(): Boolean = lifetime() || invocation()
    override fun deadline(): ComparableTimeMark? = earlierDeadline(lifetime.deadline(), invocation.deadline())
}
