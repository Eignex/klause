package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl

/** Why an exact search operation could not finish; none of these causes proves exhaustion. */
enum class SearchStopCause {
    /** The invocation deadline expired. */
    Timeout,

    /** The invocation or lifetime token was cancelled. */
    Cancelled,

    /** The containing native work allowance was spent. */
    WorkAllowance,

    /** The containing complete-check allowance was spent. */
    CheckAllowance,

    /** The containing decision allowance was spent. */
    DecisionAllowance,

    /** A policy-owned operation allowance expired before its containing invocation. */
    OperationAllowance,

    /** The component could not represent or certify the residual exactly. */
    RepresentationDecline,
}

/** Policy-owned accounting in native units, shared across every operation of its containing scope. */
interface SearchExecutionAccounting {
    /** Whether a further decision may enter its native owner. */
    fun canCommitDecision(): Boolean = true

    /** Charge one committed decision, without converting its native currency in search. */
    fun recordDecision(decision: SearchDecision): Boolean = true

    /** Charge one committed Boolean literal decision without boxing into [SearchDecision.Bool]. */
    fun recordBooleanDecision(literal: Int): Boolean = recordDecision(SearchDecision.Bool(literal))

    /** Charge one admitted complete check. */
    fun consumeCheck(): Boolean = true

    /** The containing native allowance has been exhausted. */
    val exhausted: Boolean get() = false

    /** Native reason for refusing an event; adapters can distinguish their own check and decision limits. */
    val stopCause: SearchStopCause? get() = if (exhausted) SearchStopCause.WorkAllowance else null

    /** Unmetered accounting. */
    data object Unlimited : SearchExecutionAccounting {
        override fun recordBooleanDecision(literal: Int): Boolean = true
    }
}

/** Execution services available to components and alternate coordinators through [SearchContext]. */
interface SearchExecutionControls : SearchExecutionAccounting {
    /** Invocation token, retaining its deadline and caller work meter. */
    val cancellation: ExecutionControl

    /** Most recent unresolved stop, with containing cancellation and work limits taking precedence. */
    override val stopCause: SearchStopCause?

    /** Select a native operation allowance without renewing the containing allowance. */
    fun operationAllowance(parent: ExecutionControl): ExecutionControl = parent.shorten(0.5)

    /** Report a stopped or declined operation. */
    fun reportStop(cause: SearchStopCause)

    /** Begin a traversal without renewing any native allowance owned by its containing scope. */
    fun beginTraversal() = beginOperation()

    /** Begin another component operation; containing allowance stops remain owned by their scope. */
    fun beginOperation()
}

/** Injects caller cancellation, native accounting and policy-owned operation allowances. */
class SearchExecutionControlAdapter(
    override val cancellation: ExecutionControl = ExecutionControl.Never,
    private val accounting: SearchExecutionAccounting = SearchExecutionAccounting.Unlimited,
    private val allowance: (ExecutionControl) -> ExecutionControl = halfRemainingDeadline,
) : SearchExecutionControls {
    private var cause: SearchStopCause? = null

    override val exhausted: Boolean get() = accounting.exhausted

    override val stopCause: SearchStopCause? get() {
        val nativeCause = accounting.stopCause
        return when {
            cancellation.deadline()?.hasPassedNow() == true -> SearchStopCause.Timeout
            nativeCause.isAllowance -> nativeCause
            cause.isAllowance -> cause
            cancellation() -> SearchStopCause.Cancelled
            else -> nativeCause ?: cause
        }
    }

    override fun canCommitDecision(): Boolean = accounting.canCommitDecision().also {
        if (!it) reportStop(accounting.stopCause ?: SearchStopCause.DecisionAllowance)
    }

    override fun recordDecision(decision: SearchDecision): Boolean = accounting.recordDecision(decision).also {
        if (!it) reportStop(accounting.stopCause ?: SearchStopCause.DecisionAllowance)
    }

    override fun recordBooleanDecision(literal: Int): Boolean = accounting.recordBooleanDecision(literal).also {
        if (!it) reportStop(accounting.stopCause ?: SearchStopCause.DecisionAllowance)
    }

    override fun consumeCheck(): Boolean = accounting.consumeCheck().also {
        if (!it) reportStop(accounting.stopCause ?: SearchStopCause.CheckAllowance)
    }

    override fun operationAllowance(parent: ExecutionControl): ExecutionControl = allowance(parent)

    internal val usesDefaultAllowance: Boolean get() = allowance === halfRemainingDeadline
    internal val hasUnlimitedAccounting: Boolean get() = accounting === SearchExecutionAccounting.Unlimited

    override fun reportStop(cause: SearchStopCause) {
        if ((
                this.cause == SearchStopCause.WorkAllowance || this.cause == SearchStopCause.CheckAllowance ||
                    this.cause == SearchStopCause.DecisionAllowance
                ) &&
            (cause == SearchStopCause.OperationAllowance || cause == SearchStopCause.RepresentationDecline)
        ) {
            return
        }
        this.cause = cause
    }

    override fun beginTraversal() {
        if (cause == SearchStopCause.DecisionAllowance) cause = null
        beginOperation()
    }

    override fun beginOperation() {
        if (cause == SearchStopCause.OperationAllowance || cause == SearchStopCause.RepresentationDecline) cause = null
    }

    internal fun clearQueryStop() {
        cause = null
    }
}

// The default allowance only shortens its parent's deadline. Other implementations may stop on anything.
internal val SearchExecutionControls.allowanceSharesDeadline: Boolean
    get() = this is SearchExecutionControlAdapter && usesDefaultAllowance

// A session binds its controls before search. Custom contexts may change them between checkpoints.
internal val SearchContext.hasUnlimitedNativeAccounting: Boolean
    get() = this is SearchSession &&
        (executionControls as? SearchExecutionControlAdapter)?.hasUnlimitedAccounting == true

private val halfRemainingDeadline: (ExecutionControl) -> ExecutionControl = { it.shorten(0.5) }

private val SearchStopCause?.isAllowance: Boolean get() = when (this) {
    SearchStopCause.WorkAllowance, SearchStopCause.CheckAllowance,
    SearchStopCause.DecisionAllowance, SearchStopCause.OperationAllowance, -> true
    else -> false
}
