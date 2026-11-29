package com.eignex.klause.backtrack

import com.eignex.klause.solver.resources.NodeAllowance

/**
 * A solve-wide decision and local-search allowance, retained across resumes, reseeds and repairs.
 *
 * Decision nodes cost one unit. Local-search instructions cost five quarters of a unit;
 * fractional charges carry across segments. Native engine statistics retain their own units.
 * Zero is an exhausted allowance; a missing budget leaves this currency unlimited.
 *
 * Built-in parallel portfolios partition the remaining allowance into persistent worker quotas.
 * Unused quota is not transferred to another worker. Completed atomic work can overshoot a quota;
 * that work remains charged and cancellation stops later operations at their polling boundaries.
 * Charges use exact atomic counters; concurrent scheduling is not reproducible.
 */
class NodeBudget private constructor(internal val allowance: NodeAllowance) {
    private val window = if (allowance.limit == 4_096L) LongArray(6 * 512) else null
    private var windowSize = 0
    private var forcedPreparationPause = false

    /** Create a solve allowance, including an already exhausted zero allowance. */
    constructor(limit: Long) : this(NodeAllowance(limit))

    /** Decision-node equivalents available to this solve or worker quota. */
    val limit: Long get() = allowance.limit

    /** Completed decision-node equivalents, including cooperative overspend. */
    val spent: Long get() = allowance.spent

    /** Bounded historical IIS diagnostic, serialized after the solve. */
    val diagnosticWindow: String? get() = window?.let { entries ->
        buildString {
            append(windowSize)
            for (index in 0 until minOf(windowSize, entries.size / 6) * 6) {
                append(if (index % 6 == 0) '~' else ',')
                append(entries[index])
            }
        }
    }

    internal fun observe(point: GrantObservation, owner: Long = -1L, detail: Long = -1L, outcome: Long = -1L) {
        val entries = window ?: return
        val offset = windowSize++ * 6
        if (offset >= entries.size) return
        entries[offset] = point.ordinal.toLong()
        entries[offset + 1] = allowance.observedDecisions
        entries[offset + 2] = allowance.observedInstructions
        entries[offset + 3] = owner
        entries[offset + 4] = detail
        entries[offset + 5] = outcome
    }

    internal fun forcePreparationPause(instructions: Long, unpublished: Long): Boolean {
        if (window == null || forcedPreparationPause || unpublished <= 0L) return false
        forcedPreparationPause = true
        observe(GrantObservation.ForcedGreedyRestartPreparationPause, instructions, unpublished)
        return true
    }

    /** Whether completed work has consumed this allowance or a containing allowance. */
    fun exhausted(): Boolean = allowance.exhausted()

    internal fun spend() = allowance.spend()
    internal fun spendMoves(count: Long) = allowance.spendMoves(count)
    internal fun decisionsLeft(): Long = allowance.decisionsLeft()
    internal fun movesLeft(): Long = allowance.movesLeft()

    private var children: List<NodeBudget>? = null

    internal fun quotas(count: Int): List<NodeBudget> = allowance.mapQuotas(count) { quotas ->
        children ?: quotas.map { NodeBudget(it) }.also { children = it }
    }
}

internal enum class GrantObservation {
    PortfolioEnter,
    WorkerAdmitted,
    WorkerOpened,
    WorkerReturned,
    WorkerSettled,
    PortfolioExit,
    AlnsOuterEnter,
    AlnsOuterExit,
    AlnsRepairEnter,
    AlnsRepairExit,
    RepairRebindEnter,
    RepairRebindExit,
    RepairTraversalEnter,
    RepairTraversalExit,
    DecisionStop,
    LocalSearchOffer,
    GreedyRestartPreparationPause,
    GreedyRestartPreparationSettlement,
    ForcedGreedyRestartPreparationPause,
}

internal const val LS_INSTRUCTIONS_PER_WORK: Double =
    com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
