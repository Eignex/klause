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
    private val diagnosticPhases = if (allowance.limit == 4_096L) ArrayList<String>(16) else null
    private var diagnosticPhaseCount = 0

    /** Create a solve allowance, including an already exhausted zero allowance. */
    constructor(limit: Long) : this(NodeAllowance(limit))

    /** Decision-node equivalents available to this solve or worker quota. */
    val limit: Long get() = allowance.limit

    /** Completed decision-node equivalents, including cooperative overspend. */
    val spent: Long get() = allowance.spent

    /** Observed phase boundaries for the single-lane fixed-grant diagnostic. */
    val phaseDiagnostic: String?
        get() = diagnosticPhases?.joinToString("~", prefix = "$diagnosticPhaseCount~")

    internal fun diagnosticPhaseStart(): Long? = diagnosticPhases?.let { spent }

    internal fun recordDiagnosticPhase(label: String, before: Long?, work: Long? = null) {
        if (before == null) return
        val phases = diagnosticPhases ?: return
        val after = spent
        if (work == null && (after < limit || before == after)) return
        diagnosticPhaseCount++
        if (phases.size < 16) phases += "$label,$before,$after,${work ?: -1L}"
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

internal const val LS_INSTRUCTIONS_PER_WORK: Double =
    com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
