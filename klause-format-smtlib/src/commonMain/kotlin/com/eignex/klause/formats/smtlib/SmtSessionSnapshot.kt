package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.Cancellation

/** An independent command snapshot, including the assumptions of a single session query. */
class SmtSessionSnapshot internal constructor(
    internal val commands: List<SExpr>,
    private val nodeShare: Long? = null,
    // Ran on these commands already and goes on beside the lowered source.
    private val session: SmtLiveSession? = null,
) {
    // Read before a portfolio goes on with the session.
    private val openingCounts = session?.counts
    private val opening = session?.opening

    private var parent: NodeBudget? = null
    private var share: NodeBudget? = null

    // Whether the solve ended on its own share while the containing allowance could still fund more.
    internal val truncated: Boolean get() = share?.exhausted() == true && parent?.exhausted() != true

    /**
     * The node allowance for solving this snapshot, drawn from [parent]. A snapshot that competes with others for
     * the same query gets a share, which the session raises when it ran out; any other gets [parent] itself.
     */
    fun nodeBudget(parent: NodeBudget?): NodeBudget? {
        val limit = nodeShare ?: return parent
        this.parent = parent
        return (parent?.trackedChild(limit) ?: NodeBudget(limit)).also { share = it }
    }

    /**
     * Stops once a session on these commands holds an answer of its own, which the solve of this snapshot cannot
     * improve. Null when no such session runs.
     */
    val settled: Cancellation? get() = session?.let { running -> Cancellation { running.isSettled } }

    /** What a session on these commands spent before this snapshot was handed out, which no other statistic counts. */
    val openingStatistics: List<Pair<String, String>>
        get() {
            val counts = openingCounts ?: return emptyList()
            val advance = opening ?: return emptyList()
            return listOf(
                "openingMs" to (advance.nanos / 1_000_000L).toString(),
                "openingNodes" to counts.decisions.toString(),
                "openingFailures" to counts.conflicts.toString(),
                "openingRestarts" to counts.restarts.toString(),
                "openingLearned" to counts.learned.toString(),
            )
        }

    /** Wrap the captured commands as an immutable [SmtLibDocument] for budgeted preparation. */
    fun parse(semanticOverrides: SemanticOverrides = SemanticOverrides()): SmtLibDocument =
        SmtLib.parseCommands(commands, semanticOverrides, session)
}
