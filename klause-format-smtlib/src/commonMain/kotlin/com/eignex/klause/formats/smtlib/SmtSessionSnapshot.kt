package com.eignex.klause.formats.smtlib

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.solver.resources.NodeBudget

/** An independent command snapshot, including the assumptions of a single session query. */
class SmtSessionSnapshot internal constructor(
    internal val commands: List<SExpr>,
    private val nodeShare: Long? = null,
    internal val incrementalCheck: SmtIncrementalCheck? = null,
) {
    private var parent: NodeBudget? = null
    private var share: NodeBudget? = null

    // Whether this snapshot carries an active persistent incremental check.
    @InternalKlauseApi
    val isIncremental: Boolean get() = incrementalCheck != null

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

    /** Wrap the captured commands as an immutable [SmtLibDocument] for budgeted preparation. */
    fun parse(semanticOverrides: SemanticOverrides = SemanticOverrides()): SmtLibDocument =
        SmtLib.parseCommands(commands, semanticOverrides, incrementalCheck)
}
