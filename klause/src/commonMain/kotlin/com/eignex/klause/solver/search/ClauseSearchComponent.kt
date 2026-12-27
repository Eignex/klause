package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.util.collections.IntArrayList

/**
 * Boolean clauses hosted by the shared session in a [WatchedClauseStore], used by open and hybrid
 * component sets. Each clause is both its propagation reason and its conflict explanation.
 */
class ClauseSearchComponent(clauses: Iterable<Clause>) :
    SearchComponent,
    ClauseWatchHost {
    private var store = WatchedClauseStore(initialClauses = 1, initialLiterals = 1)
    private var sourceClauses: Iterable<Clause>? = clauses

    // Falsified literals not yet propagated through the watch index.
    private val pending = IntArrayList()
    private var active: SearchContext? = null
    private var unitsPending = false
    private var settledUnitsPrefix: SearchTrail.PremisePrefix? = null

    override fun initialize(context: SearchContext): ComponentResult = withContext(context) {
        val raw = sourceClauses ?: return@withContext ComponentResult.Consistent
        val clauses = raw as? Collection<Clause> ?: raw.toList().also { sourceClauses = it }
        val session = context as? SearchSession
        var clauseCount = 0
        var totalLiterals = 0L
        var maxLiteral = -1
        for (clause in clauses) {
            if ((clauseCount and CLAUSE_INSTALL_POLL_MASK) == 0 && context.cancelled()) {
                return@withContext ComponentResult.Indeterminate
            }
            val literals = clause.literals
            for (literal in literals) {
                val accepted = if (session != null) {
                    session.acceptsBooleanLiteral(literal)
                } else {
                    context.atomLiteral(SearchDecision.Bool(literal)) != null
                }
                if (!accepted) return@withContext ComponentResult.Indeterminate
                if (literal > maxLiteral) maxLiteral = literal
            }
            if (literals.isNotEmpty()) {
                clauseCount++
                totalLiterals += literals.size
            }
        }
        if (clauseCount == 0) {
            sourceClauses = null
            return@withContext ComponentResult.Consistent
        }
        val result = installClauses(clauses, context, clauseCount, totalLiterals, maxLiteral)
        if (result is ComponentResult.Consistent) sourceClauses = null
        result
    }

    private fun installClauses(
        clauses: Collection<Clause>,
        context: SearchContext,
        clauseCount: Int,
        totalLiterals: Long,
        maxLiteral: Int,
    ): ComponentResult {
        val denseCapacity = if (
            maxLiteral >= 0 &&
            maxLiteral < MAX_DENSE_CLAUSE_LITERAL &&
            maxLiteral.toLong() <= clauseCount.toLong() * 4L + 1024L
        ) {
            maxLiteral + 1
        } else {
            0
        }
        val packed = WatchedClauseStore(
            initialClauses = clauseCount,
            initialLiterals = minOf(totalLiterals, Int.MAX_VALUE.toLong()).toInt(),
            denseLiteralCapacity = denseCapacity,
        )
        store = packed
        pending.clear()
        unitsPending = false
        settledUnitsPrefix = null
        var installed = 0
        for (clause in clauses) {
            if ((installed and CLAUSE_INSTALL_POLL_MASK) == 0 && context.cancelled()) {
                return ComponentResult.Indeterminate
            }
            val literals = clause.literals
            val index = packed.add(literals)
            if (index < 0) continue
            installed++
            val result = packed.attach(index, this)
            if (result !is ComponentResult.Consistent) return result
        }
        return drain()
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (decision !is SearchDecision.Bool) return ComponentResult.Consistent
        return withContext(context) {
            pending.add(decision.literal xor 1)
            drain()
        }
    }

    override fun propagate(context: SearchContext): ComponentResult = withContext(context) {
        // A unit clause is woken by no assignment, so it is re-examined after a retraction and at the
        // root when the trail prefix from the last root unit pass is no longer retained.
        val session = context as? SearchSession
        val unitsSettled = settledUnitsPrefix?.let { session != null && session.retainsPremise(it) } == true
        if (!unitsSettled && (unitsPending || context.decisionLevel == 0)) {
            unitsPending = false
            val units = store.propagateUnits(this, context::cancelled)
            if (units !is ComponentResult.Consistent) {
                unitsPending = true
                return@withContext units
            }
            if (sourceClauses == null) {
                settledUnitsPrefix = session?.takeIf { it.decisionLevel == 0 }?.premisePrefix()
            }
        }
        drain()
    }

    override fun check(context: SearchContext): ComponentCheck =
        if (sourceClauses != null) ComponentCheck.Indeterminate else ComponentCheck.Feasible

    override fun retract(decisionLevel: Int) {
        // Draining is synchronous, so anything still queued was interrupted by a conflict at the level
        // being left, and the retraction unassigns exactly those literals.
        pending.clear()
        val settled = settledUnitsPrefix
        if (settled == null || decisionLevel < settled.level) {
            settledUnitsPrefix = null
            unitsPending = true
        }
    }

    override fun truth(literal: Int): Boolean? {
        val value = session().boolValue(literal ushr 1) ?: return null
        return value == (literal and 1 == 0)
    }

    // This component cannot see levels. A constant is sound; it only costs extra watch moves.
    override fun levelOf(literal: Int): Int = 0

    override fun implied(clause: Int, literal: Int): ComponentResult {
        val result = session().imply(literal, store.explanationOf(clause))
        // The session does not deliver an implication back to the component that made it.
        if (result is ComponentResult.Consistent) pending.add(literal xor 1)
        return result
    }

    override fun conflicted(clause: Int): ComponentResult = ComponentResult.Conflict(store.explanationOf(clause))

    private fun session(): SearchContext =
        requireNotNull(active) { "clause propagation ran outside a session callback" }

    private fun drain(): ComponentResult {
        while (!pending.isEmpty()) {
            val falsified = pending[pending.size - 1]
            pending.truncateTo(pending.size - 1)
            val result = store.propagate(falsified, this)
            if (result !is ComponentResult.Consistent) return result
        }
        return ComponentResult.Consistent
    }

    private inline fun withContext(context: SearchContext, body: () -> ComponentResult): ComponentResult {
        val previous = active
        active = context
        val result = body()
        active = previous
        return result
    }
}
