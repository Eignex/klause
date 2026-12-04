package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.util.PrimaryWorkerStage
import com.eignex.klause.util.measurePrimaryWorkerCost
import com.eignex.util.collections.IntArrayList

/**
 * Boolean clauses hosted by the shared session in a [WatchedClauseStore], used by open and hybrid
 * component sets. Each clause is both its propagation reason and its conflict explanation.
 */
class ClauseSearchComponent(clauses: Iterable<Clause>) :
    SearchComponent,
    ClauseWatchHost {
    private val store = WatchedClauseStore()
    private val sourceClauses = clauses.map(Clause::literals)

    // Falsified literals not yet propagated through the watch index.
    private val pending = IntArrayList()
    private var active: SearchContext? = null
    private var unitsPending = false

    override fun initialize(context: SearchContext): ComponentResult =
        measurePrimaryWorkerCost(PrimaryWorkerStage.CLAUSE_INITIALIZE) { initializeClauses(context) }

    private fun initializeClauses(context: SearchContext): ComponentResult = withContext(context) {
        if (sourceClauses.any { clause -> clause.any { context.atomLiteral(SearchDecision.Bool(it)) == null } }) {
            return@withContext ComponentResult.Indeterminate
        }
        for (literals in sourceClauses) {
            val index = store.add(literals.copyOf(), lbd = literals.size)
            if (index < 0) continue
            val result = store.attach(index, this)
            if (result !is ComponentResult.Consistent) return@withContext result
        }
        drain()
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
        // root, where a rebuilt seed can unassign its literal without any retraction at all.
        if (unitsPending || context.decisionLevel == 0) {
            unitsPending = false
            val units = store.propagateUnits(this)
            if (units !is ComponentResult.Consistent) {
                unitsPending = true
                return@withContext units
            }
        }
        drain()
    }

    override fun retract(decisionLevel: Int) {
        // Draining is synchronous, so anything still queued was interrupted by a conflict at the level
        // being left, and the retraction unassigns exactly those literals.
        pending.clear()
        unitsPending = true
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
