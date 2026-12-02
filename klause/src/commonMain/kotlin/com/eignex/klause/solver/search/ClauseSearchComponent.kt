package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.util.collections.IntArrayList

/**
 * Boolean clauses hosted by the shared session rather than by a frontend-specific search loop.
 *
 * The clauses live in a [WatchedClauseStore], so a falsified literal wakes only the clauses
 * watching it. CP's watched-clause implementation remains
 * its specialised finite-domain mechanism; open and hybrid component sets use this one. Its clause is
 * both the propagation and the conflict explanation.
 */
class ClauseSearchComponent(clauses: Iterable<Clause>) :
    SearchComponent,
    ClauseWatchHost {
    private val store = WatchedClauseStore()
    private val sourceClauses = clauses.map(Clause::literals)

    /** Literals whose falsification has not been propagated through the watch index yet. */
    private val pending = IntArrayList()
    private var active: SearchContext? = null
    private var unitsPending = false

    override fun initialize(context: SearchContext): ComponentResult = withContext(context) {
        val probe = (context as? SearchSession)?.rootCensus
        var literalsChecked = 0
        val valid = probe.measure("clauseValidation") {
            sourceClauses.none { clause ->
                clause.any {
                    if (probe != null) literalsChecked++
                    context.atomLiteral(SearchDecision.Bool(it)) == null
                }
            }
        }
        probe?.checkpoint?.invoke("clauseValidation.after")
        if (!valid) return@withContext ComponentResult.Indeterminate
        var admitted = 0
        var attached = 0
        try {
            for (literals in sourceClauses) {
                val index = probe.measure("clauseAdd") { store.add(literals.copyOf(), lbd = literals.size) }
                if (index < 0) continue
                admitted++
                val result = probe.measure("clauseAttach") { store.attach(index, this) }
                if (result !is ComponentResult.Consistent) return@withContext result
                attached++
            }
            probe?.checkpoint?.invoke("clauseAttach.after")
            probe.measure("clauseDrain") { drain() }
        } finally {
            if (probe != null) {
                println("CLAUSE_ROOT clauses=${sourceClauses.size} literals=$literalsChecked " +
                    "admitted=$admitted attached=$attached")
            }
        }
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

    /**
     * Watch preference among falsified literals is a level order, which this component cannot see.
     * A constant is sound: it only costs a watch move that a level-aware choice would have avoided.
     */
    override fun levelOf(literal: Int): Int = 0

    override fun implied(clause: Int, literal: Int): ComponentResult {
        val result = session().imply(literal, store.explanationOf(clause))
        // The session delivers an implication to every component except the one that made it, so this
        // component queues its own consequences.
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
