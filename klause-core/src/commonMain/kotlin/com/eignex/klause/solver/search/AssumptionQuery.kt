package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// One query under temporary Boolean assumptions, advanced until it pauses or reaches a verdict. A paused query keeps
// its trail, so the session serves no other query until this one closes. Closing retracts to the root and learns the
// clause that refuted the assumptions there.
@InternalKlauseApi
class AssumptionQuery(
    private val session: SearchSession,
    private val assumptions: IntArray,
    private val openRun: () -> SearchRun,
) : AutoCloseable {
    private val pushedAssumptions = IntArrayList(assumptions.size)
    private val assumptionSet = IntHashSet()
    private var assumptionLevel = 0
    private var traversal: SearchRun? = null
    private var refutation: IntArray? = null
    private var verdict: AssumptionSearchResult? = null
    private var closed = false

    init {
        check(session.bindingTop == 0) { "assumption solving requires no active repair binding" }
    }

    // Null when the traversal paused.
    fun next(): AssumptionSearchResult? {
        verdict?.let { return it }
        check(!closed) { "assumption query is closed" }
        var paused = false
        try {
            val active = traversal ?: run {
                assertAssumptions()?.let { early ->
                    verdict = early
                    return early
                }
                assumptionLevel = session.decisionLevel
                session.queryRootConflict = null
                openRun().also { traversal = it }
            }
            verdict = advance(active)
            paused = verdict == null
            return verdict
        } finally {
            if (!paused) close()
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        session.queryRootConflict = null
        session.popTo(0)
        refutation?.let { session.learn(SearchExplanation(it)) }
    }

    private fun assertAssumptions(): AssumptionSearchResult? {
        session.popTo(0)
        when (session.propagate()) {
            ComponentResult.Consistent -> Unit
            is ComponentResult.Conflict -> return AssumptionSearchResult.Unsatisfiable(IntArray(0))
            ComponentResult.Indeterminate -> return AssumptionSearchResult.Indeterminate
        }
        for (lit in assumptions) assumptionSet.add(lit)
        for (index in assumptions.indices) {
            if ((index and SEARCH_SCAN_POLL_MASK) == 0 && session.cancelled()) {
                return AssumptionSearchResult.Indeterminate
            }
            val lit = assumptions[index]
            if (!session.acceptsBooleanLiteral(lit)) return AssumptionSearchResult.Indeterminate
            val current = session.boolValue(lit ushr 1)
            if (current == ((lit and 1) == 0)) continue
            if (current != null) return contradicted(lit)
            val pushed = session.push(SearchDecision.Bool(lit))
            if (pushed == ComponentResult.Indeterminate) return AssumptionSearchResult.Indeterminate
            if (session.lastPushCreatedLevel()) pushedAssumptions.add(lit)
            if (pushed is ComponentResult.Conflict) {
                return refuted(extractCoreClause(pushed.explanation, protectedLiteral = -1)) {
                    pushedAssumptions.toIntArray()
                }
            }
        }
        return null
    }

    private fun advance(run: SearchRun): AssumptionSearchResult? = when (val event = run.next()) {
        is SearchRunEvent.Satisfied -> AssumptionSearchResult.Satisfied(event.model)
        SearchRunEvent.Paused -> null
        is SearchRunEvent.Indeterminate -> AssumptionSearchResult.Indeterminate
        SearchRunEvent.Exhausted -> {
            val rootConflict = session.queryRootConflict
            val coreClause = if (rootConflict != null && session.decisionLevel == assumptionLevel) {
                extractCoreClause(rootConflict, protectedLiteral = -1)
            } else {
                null
            }
            refuted(coreClause) { pushedAssumptions.toIntArray() }
        }
    }

    // The assumption [lit] is false under the ones asserted before it.
    private fun contradicted(lit: Int): AssumptionSearchResult {
        if (session.levelOf(lit) == 0) return AssumptionSearchResult.Unsatisfiable(intArrayOf(lit))
        val negated = lit xor 1
        if (negated in assumptionSet) return AssumptionSearchResult.Unsatisfiable(intArrayOf(negated, lit))
        val reason = session.reasonOf(lit ushr 1, negated)
        val coreClause = extractCoreClause(reason, protectedLiteral = negated)
        return refuted(coreClause) { pushedAssumptions.toIntArray() + lit }
    }

    private fun refuted(coreClause: IntArray?, fallback: () -> IntArray): AssumptionSearchResult {
        if (coreClause == null) {
            return if (session.cancelled()) AssumptionSearchResult.Indeterminate
            else AssumptionSearchResult.Unsatisfiable(fallback())
        }
        refutation = coreClause
        return AssumptionSearchResult.Unsatisfiable(IntArray(coreClause.size) { coreClause[it] xor 1 })
    }

    // Resolves [explanation] back to the assumption decisions. Null when a reason is missing or the query was stopped.
    private fun extractCoreClause(explanation: SearchExplanation?, protectedLiteral: Int): IntArray? {
        val raw = session.namedExplanation(explanation)?.literals ?: return null
        val pushedVars = IntHashSet(pushedAssumptions.size)
        for (i in 0 until pushedAssumptions.size) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && session.cancelled()) return null
            pushedVars.add(pushedAssumptions[i] ushr 1)
        }
        val clause = IntHashSet(raw.size)
        var toResolve = 0
        for (i in raw.indices) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && session.cancelled()) return null
            val added = addCoreLiteral(raw[i], protectedLiteral, clause, pushedVars)
            if (added < 0) return null
            toResolve += added
        }
        if (toResolve > 0 && session.decisionLevel > 0) {
            val boolTrail = session.trail.boolTrail
            var steps = 0
            for (position in boolTrail.size - 1 downTo session.trail.levelStart(1)) {
                if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && session.cancelled()) return null
                val assignedLit = boolTrail[position]
                val falsified = assignedLit xor 1
                if (falsified == protectedLiteral || !clause.contains(falsified)) continue
                val variable = assignedLit ushr 1
                if (variable in pushedVars) continue
                val reason = session.reasonOf(variable, assignedLit) ?: return null
                val delta = resolveCoreLiteral(clause, reason.literals, falsified, protectedLiteral, pushedVars)
                if (delta == Int.MIN_VALUE) return null
                toResolve += delta
                if (toResolve == 0) break
            }
        }
        if (toResolve != 0) return null
        return materializeCoreClause(clause, protectedLiteral, pushedVars)
    }

    // Returns 1 for a new unresolved non-assumption literal, 0 when skipped or already present, or -1 if invalid.
    private fun addCoreLiteral(
        literal: Int,
        protectedLiteral: Int,
        clause: IntHashSet,
        pushedVars: IntHashSet,
    ): Int {
        if (literal == protectedLiteral) {
            if (clause.contains(literal xor 1)) return -1
            clause.add(literal)
            return 0
        }
        if (!session.isFalseLiteral(literal)) return -1
        if (session.levelOf(literal) == 0) return 0
        if (clause.contains(literal xor 1)) return -1
        return if (clause.add(literal) && (literal ushr 1) !in pushedVars) 1 else 0
    }

    // Resolves [pivot] out of [clause] using [reason]; returns the net unresolved-count delta or Int.MIN_VALUE.
    private fun resolveCoreLiteral(
        clause: IntHashSet,
        reason: IntArray,
        pivot: Int,
        protectedLiteral: Int,
        pushedVars: IntHashSet,
    ): Int {
        val complement = pivot xor 1
        var hasComplement = false
        var delta = -1
        clause.remove(pivot)
        for (i in reason.indices) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && session.cancelled()) return Int.MIN_VALUE
            val literal = reason[i]
            if (literal == complement) {
                hasComplement = true
                continue
            }
            if (literal == pivot) return Int.MIN_VALUE
            val added = addCoreLiteral(literal, protectedLiteral, clause, pushedVars)
            if (added < 0) return Int.MIN_VALUE
            delta += added
        }
        return if (hasComplement) delta else Int.MIN_VALUE
    }

    private fun materializeCoreClause(clause: IntHashSet, protectedLiteral: Int, pushedVars: IntHashSet): IntArray? {
        val out = IntArrayList(clause.size)
        for (i in 0 until pushedAssumptions.size) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && session.cancelled()) return null
            val negated = pushedAssumptions[i] xor 1
            if (clause.contains(negated)) out.add(negated)
        }
        if (protectedLiteral >= 0 && clause.contains(protectedLiteral) && (protectedLiteral ushr 1) !in pushedVars) {
            if ((protectedLiteral xor 1) !in assumptionSet) return null
            out.add(protectedLiteral)
        }
        return if (out.size == clause.size) out.toIntArray() else null
    }
}
