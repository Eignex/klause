package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.attachedFactorProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.concurrent.Mutex

@InternalKlauseApi
class LocalSearchPreparation private constructor(
    private val problem: Problem,
    private val domains: Array<IntDomain>?,
    private val lock: Mutex,
    val shareable: Boolean,
    prepare: (ExecutionControl) -> Iterator<LocalSearchProblem?>,
) {
    // The cursor can migrate between workers. Keep only the batch count under the lock, never an arm's token.
    private var visits = 0L
    private val batchControl = ExecutionControl(accounting = WorkMeter { visits += it })
    private var steps: Iterator<LocalSearchProblem?>? = prepare(batchControl)

    constructor(
        problem: Problem,
        domains: Array<IntDomain>?,
        lock: Mutex = Mutex(),
        selection: PreparedFactorProjections? = problem.attachedFactorProjections(),
    ) : this(
        problem, domains, lock, selection == null || selection.builtInScoring,
        { LocalSearchProblem.preparation(problem, domains, selection, it) },
    )

    private var completed: LocalSearchProblem? = null
    private var failure: Throwable? = null

    fun matchesDomains(expected: Array<IntDomain>): Boolean =
        if (domains == null) expected.isEmpty() else domains === expected || domains.contentEquals(expected)

    // The built-in ratchet appends one scorer over the same source factors and move domains.
    fun withObjectiveBound(base: Problem, overlay: LocalSearchModel): LocalSearchPreparation? {
        if (problem !== base || !matchesDomains(overlay.domains) || !shareable ||
            overlay.selection?.builtInScoring == false
        ) return null
        return LocalSearchPreparation(
            overlay.problem, overlay.domains, Mutex(), false,
            { batch ->
                LocalSearchProblem.objectiveBoundPreparation(overlay, batch) {
                    lock.withLock { completed ?: advance(batch.accounting) }
                }
            },
        )
    }

    fun get(cancellation: ExecutionControl, work: WorkMeter? = cancellation.accounting): LocalSearchProblem? {
        while (true) {
            // A bounded batch holds the lock; no suspended arm owns it or exposes unfinished indexes.
            val result = lock.withLock {
                completed ?: if (cancellation()) null else advance(work)
            }
            if (result != null || cancellation()) return result
        }
    }

    @Suppress("TooGenericExceptionCaught") // Any throwable escaping the iterator leaves it unusable.
    private fun advance(work: WorkMeter?): LocalSearchProblem? {
        failure?.let { throw it }
        val iterator = checkNotNull(steps)
        val result = try {
            iterator.next()
        } catch (cause: Throwable) {
            failure = cause
            steps = null
            throw cause
        } finally {
            val completedVisits = visits
            visits = 0L
            if (completedVisits > 0) work?.charge(completedVisits)
        }
        completed = result
        return result
    }
}
