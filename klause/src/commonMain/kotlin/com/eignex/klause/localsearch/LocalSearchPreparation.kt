package com.eignex.klause.localsearch

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex

internal class LocalSearchPreparation private constructor(
    private val problem: Problem,
    private val domains: Array<IntDomain>?,
    private val lock: Mutex,
    val shareable: Boolean,
    private var steps: Iterator<LocalSearchProblem?>?,
) {
    constructor(
        problem: Problem,
        domains: Array<IntDomain>?,
        lock: Mutex = Mutex(),
        selection: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
    ) : this(
        problem, domains, lock, selection == null || selection.builtInScoring,
        LocalSearchProblem.preparation(problem, domains, selection),
    )

    private var completed: LocalSearchProblem? = null
    private var failure: Throwable? = null

    fun matchesDomains(expected: Array<IntDomain>): Boolean =
        if (domains == null) expected.isEmpty() else domains === expected || domains.contentEquals(expected)

    // The built-in ratchet appends one scorer over the same source factors and move domains.
    fun withObjectiveBound(base: BakedProblem, overlay: LocalSearchModel): LocalSearchPreparation? {
        if (problem !== base || !matchesDomains(overlay.domains) || !shareable ||
            overlay.selection?.builtInScoring == false
        ) return null
        return LocalSearchPreparation(
            overlay.problem, overlay.domains, Mutex(), false,
            LocalSearchProblem.objectiveBoundPreparation(overlay) { lock.withLock { completed ?: advance() } },
        )
    }

    fun get(cancellation: ExecutionControl): LocalSearchProblem? {
        while (true) {
            // A bounded batch holds the lock; no suspended arm owns it or exposes unfinished indexes.
            val result = lock.withLock {
                completed ?: if (cancellation()) null else advance()
            }
            if (result != null || cancellation()) return result
        }
    }

    @Suppress("TooGenericExceptionCaught") // Any throwable escaping the iterator leaves it unusable.
    private fun advance(): LocalSearchProblem? {
        failure?.let { throw it }
        val iterator = checkNotNull(steps)
        val result = try {
            iterator.next()
        } catch (cause: Throwable) {
            failure = cause
            steps = null
            throw cause
        }
        completed = result
        return result
    }
}
