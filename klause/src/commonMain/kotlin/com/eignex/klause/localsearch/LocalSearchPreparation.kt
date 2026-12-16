package com.eignex.klause.localsearch

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex

internal class LocalSearchPreparation(
    problem: Problem,
    domains: Array<IntDomain>?,
    private val lock: Mutex = Mutex(),
    selection: PreparedFactorProjections? = (problem as? BakedProblem)?.factorProjections,
) {
    val shareable: Boolean = selection == null || selection.builtInScoring
    private var steps: Iterator<LocalSearchProblem?>? = LocalSearchProblem.preparation(problem, domains, selection)
    private var completed: LocalSearchProblem? = null
    private var failure: Throwable? = null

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
        if (result != null) steps = null
        return result
    }
}
