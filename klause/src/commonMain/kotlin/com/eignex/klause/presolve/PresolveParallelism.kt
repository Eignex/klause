package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope

internal class PresolveParallelism(val width: Int) {
    var batches = 0L
        private set

    fun <T> run(lanes: Int = width, body: (PresolveTeam) -> T): T = executionScope(minOf(width, lanes)) { scope ->
        body(PresolveTeam(scope) { batches++ })
    }
}

internal class PresolveTeam(private val scope: ExecutionScope, private val record: () -> Unit) {
    val width: Int get() = scope.parallelism

    // Only the coordinator writes the parent meter, including when a worker throws.
    fun <T> map(count: Int, control: ExecutionControl, action: (Int, ExecutionControl) -> T): List<T> {
        require(count in 1..width)
        val parent = checkNotNull(control.presolveBudget())
        val available = control.admission?.takeIf { it.quotaOwner === parent }?.quotaAvailable
            ?: parent.remaining()
        val budgets = Array(count) { index ->
            val share = available / count + if (index < available % count) 1L else 0L
            PresolveBudget(share).also { it.tuning = parent.tuning }
        }
        val results = arrayOfNulls<Any>(count)
        val stopped = ExecutionControl { scope.isCancelled || control.nonQuotaCancelled() }
        record()
        try {
            scope.forkJoin(count) { index ->
                results[index] = action(index, budgets[index].orSpent(stopped))
            }
        } finally {
            budgets.forEach { control.charge(it.spent()) }
        }
        @Suppress("UNCHECKED_CAST")
        return results.asList() as List<T>
    }
}

internal inline fun <T> PresolveBudget?.withPresolveLanes(cores: Int, prepare: () -> T): T {
    if (this == null || cores <= 1 || parallelism != null) return prepare()
    parallelism = PresolveParallelism(cores)
    return try {
        prepare()
    } finally {
        parallelism = null
    }
}
