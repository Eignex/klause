package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.yieldWorker
import com.eignex.util.concurrent.AtomicCells
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.Mutex

// Only the submitting lane calls next and commit. A task stays outstanding from admission through
// publication, including time in either queue. No lane waits for a helper that has not started.
internal class PassQueue<T : Any>(private val scope: ExecutionScope, stop: ExecutionControl) {
    private val lock = Mutex(true)
    private val closed = AtomicCells.newLong()
    private val ready = ArrayDeque<T>()
    private val done = ArrayDeque<T>()
    private val deadline = stop.deadline()
    private val workerStop = ExecutionControl {
        closed.load() != 0L || scope.isCancelled || deadline?.hasPassedNow() == true
    }

    fun run(
        stopped: () -> Boolean,
        next: () -> T?,
        short: (T) -> Boolean,
        first: (T) -> Boolean = { false },
        analyze: (T, ExecutionControl) -> Unit,
        commit: (T) -> Unit,
        abandon: (T) -> Unit,
    ) {
        val outstanding = mutableSetOf<T>()
        var initial: T? = null
        fun fill(starting: Boolean = false) {
            while (outstanding.size < scope.parallelism && !stopped()) {
                val task = next() ?: break
                check(outstanding.add(task))
                if (starting && initial == null && first(task)) {
                    initial = task
                } else {
                    lock.withLock { ready.addLast(task) }
                }
            }
        }

        fun worker() {
            while (!workerStop()) {
                val task = lock.withLock { ready.removeFirstOrNull() }
                if (task == null) {
                    yieldWorker()
                } else {
                    analyze(task, workerStop)
                    lock.withLock { done.addLast(task) }
                }
            }
        }

        fun coordinate() {
            val inlineStop = ExecutionControl { workerStop() || stopped() }
            try {
                val firstTask = initial
                if (firstTask != null) {
                    if (inlineStop()) return
                    analyze(firstTask, inlineStop)
                    if (inlineStop()) return
                    outstanding.remove(firstTask)
                    commit(firstTask)
                    fill()
                }
                while (outstanding.isNotEmpty() && !inlineStop()) {
                    val result = lock.withLock { done.removeFirstOrNull() }
                    if (result != null) {
                        outstanding.remove(result)
                        commit(result)
                        fill()
                        continue
                    }
                    // Assist when the pool is saturated by ancestors. While helpers are busy the
                    // coordinator can take a short job, but gives completed analyses priority.
                    val task = lock.withLock {
                        val index = ready.indexOfFirst(short)
                        when {
                            done.isNotEmpty() -> null
                            index >= 0 -> ready.removeAt(index)
                            ready.size == outstanding.size -> ready.removeFirstOrNull()
                            else -> null
                        }
                    }
                    if (task == null) {
                        yieldWorker()
                    } else {
                        analyze(task, inlineStop)
                        lock.withLock { done.addLast(task) }
                    }
                }
            } finally {
                closed.store(1)
            }
        }

        try {
            fill(starting = true)
            if (outstanding.isNotEmpty()) {
                scope.forkJoin(minOf(scope.parallelism, outstanding.size)) { lane ->
                    if (lane == 0) coordinate() else worker()
                }
            }
        } finally {
            // forkJoin joins running children on failure before their private meters can be read.
            for (task in outstanding) abandon(task)
        }
    }
}
