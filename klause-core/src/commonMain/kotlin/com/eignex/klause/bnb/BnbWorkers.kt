package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cleanupOnFailure
import com.eignex.klause.util.runAll
import com.eignex.util.concurrent.AtomicCells
import com.eignex.util.concurrent.ExecutionScope
import kotlin.time.TimeSource

// The coordinator owns the roster. A worker owns every mutable continuation of a node it
// starts. Only fresh children enter the shared heap. A wave joins before changing the roster,
// reading counters or deciding whether a containing slice has run out.
@InternalKlauseApi
class BnbWorkers<A : BnbNodeAdapter>(
    private val config: BnbConfig,
    private val scope: ExecutionScope?,
    private val clock: TimeSource.WithComparableMarks = TimeSource.Monotonic,
    private val warmStartNodes: Long = 0L,
    private val create: (Int, A?) -> A?,
) : AutoCloseable {
    private val finished = AtomicCells.newLong()
    val stopped: Boolean get() = scope != null && (scope.isCancelled || finished.load() != 0L)
    val shared = BnbSharedTree(
        dfsTieBreak = config.dfsTieBreak,
        integralityTolerance = config.integralityTolerance,
        boundPruningTolerance = config.boundPruningTolerance,
        concurrent = scope != null,
        onTerminal = { finished.store(1) },
    )

    @InternalKlauseApi
    class Lane<A>(val adapter: A, val engine: BnbEngine) : AutoCloseable {
        override fun close() = runAll(engine::close, { (adapter as? AutoCloseable)?.close() })
    }

    private val owned = mutableListOf<Lane<A>>()
    private var initialPlunge = config.preserveInitialPlunge
    val lanes: List<Lane<A>> get() = owned
    private var closed = false

    fun openLane(): Lane<A> = checkNotNull(tryOpenLane())

    @Suppress("TooGenericExceptionCaught")
    private fun tryOpenLane(): Lane<A>? {
        check(!closed && owned.size < (scope?.parallelism ?: 1))
        val adapter = create(owned.size, owned.firstOrNull()?.adapter) ?: return null
        cleanupOnFailure({ (adapter as? AutoCloseable)?.close() }) {
            // A pause that returned the node to the heap would leave its dive for the oldest open branch.
            val engine = BnbEngine(adapter, config, shared.pseudocosts, clock, shared, retainPausedNode = true)
            return Lane(adapter, engine).also { owned.add(it) }
        }
    }

    fun advance(
        stop: ExecutionControl,
        expired: () -> Boolean = { false },
        widthLimit: Long = Long.MAX_VALUE,
        prepare: (A, Int, Int) -> Unit = { _, _, _ -> },
    ): BnbTerminal? {
        val executor = checkNotNull(scope)
        check(!closed)
        // A peer can settle the tree while another lane is still inside an LP solve.
        val laneStop = stop or ExecutionControl { stopped }
        do {
            shared.terminal?.let { return it }
            if (laneStop()) return shared.finishStopped(TerminationReason.Cancelled)
            val paused = owned.filter { it.engine.hasPausedNode }
            val requested = if (initialPlunge) 1 else minOf(
                paused.size.toLong() + shared.pendingNodes, widthLimit, executor.parallelism.toLong(),
            ).coerceAtLeast(maxOf(1, paused.size).toLong()).toInt()
            while (owned.size < requested) {
                if (tryOpenLane() == null) break
            }
            val width = minOf(requested, owned.size)
            check(width >= paused.size && width > 0)
            val wave = paused + owned.filterNot { it.engine.hasPausedNode }.take(width - paused.size)
            wave.forEachIndexed { index, lane -> prepare(lane.adapter, index, width) }
            executor.forkJoin(width) { wave[it].engine.runSlice(laneStop, sliceNodes = 1) }
            if (initialPlunge && wave.single().engine.stats.nodesProcessed >= warmStartNodes &&
                !shared.hasPendingPlunge && !wave.single().engine.hasPausedNode
            ) {
                initialPlunge = false
            }
            shared.terminal?.let { return it }
            if (shared.isExhaustedIdle()) return shared.finishExhausted(owned.first().adapter)
        } while (!expired())
        return null
    }

    override fun close() {
        if (closed) return
        closed = true
        try {
            owned.runAll { it.close() }
        } finally {
            owned.clear()
        }
    }
}
