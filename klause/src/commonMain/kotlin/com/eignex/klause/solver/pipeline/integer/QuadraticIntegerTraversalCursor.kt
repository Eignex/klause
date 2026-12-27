package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.solver.execution.TheoryTraversal
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.theory.qfnia.QuadraticIntegerComponent
import com.eignex.klause.theory.qfnia.QuadraticIntegerNode
import com.eignex.klause.util.ExecutionControl

internal class QuadraticIntegerTraversalCursor(
    boolCount: Int,
    private val component: QuadraticIntegerComponent,
    maxDecisions: Long,
    private val branching: BooleanBranching,
    budget: NodeBudget?,
    private val lifetime: ExecutionControl,
    work: () -> Long,
    private val stopWhen: () -> Boolean = { false },
) : AutoCloseable {
    private var global = lifetime
    private val slice = SliceBudget(work, { 0L }, { 0L })
    private val traversal = TheoryTraversal(
        component, boolCount, object : ExecutionControl() {
            override fun isCancelled(): Boolean = global()
            override fun deadline() = global.deadline()
            override val accounting get() = global.accounting
            override val admission get() = admissionFrom(global)
        },
        maxDecisions, budget,
    )
    private var run: SearchRun? = null
    private var initialized = false
    private var terminal: SearchRunEvent? = null
    private var closed = false
    val unbounded: QuadraticIntegerNode.Unbounded? get() = component.outcome as? QuadraticIntegerNode.Unbounded

    // An uninterrupted traversal checks the gap at decision boundaries. A slice can also yield
    // while the component is completing a decision, retaining the pending arithmetic.
    fun drain(onModel: (QuadraticIntegerNode.Closed) -> Unit): SearchRunEvent? =
        drive({ false }, stopWhen, fixedCadence = false, onModel)

    fun advance(
        cancellation: ExecutionControl,
        sliceMillis: Long,
        sliceWork: Long,
        onModel: (QuadraticIntegerNode.Closed) -> Unit,
    ): SearchRunEvent? {
        check(!closed) { "quadratic integer traversal cursor is closed" }
        terminal?.let { return it }
        global = lifetime or cancellation
        if (global()) {
            terminal = SearchRunEvent.Indeterminate.Cancelled
            return terminal
        }
        if (sliceWork == 0L || sliceMillis == 0L) return null
        if (!slice.begin(sliceMillis, sliceWork)) return null
        val paused = { slice.expired() || stopWhen() }
        return drive(paused, paused, sliceWork >= 0, onModel)
    }

    private fun drive(
        pauseCompletion: () -> Boolean,
        pauseDecision: () -> Boolean,
        fixedCadence: Boolean,
        onModel: (QuadraticIntegerNode.Closed) -> Unit,
    ): SearchRunEvent? {
        check(!closed) { "quadratic integer traversal cursor is closed" }
        terminal?.let { return it }
        component.pauseBeforeCompletion = pauseCompletion
        if (!initialized) {
            when (traversal.session.initialize()) {
                is ComponentResult.Conflict -> terminal = if (global()) SearchRunEvent.Indeterminate.Cancelled
                else SearchRunEvent.Exhausted
                ComponentResult.Indeterminate -> terminal = SearchRunEvent.Indeterminate.Component
                ComponentResult.Consistent -> Unit
            }
            initialized = true
            terminal?.let { return it }
            run = traversal.openRun(component, branching).also {
                it.finishDecision = component::finishAssignment
            }
        }
        val cursor = requireNotNull(run)
        cursor.pauseBeforeDecision = pauseDecision
        cursor.fixedCancellationCadence = fixedCadence
        while (!global() && !pauseCompletion()) {
            when (val event = cursor.next()) {
                is SearchRunEvent.Satisfied -> onModel(requireNotNull(event.model.valueOf(component.modelKey)))
                SearchRunEvent.Paused -> {
                    if (unbounded != null) terminal = event
                    slice.noteOverspend()
                    return terminal
                }
                SearchRunEvent.Exhausted, is SearchRunEvent.Indeterminate -> {
                    terminal = event
                    return event
                }
            }
        }
        slice.noteOverspend()
        return null
    }

    override fun close() {
        if (closed) return
        closed = true
        run = null
        try {
            traversal.session.popTo(0)
        } finally {
            component.close()
        }
    }
}
