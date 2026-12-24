package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.theory.qfnia.QuadraticIntegerComponent
import com.eignex.klause.theory.qfnia.QuadraticIntegerNode
import com.eignex.klause.util.ExecutionControl

internal class QuadraticIntegerTraversalCursor(
    private val boolCount: Int,
    private val component: QuadraticIntegerComponent,
    private val params: SearchSolveParams,
    private val branching: BooleanBranching,
    private val decisionBudget: SearchDecisionBudget,
    private val lifetime: ExecutionControl,
    private val work: () -> Long,
    private val stopWhen: () -> Boolean = { false },
) : AutoCloseable {
    private var global = lifetime
    private val slice = SliceBudget(work, { 0L }, { 0L })
    private val session = SearchSession(
        listOf(component), cancellation = object : ExecutionControl() {
            override fun isCancelled(): Boolean = global()
            override fun deadline() = global.deadline()
            override val accounting get() = global.accounting
            override val admission get() = admissionFrom(global)
        },
        branchers = listOf(component), atoms = SearchAtomRegistry(boolCount),
    )
    private var run: SearchRun? = null
    private var initialized = false
    private var terminal: SearchRunEvent? = null
    private var closed = false
    val isDone: Boolean get() = terminal != null
    val outcome: QuadraticIntegerNode? get() = component.outcome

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
        component.pauseBeforeCompletion = paused
        if (!initialized) {
            when (session.initialize()) {
                is ComponentResult.Conflict -> terminal = if (global()) SearchRunEvent.Indeterminate.Cancelled
                else SearchRunEvent.Exhausted
                ComponentResult.Indeterminate -> terminal = SearchRunEvent.Indeterminate.Component
                ComponentResult.Consistent -> Unit
            }
            initialized = true
            terminal?.let { return it }
            run = session.openRun(boolCount, params, branching, decisionBudget, nodePolicy = component).also {
                it.finishDecision = component::finishAssignment
            }
        }
        val cursor = requireNotNull(run)
        cursor.pauseBeforeDecision = paused
        cursor.fixedCancellationCadence = sliceWork >= 0
        while (!global() && !paused()) {
            when (val event = cursor.next()) {
                is SearchRunEvent.Satisfied -> onModel(requireNotNull(event.model.valueOf(component.modelKey)))
                SearchRunEvent.Paused -> {
                    if (component.outcome is QuadraticIntegerNode.Unbounded) terminal = event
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
            session.popTo(0)
        } finally {
            component.close()
        }
    }
}
