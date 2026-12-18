package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.InstructionSlicedSearch
import com.eignex.klause.solver.ReseedGuard
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal const val COMPANION_SLICE_WORK = 5_000L
internal const val COMPANION_WORK_PER_MS = 5L

internal fun companionWorkAllowance(millis: Long): Long {
    val bounded = millis.coerceAtLeast(1L)
    return if (bounded > Long.MAX_VALUE / COMPANION_WORK_PER_MS) Long.MAX_VALUE else bounded * COMPANION_WORK_PER_MS
}

internal class BoundedCompanionSearch(
    private val search: ResumableSearch,
    private val prefix: String,
    private val activeLimit: Duration = 4_000.milliseconds,
    private val sliceLimit: Duration = 250.milliseconds,
    private val clock: TimeSource = TimeSource.Monotonic,
    private val activeWorkLimit: Long? = null,
) : InstructionSlicedSearch, ReseedGuard, ResumableSearch by search {
    private var active = Duration.ZERO
    private var chargedWork = 0L
    private var terminal: MinimizeResult? = null
    private var retired = false
    override val canReseed: Boolean get() = false
    override val incumbentTrialPending: Boolean get() =
        !isDone && (search as? ReseedGuard)?.incumbentTrialPending == true
    override val isDone: Boolean get() = terminal != null
    override val chargedInstructions: Long get() =
        (search as? InstructionSlicedSearch)?.chargedInstructions ?: search.work
    override val stats get() = search.stats.let { original ->
        val stages = mapOf(
            "${prefix}ActiveMs" to active.inWholeMilliseconds,
            "${prefix}Retired" to if (retired) 1L else 0L,
            "${prefix}Optimal" to if (terminal is MinimizeResult.Optimal) 1L else 0L,
            "${prefix}Refuted" to if (terminal is MinimizeResult.Infeasible) 1L else 0L,
        )
        original.copy(smt = original.smt.copy(
            completeSearchStages = original.smt.completeSearchStages.orEmpty() + stages))
    }

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? =
        advance(sliceMillis, sliceNodes) { millis, work -> search.runSlice(global, millis, work, onIncumbent) }

    override fun runInstructionSlice(global: ExecutionControl, sliceMillis: Long, sliceInstructions: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? =
        advance(sliceMillis, sliceInstructions) { millis, work ->
            val instructions = search as? InstructionSlicedSearch
            if (instructions == null) search.runSlice(global, millis, work, onIncumbent)
            else instructions.runInstructionSlice(global, millis, work, onIncumbent)
        }

    private fun advance(sliceMillis: Long, sliceWork: Long, run: (Long, Long) -> MinimizeResult?): MinimizeResult? {
        terminal?.let { return it }
        val workLimit = activeWorkLimit
        if (workLimit != null) {
            if (chargedWork >= workLimit) {
                retired = true
                return MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats).also { terminal = it }
            }
            val offered = minOf(boundedWork(sliceWork), workLimit - chargedWork)
            val before = search.work
            val mark = clock.markNow()
            try {
                terminal = run(Long.MAX_VALUE, offered)
            } finally {
                active += mark.elapsedNow()
                val spent = (search.work - before).coerceAtLeast(0L)
                val charge = if (spent > 0L) spent else offered
                chargedWork += minOf(charge, Long.MAX_VALUE - chargedWork)
            }
            return terminal
        }
        if (active >= activeLimit) {
            retired = true
            return MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats).also { terminal = it }
        }
        val mark = clock.markNow()
        try {
            terminal = run(
                minOf(sliceMillis, sliceLimit.inWholeMilliseconds,
                    (activeLimit - active).inWholeMilliseconds.coerceAtLeast(1)),
                boundedWork(sliceWork),
            )
        } finally {
            active += mark.elapsedNow()
        }
        return terminal
    }

    private fun boundedWork(work: Long): Long =
        if (work < 0) COMPANION_SLICE_WORK else minOf(work, COMPANION_SLICE_WORK)
}
