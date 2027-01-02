package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveInvocationStats
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.stats.PresolvePreparationStats
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import kotlin.time.Duration
import kotlin.time.TimeSource

@InternalKlauseApi
class PresolveInvocation(
    val pass: String,
    val lane: PresolveLane,
    var input: PresolveSizeStats,
) {
    val start = TimeSource.Monotonic.markNow()
    var work = 0L
    var rebuildWork = 0L
    var nativeWork = 0L
    var childrenElapsed = Duration.ZERO
    var outcome = PresolveInvocationOutcome.COMPLETE_MISS
    var interrupted = false
    var narrowedColumns = 0
    var fixedColumns = 0
    var outputOccurrences: Long? = null
    var rowVisits = 0L
}

internal fun Problem.presolveSize() = PresolveSizeStats(factors.size, numBoolVars, numIntVars, reals = numRealVars)

internal fun <T> PresolveBudget?.observe(
    pass: PresolvePass,
    lane: PresolveLane,
    size: () -> PresolveSizeStats,
    action: (PresolveInvocation?) -> T,
): T = observe(pass.id, lane, size, null, action)

internal fun <T> PresolveBudget?.observe(
    id: String,
    lane: PresolveLane,
    size: () -> PresolveSizeStats,
    preparationStage: PresolvePreparationStage?,
    action: (PresolveInvocation?) -> T,
): T {
    if (this == null) return action(null)
    val invocation = PresolveInvocation(id, lane, size())
    if (preparationStage != null) invocation.outcome = PresolveInvocationOutcome.COMPLETE
    val parent = activeInvocation
    activeInvocation = invocation
    var completed = false
    try {
        return action(invocation).also { completed = true }
    } finally {
        val elapsed = invocation.start.elapsedNow()
        activeInvocation = parent
        parent?.let { it.childrenElapsed += elapsed }
        val outcome = if (
            (!completed || invocation.interrupted) && invocation.outcome != PresolveInvocationOutcome.REFUTED
        ) {
            PresolveInvocationOutcome.INTERRUPTED
        } else invocation.outcome
        val output = size().let {
            PresolveSizeStats(it.factors, it.booleans, it.integers, invocation.outputOccurrences, it.reals)
        }
        if (preparationStage != null) {
            recordPreparation(PresolvePreparationStats(
                preparationStage, lane, outcome, elapsed - invocation.childrenElapsed,
                invocation.work, invocation.nativeWork, invocation.input, output,
            ))
        } else recordInvocation(PresolveInvocationStats(
            pass = invocation.pass,
            lane = invocation.lane,
            outcome = outcome,
            elapsed = elapsed - invocation.childrenElapsed,
            work = invocation.work,
            rebuildWork = invocation.rebuildWork,
            input = invocation.input,
            output = output,
            narrowedColumns = invocation.narrowedColumns,
            fixedColumns = invocation.fixedColumns,
            nativeWork = invocation.nativeWork,
            rowVisits = invocation.rowVisits,
        ))
    }
}

internal fun PresolveInvocation?.record(outcome: PassOutcome) {
    this?.outcome = when (outcome) {
        PassOutcome.UNCHANGED -> PresolveInvocationOutcome.COMPLETE_MISS
        PassOutcome.SKIPPED -> PresolveInvocationOutcome.ELIGIBILITY_SKIP
        PassOutcome.INTERRUPTED, PassOutcome.UNFUNDED, -> PresolveInvocationOutcome.INTERRUPTED
        PassOutcome.CHANGED -> PresolveInvocationOutcome.CHANGED
        PassOutcome.INFEASIBLE -> PresolveInvocationOutcome.REFUTED
    }
}

internal fun PresolveBudget?.observeRoundPass(
    pass: PresolvePass,
    lane: PresolveLane,
    cancellation: ExecutionControl,
    size: () -> PresolveSizeStats,
    eligible: () -> Boolean,
    action: (PresolveInvocation?) -> PassOutcome,
): PassOutcome = observe(pass, lane, size) { invocation ->
    val outcome = when {
        !eligible() -> PassOutcome.SKIPPED
        cancellation.presolveStopped() -> PassOutcome.UNCHANGED
        else -> action(invocation)
    }
    val result = if (outcome == PassOutcome.UNCHANGED && invocation?.interrupted == true) {
        PassOutcome.INTERRUPTED
    } else outcome
    invocation.record(result)
    result
}

@InternalKlauseApi
fun <T> PresolveBudget?.observeTransform(
    pass: PresolvePass,
    input: Problem,
    cancellation: ExecutionControl,
    eligible: () -> Boolean,
    unchanged: () -> T,
    output: (T) -> Problem,
    refuted: (T) -> Boolean = { false },
    action: () -> T,
): T {
    var current = input
    return observe(pass, PresolveLane.FINITE, { current.presolveSize() }) { invocation ->
        val result = when {
            !pass.namespaceEligible(input) -> {
                invocation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                unchanged()
            }
            cancellation() -> unchanged()
            !eligible() -> {
                invocation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                unchanged()
            }
            else -> action()
        }
        current = output(result)
        if (current !== input) invocation?.outputOccurrences = null
        when {
            refuted(result) -> invocation?.outcome = PresolveInvocationOutcome.REFUTED
            current !== input -> invocation?.outcome = PresolveInvocationOutcome.CHANGED
        }
        result
    }
}

internal fun ExecutionControl.interruptPresolveInvocation() {
    presolveBudget()?.activeInvocation?.outcome = PresolveInvocationOutcome.INTERRUPTED
}

internal fun ExecutionControl.presolveStopped(): Boolean {
    if (admission?.exhausted != true && !pollStop()) return false
    presolveBudget()?.activeInvocation?.interrupted = true
    return true
}

// Unthrottled stop check for transaction boundaries where a throttled pollStop() can miss a live stop.
@InternalKlauseApi
fun ExecutionControl.presolveStoppedImmediately(): Boolean {
    if (admission?.exhausted != true && !this()) return false
    presolveBudget()?.activeInvocation?.interrupted = true
    return true
}

internal fun PresolveInvocation?.recordEntries(units: Long?) {
    if (this == null || units == null) return
    val occurrences = units - input.factors
    input = PresolveSizeStats(input.factors, input.booleans, input.integers, occurrences, input.reals)
    outputOccurrences = occurrences
}
