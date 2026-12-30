package com.eignex.klause.engine

import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.suppressing

@Suppress("TooGenericExceptionCaught") // The search failure remains primary when releasing ownership also fails.
private class HandleOwnership<T : Any>(private val source: AutoCloseable, private val release: () -> Unit) {
    private var closed = false
    private var terminal: T? = null

    fun advance(action: () -> T?): T? {
        terminal?.let { return it }
        check(!closed) { "search handle is closed" }
        try {
            return action()?.also {
                terminal = it
                close()
            }
        } catch (failure: Throwable) {
            failure.suppressing { close() }
            throw failure
        }
    }

    fun close() {
        if (closed) return
        closed = true
        try {
            source.close()
        } finally {
            release()
        }
    }
}

private open class OwnedSearch(private val source: ResumableSearch, release: () -> Unit) :
    ResumableSearch by source, ReseedGuard, SliceWorkAccounting, SlicePreparation, GapBoundedSearch {
    override val repaidWork: Long? get() = (source as? SliceWorkAccounting)?.repaidWork
    override val slicePreparationOnly: Boolean get() = (source as? SlicePreparation)?.slicePreparationOnly == true
    override val appliedOptimalityGap: Boolean get() = (source as? GapBoundedSearch)?.appliedOptimalityGap == true
    override val gapFloor: Double get() = (source as? GapBoundedSearch)?.gapFloor ?: Double.POSITIVE_INFINITY
    override val exhaustionBound: Double get() = (source as? GapBoundedSearch)?.exhaustionBound ?: Double.NaN
    override val canReseed: Boolean get() = (source as? ReseedGuard)?.canReseed != false
    override val canContinuePreparation: Boolean get() = (source as? ReseedGuard)?.canContinuePreparation == true
    private val ownership = HandleOwnership<MinimizeResult>(source, release)

    protected fun advance(action: () -> MinimizeResult?): MinimizeResult? = ownership.advance(action)

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = advance { source.runSlice(global, sliceMillis, sliceNodes, onIncumbent) }

    override fun close() = ownership.close()
}

private open class OwnedAllowanceSearch(private val source: AllowanceSearch, release: () -> Unit) :
    OwnedSearch(source, release), AllowanceSearch {
    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = super<OwnedSearch>.runSlice(global, sliceMillis, sliceNodes, onIncumbent)

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = advance { source.runSlice(allowance, onIncumbent) }
}

private class OwnedInstructionSearch(private val instructionSource: InstructionSlicedSearch, release: () -> Unit) :
    OwnedAllowanceSearch(instructionSource, release), InstructionSlicedSearch {
    override val chargedInstructions: Long get() = instructionSource.chargedInstructions
    override val auxiliaryWork: Long get() = instructionSource.auxiliaryWork
}

private class OwnedPausableSearch(source: SlicePausableSearch, release: () -> Unit) :
    OwnedAllowanceSearch(source, release), SlicePausableSearch

internal fun ownSearch(source: ResumableSearch, release: () -> Unit): ResumableSearch = when (source) {
    is InstructionSlicedSearch -> OwnedInstructionSearch(source, release)
    is SlicePausableSearch -> OwnedPausableSearch(source, release)
    else -> OwnedSearch(source, release)
}

private open class OwnedSolve(protected val source: ResumableSolve, release: () -> Unit) :
    ResumableSolve by source, SlicePreparation {
    override val slicePreparationOnly: Boolean get() = (source as? SlicePreparation)?.slicePreparationOnly == true
    private val ownership = HandleOwnership<SolveResult>(source, release)

    protected fun advance(action: () -> SolveResult?): SolveResult? = ownership.advance(action)

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        advance { source.runSlice(global, sliceMillis, sliceNodes) }

    override fun close() = ownership.close()
}

private class OwnedInstructionSolve(private val instructionSource: InstructionSlicedSolve, release: () -> Unit) :
    OwnedSolve(instructionSource, release), InstructionSlicedSolve {
    override val chargedInstructions: Long get() = instructionSource.chargedInstructions
    override val auxiliaryWork: Long get() = instructionSource.auxiliaryWork

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        super<OwnedSolve>.runSlice(global, sliceMillis, sliceNodes)

    override fun runSlice(allowance: SliceAllowance): SolveResult? =
        advance { instructionSource.runSlice(allowance) }
}

internal fun ownSolve(source: ResumableSolve, release: () -> Unit): ResumableSolve =
    if (source is InstructionSlicedSolve) OwnedInstructionSolve(source, release) else OwnedSolve(source, release)
