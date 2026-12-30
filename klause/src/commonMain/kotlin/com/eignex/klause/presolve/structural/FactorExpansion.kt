package com.eignex.klause.presolve.structural

import com.eignex.klause.ir.Factor
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.fitsPresolveWork
import com.eignex.util.numbers.saturatedAdd

internal enum class ExpansionOutcome { EXPANDED, SKIPPED, INTERRUPTED }

// The replacement of the factor in `slot`, built off the matrix so an interruption leaves the matrix unchanged.
internal class FactorExpansion(
    private val matrix: PresolveMatrix,
    private val slot: Int,
    private val scan: PresolveScan,
    private val visitWeight: Long,
) {
    private val sourceBoolVars = matrix.numBoolVars
    private var addedBools = 0
    val emitted = ArrayList<Factor>()

    fun visit(): Boolean {
        if (scan.poll()) return false
        scan.charge(visitWeight)
        return !scan.poll()
    }

    fun freshBool(): Int = sourceBoolVars + addedBools++

    fun resetTo(factor: Factor) {
        emitted.clear()
        addedBools = 0
        emitted.add(factor)
    }

    // Swaps the emitted factors in for `original` once their commit work, `workOf` each, fits the scan.
    inline fun commit(original: Factor, workOf: (Factor) -> Long): ExpansionOutcome {
        var work = baseCommitWork(original)
        for (factor in emitted) {
            work = saturatedAdd(
                work,
                maxOf(workOf(factor), PresolveMatrixCodec.ingestWork(factor, markAsModified = true)),
            )
        }
        return commit(work)
    }

    internal fun baseCommitWork(original: Factor): Long = saturatedAdd(
        addedBools.toLong(),
        maxOf(2L + original.boolVars.size + original.intVars.size, PresolveMatrixCodec.tombstoneWork(matrix, slot)),
    )

    fun commit(work: Long): ExpansionOutcome {
        if (!scan.fitsPresolveWork(work) || scan.isCancelled()) return ExpansionOutcome.INTERRUPTED
        val wasImplied = matrix.isImplied(slot)
        if (addedBools > 0) matrix.appendBoolColumns(addedBools, scan)
        matrix.tombstone(slot, scan)
        for (factor in emitted) {
            PresolveMatrixCodec.ingestReservedFactor(
                matrix = matrix,
                factor = factor,
                isImplied = wasImplied,
                scan = scan,
                foldSingleVar = false,
                markAsModified = true,
            )
        }
        if (addedBools > 0) matrix.pushRebuild(SourceRebuilds(emptyList(), sourceBoolVars = sourceBoolVars))
        return ExpansionOutcome.EXPANDED
    }
}
