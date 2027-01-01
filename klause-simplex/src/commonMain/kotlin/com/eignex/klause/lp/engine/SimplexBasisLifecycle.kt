package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.simplex.basis.LuPivotPolicy
import com.eignex.util.linalg.SparseMatrix

@InternalKlauseApi
class SimplexBasisLifecycle(m: Int, numVars: Int) {
    val basicVar = IntArray(m)
    val status = Array(numVars) { VarStatus.BASIC }

    // Factors are acquired lazily because an unsolved engine can be discarded by its consumer.
    var current: BasisSolver? = null
        private set
    var factorized = false
    var kept = false
    var columns = IntArray(0)
    var unitRows = IntArray(0)

    @Suppress("LongParameterList")
    fun solver(
        matrix: SparseMatrix,
        factory: ((SparseMatrix) -> BasisSolver)?,
        updateLimit: Int,
        entryLimit: Long,
        workLimit: Long,
        cancelled: () -> Boolean,
    ): BasisSolver = current ?: (factory?.invoke(matrix) ?: KotlinBasisSolver(
        matrix,
        policy = LuPivotPolicy(maxEntries = entryLimit, maxWork = workLimit, cancelled = cancelled),
        updateLimit = updateLimit,
    )).also { current = it }

    fun invalidate() {
        factorized = false
        kept = false
        columns = IntArray(0)
        unitRows = IntArray(0)
    }

    @Suppress("TooGenericExceptionCaught")
    fun retire(): Throwable? {
        val failure = try {
            current?.close()
            null
        } catch (cleanup: Throwable) {
            cleanup
        }
        current = null
        invalidate()
        return failure
    }
}
