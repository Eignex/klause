package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.MAX_SCALAR_COLUMN_ENTRIES
import com.eignex.koblas.DenseVector
import com.eignex.koblas.KoblasEngine
import com.eignex.koblas.koblas

internal class SimplexBasicValues {
    private class Storage(val values: DoubleArray, val status: Array<VarStatus>) {
        var readers = 1
    }

    private var storage: Storage? = null
    val values: DoubleArray? get() = storage?.values
    val status: Array<VarStatus>? get() = storage?.status
    var model: LpModel? = null
        private set
    var numerical: LpScalingView? = null
        private set
    var primalOnly = false
        private set

    fun invalidate() {
        storage?.let { it.readers-- }
        storage = null
        model = null
        numerical = null
        primalOnly = false
    }

    fun seed(model: LpModel, numerical: LpScalingView, values: DoubleArray, status: Array<VarStatus>) {
        invalidate()
        storage = Storage(values, status)
        this.model = model
        this.numerical = numerical
    }

    fun shareWith(child: SimplexBasicValues) {
        require(child !== this)
        val retained = checkNotNull(storage)
        child.invalidate()
        retained.readers++
        child.storage = retained
        child.model = model
        child.numerical = numerical
        child.primalOnly = primalOnly
    }

    private fun seat(source: LpScalingView, side: VarStatus, column: Int): Double = when (side) {
        VarStatus.AT_UPPER -> source.upperD(column)
        VarStatus.AT_LOWER, VarStatus.FIXED -> source.lowerD(column)
        VarStatus.FREE, VarStatus.BASIC -> 0.0
    }

    fun retain(
        model: LpModel,
        numerical: LpScalingView,
        status: Array<VarStatus>,
        beta: DoubleArray,
        work: LpWork,
        primalOnly: Boolean = false,
    ) {
        if (model.exactState == null) return
        val retained = storage
        if (retained == null || retained.readers > 1) {
            if (retained != null) work.add(model.m.toLong() + status.size)
            val replacement = Storage(beta.copyOf(model.m), status.copyOf())
            retained?.let { it.readers-- }
            storage = replacement
        } else {
            beta.copyInto(retained.values)
            status.copyInto(retained.status)
        }
        this.model = model
        this.primalOnly = primalOnly
        this.numerical = numerical
    }

    inline fun restore(
        model: LpModel,
        numerical: LpScalingView,
        status: Array<VarStatus>,
        out: DoubleArray,
        workspace: SimplexWorkspace,
        work: LpWork,
        colPtr: IntArray,
        accumulate: (DoubleArray, Double, Int) -> Unit,
        solve: (DoubleArray, DoubleArray) -> Unit,
    ): Boolean {
        val m = model.m
        val n = model.n
        val numVars = model.numVars
        val previous = this.model ?: return false
        val previousNumerical = this.numerical ?: return false
        val values = this.values ?: return false
        val seats = this.status ?: return false
        val before = previous.exactState ?: return false
        val after = model.exactState ?: return false
        if (before.popRevision != after.popRevision || (0 until n).any {
                previous.exactShift(
                    it,
                ) != model.exactShift(it)
            }
        ) {
            return false
        }
        if ((0 until m).any { previous.exactRhs(it) != model.exactRhs(it) }) return false
        work.add(numVars)
        values.copyInto(out)
        val rhs = workspace.basicRhs
        rhs.fill(0.0)
        var changed = false
        for (j in 0 until numVars) {
            if (status[j] == VarStatus.BASIC) continue
            val delta = seat(numerical, status[j], j) - seat(previousNumerical, seats[j], j)
            if (delta == 0.0) continue
            changed = true
            work.add(2 * (colPtr[j + 1] - colPtr[j]))
            accumulate(rhs, -delta, j)
        }
        if (changed) {
            val change = workspace.boundChange
            solve(rhs, change)
            work.add(m)
            val engine = if (m <= MAX_SCALAR_COLUMN_ENTRIES) KoblasEngine.scalar else koblas
            engine.axpy(1.0, DenseVector.wrap(change, size = m), DenseVector.wrap(out, size = m))
        }
        return out.all { it.isFinite() }
    }
}
