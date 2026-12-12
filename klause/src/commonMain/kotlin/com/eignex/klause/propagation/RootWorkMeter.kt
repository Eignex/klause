package com.eignex.klause.propagation

import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter

internal interface RootWorkMeter : WorkMeter {
    fun construction(entries: Long)
    fun propagation(units: Long)
}

internal class RootWorkAccounting(
    private val outer: ExecutionControl,
    private val state: PropagationState,
) : ExecutionControl() {
    private val meter = outer.accounting as? RootWorkMeter
    private var reported = 0L

    init {
        meter?.construction(state.problem.rootConstructionEntries(state.projection.selection))
        flush()
    }

    override fun isCancelled(): Boolean {
        flush()
        return outer()
    }

    override fun deadline() = outer.deadline()
    override val accounting get() = outer.accounting
    override val admission get() = admissionFrom(outer)

    fun construction(entries: Long) {
        meter?.construction(entries)
    }

    fun flush() {
        val current = state.work
        meter?.propagation(current - reported)
        reported = current
    }
}

internal fun Problem.rootConstructionEntries(factorEntries: Long): Long =
    numBoolVars.toLong() + numIntVars + numRealVars + factorEntries

internal fun Problem.rootConstructionEntries(selection: PreparedFactorProjections?): Long {
    val factorEntries = factors.indices.sumOf { id ->
        val factor = factors[id]
        // Multi-column tables register watches during construction and read tuple cells during propagation.
        val size = if (factor is Table && factor.arity > 1 && selection?.usesBuiltInPropagation(id) != false) {
            factor.arity
        } else {
            factor.structuralKeyWeight
        }
        1L + size
    }
    return rootConstructionEntries(factorEntries)
}
