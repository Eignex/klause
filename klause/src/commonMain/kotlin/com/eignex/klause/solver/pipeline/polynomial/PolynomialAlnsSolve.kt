package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.runUnits
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample

// ALNS improves only once it holds a witness, and a satisfaction solve needs nothing better than its first.
internal const val WITNESS_ITERATIONS = 0

internal class PolynomialAlnsSolve(private val search: ResumableSearch) : InstructionSlicedSolve, ReseedGuard {
    private var result: SolveResult? = null
    private var witness: Sample? = null
    override val canReseed: Boolean get() = false
    override val isDone: Boolean get() = result != null
    override val stats get() = search.stats
    override val work get() = search.work
    override val initialWork get() = search.initialWork

    override fun runSlice(allowance: SliceAllowance): SolveResult? {
        result?.let { return it }
        val terminal = search.runUnits(allowance.global, allowance.millis, allowance.instructions ?: allowance.nodes,
            asInstructions = allowance.instructions != null) { candidate -> witness = candidate.sample }
        result = witness?.let { SolveResult.Sat(it, stats) }
            ?: terminal?.assignment?.let { SolveResult.Sat(it, stats) }
            ?: if (terminal != null) SolveResult.Unknown(TerminationReason.BudgetExhausted, stats) else null
        return result
    }

    override fun close() = search.close()
}
