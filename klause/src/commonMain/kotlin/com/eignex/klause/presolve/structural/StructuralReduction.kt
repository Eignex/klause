package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.retainsStructure
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList

internal object StructuralReduction {

    // `Factor.structuralReduce` is solution-set exact by contract, so the pass preserves the solution set.
    fun reduce(
        problem: BakedProblem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        preserveStructure: Boolean = false,
        denseRows: IntArray? = null,
    ): PassDelta = PresolveScan(cancellation).use { scan ->
        val root = problem.rootIntDomainsInPlace
        var narrowed: Array<IntDomain>? = null
        val rewrites = reduceWithin(
            problem, ColumnRanges.of(root), root, scan, preserveStructure, denseRows,
        ) { v, range ->
            val current = narrowed?.get(v) ?: root[v]
            val lo = range.first.toLong()
            val hi = range.last.toLong()
            if (lo > current.max || hi < current.min || lo > hi) return@reduceWithin false
            val aboveLower = current.withMinAtLeast(lo)
            if (hi < aboveLower.min) return@reduceWithin false
            val next = aboveLower.withMaxAtMost(hi)
            if (next !== current) (narrowed ?: root.copyOf().also { narrowed = it })[v] = next
            true
        }
        PassDelta(rewrites.droppedIndices, rewrites.addedFactors, narrowed, infeasible = rewrites.infeasible)
    }

    fun reduceSource(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        preserveStructure: Boolean = false,
    ): SourceDelta = PresolveScan(cancellation).use { scan ->
        if (scan()) return@use SourceDelta()
        val ranges = ColumnRanges.of(problem.declaredIntDomains)
        var clippedDeclarations = false
        val domains = Array(problem.numIntVars) { v ->
            if (!visit(scan)) return@use SourceDelta()
            val domain = ranges.domainOrNull(v)
            if (domain == null && ranges.isClosed(v)) return@use SourceDelta(infeasible = true)
            if (domain != null && !clippedDeclarations) {
                val declared = problem.intDomainOrNull(v)
                clippedDeclarations = declared != null && domain !== declared
            }
            domain ?: OPEN_PLACEHOLDER
        }
        var tightening: IntBounds.Tightening? = null
        val rewrites = reduceWithin(problem, ranges, domains, scan, preserveStructure) { v, range ->
            val target = tightening ?: problem.intBounds.tightening().also { tightening = it }
            target.atLeast(v, range.first.toLong())
            target.atMost(v, range.last.toLong())
            true
        }
        val proved = tightening?.build() ?: when {
            // A rewrite can consume a condition implied by the clipped value set. Retain the clipping
            // in the declarations handed to a finite bake.
            clippedDeclarations && !rewrites.isEmpty -> problem.intBounds
            else -> return@use rewrites
        }
        SourceDelta(rewrites.droppedIndices, rewrites.addedFactors, proved)
    }

    private fun interface TightenBounds {
        fun apply(column: Int, range: IntRange): Boolean
    }

    private fun reduceWithin(
        problem: Problem,
        ranges: ColumnRanges,
        domains: Array<IntDomain>,
        cancellation: PresolveScan,
        preserveStructure: Boolean,
        denseRows: IntArray? = null,
        tighten: TightenBounds,
    ): SourceDelta {
        if (cancellation()) return SourceDelta()
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val factors = problem.factors
        factorLoop@ for (offset in 0 until (denseRows?.size ?: factors.size)) {
            if (!visit(cancellation)) break
            val i = denseRows?.get(offset) ?: offset
            val f = factors[i]
            // Clause is final and inherits the unchanged hook.
            if (f is Clause || (preserveStructure && f.retainsStructure(problem, cancellation))) continue
            var allClosed = true
            for (v in f.intVars) {
                if (!visit(cancellation)) break@factorLoop
                if (!ranges.isClosed(v)) allClosed = false
            }
            for (v in f.boolVars) if (!visit(cancellation)) break@factorLoop
            // Passing an invented endpoint to the hook could make a factor appear vacuous.
            if (!allClosed) continue
            val reduction = f.structuralReduce(domains) as? FactorReduction.Rewrite ?: continue
            if (!completeRewrite(reduction, cancellation)) break
            dropped.add(i)
            added.addAll(reduction.replacement)
            for ((v, range) in reduction.tightenedBounds) {
                if (!tighten.apply(v, range)) return SourceDelta(infeasible = true)
            }
        }
        return SourceDelta(dropped.toIntArray(), added)
    }

    private val OPEN_PLACEHOLDER = IntDomain(0, 0)

    private fun completeRewrite(reduction: FactorReduction.Rewrite, cancellation: PresolveScan): Boolean {
        for (factor in reduction.replacement) {
            if (!visit(cancellation)) return false
            for (v in factor.intVars) if (!visit(cancellation)) return false
            for (v in factor.boolVars) if (!visit(cancellation)) return false
        }
        for (bound in reduction.tightenedBounds) if (!visit(cancellation)) return false
        return !cancellation()
    }

    private fun visit(cancellation: PresolveScan): Boolean {
        if (cancellation.poll()) return false
        cancellation.charge(STRUCTURAL_WORK_WEIGHT)
        return !cancellation.poll()
    }

    // Every factor is charged; hook candidates also pay for their columns.
    private const val STRUCTURAL_WORK_WEIGHT = 10L
}
