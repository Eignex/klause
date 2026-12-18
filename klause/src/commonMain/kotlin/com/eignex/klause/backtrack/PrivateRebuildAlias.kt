package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.util.ExecutionControl

internal object PrivateRebuildAlias {
    internal class Result(
        private val source: Problem,
        private val dropped: BooleanArray?,
        private val added: List<Factor>,
        val rebuild: SourceRebuilds,
    ) {
        val isEmpty: Boolean get() = dropped == null && added.isEmpty() && rebuild.steps.isEmpty()

        fun materialize(cancellation: ExecutionControl): Problem? {
            if (cancellation()) return null
            val mask = dropped ?: return source
            val out = ArrayList<Factor>(source.numFactors + added.size)
            for (i in source.factors.indices) {
                if (!mask[i]) out.add(source.factors[i])
            }
            out.addAll(added)
            return source.withFactors(out.toTypedArray()).takeUnless { cancellation() }
        }
    }

    private fun empty(source: Problem): Result = Result(source, null, emptyList(), SourceRebuilds.NONE)

    fun reduce(problem: Problem, premises: Array<Clause>, cancellation: ExecutionControl): Result {
        cancellation.charge(8L)
        if (cancellation() || premises.size != 2 || problem.numFactors < 2 ||
            problem.numIntVars != 0 || problem.numRealVars != 0 ||
            problem.factors[problem.numFactors - 2] !== premises[0] ||
            problem.factors[problem.numFactors - 1] !== premises[1]) return empty(problem)
        val first = premises[0].literals
        val second = premises[1].literals
        if (first.size != 2 || second.size != 2 || second[0] != Lit.negate(first[0]) ||
            second[1] != Lit.negate(first[1])) return empty(problem)
        val retained = Lit.variable(first[0])
        val eliminated = Lit.variable(first[1])
        if (retained !in 0 until problem.numBoolVars || eliminated !in 0 until problem.numBoolVars ||
            retained >= eliminated) return empty(problem)
        val replacement = Lit.make(retained, Lit.isPositive(first[0]) != Lit.isPositive(first[1]))
        cancellation.charge(problem.numFactors.toLong())
        if (cancellation()) return empty(problem)
        val dropped = BooleanArray(problem.numFactors)
        var droppedCount = 0
        val added = ArrayList<Factor>()
        for (index in problem.factors.indices) {
            val clause = problem.factors[index] as? Clause ?: return empty(problem)
            cancellation.charge(clause.literals.size + 1L)
            if (cancellation()) return empty(problem)
            if (clause.literals.none { Lit.variable(it) == eliminated }) continue
            cancellation.charge(clause.literals.size * 5L + 1L)
            if (cancellation()) return empty(problem)
            val rewritten = Clause(IntArray(clause.literals.size) {
                val literal = clause.literals[it]
                if (Lit.variable(literal) != eliminated) literal
                else if (Lit.isPositive(literal)) replacement else Lit.negate(replacement)
            })
            dropped[index] = true
            droppedCount++
            if (!rewritten.tautological) added.add(rewritten)
        }
        cancellation.charge(droppedCount + 2L)
        if (cancellation()) return empty(problem)
        return Result(
            source = problem,
            dropped = dropped,
            added = added,
            rebuild = SourceRebuilds(listOf(RebuildStep.CopyLiteral(eliminated, replacement))),
        )
    }
}
