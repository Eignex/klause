package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.BoundedVariableElimination
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter

internal class ClausePrimalProjection private constructor(
    val problem: BakedProblem,
    private val fixed: Array<Boolean?>,
    private val variables: IntArray,
    private val rebuild: SourceRebuilds,
) {
    fun lift(sample: Sample): Sample {
        val values = BooleanArray(fixed.size) { fixed[it] ?: false }
        for (index in variables.indices) values[variables[index]] = sample.boolValue(index)
        rebuild.rebuildInto(values)
        return Sample(values, longArrayOf())
    }

    class Preparation(val projection: ClausePrimalProjection? = null, val infeasible: Boolean = false)

    companion object {
        fun prepare(
            source: Problem,
            assumptions: Assumptions,
            nativeSat: Boolean?,
            cancellation: ExecutionControl,
            charge: (Long) -> Unit,
        ): Preparation {
            if (cancellation()) return Preparation()
            val meter = WorkMeter(charge)
            val token = object : ExecutionControl() {
                override fun isCancelled(): Boolean = cancellation()
                override fun deadline() = cancellation.deadline()
                override val accounting: WorkMeter get() = meter
            }
            val session = PropagationSession(source, token, nativeSat = nativeSat != false)
            val seeded = session.seed(assumptions)
            charge(session.work)
            if (cancellation() || session.fixpointCancelled) return Preparation()
            if (session.isUnsatAtRoot || seeded is PropagationResult.Unsat) return Preparation(infeasible = true)
            val fixed = Array(source.numBoolVars) { session.boolValue(it) }
            val clauses = mutableListOf<Clause>()
            for (factor in source.factors) {
                if (cancellation()) return Preparation()
                val clause = factor as Clause
                charge(clause.literals.size.toLong())
                if (clause.literals.any { fixed[Lit.variable(it)]?.let { value -> Lit.evaluate(it, value) } == true }) {
                    continue
                }
                val remaining = clause.literals.filter { fixed[Lit.variable(it)] == null }.toIntArray()
                if (remaining.isEmpty()) return Preparation(infeasible = true)
                clauses.add(Clause(remaining))
            }
            val initial = Problem(
                source.numBoolVars, 0, emptyArray(), clauses.toTypedArray(),
                settings = source.settings, semantics = source.semantics,
            )
            val matrix = PresolveMatrixCodec.load(
                initial, control = token, foldSingleVar = false, seedUnitClauses = false,
            ) ?: return Preparation()
            val cursor = matrix.newCursor()
            for (round in 0 until 2) {
                if (cancellation()) return Preparation()
                val res = BoundedVariableElimination.eliminateOnMatrix(matrix, cursor, control = token)
                if (res.infeasible || matrix.infeasible) return Preparation(infeasible = true)
                if (!res.changed) break
            }
            if (cancellation()) return Preparation()
            val rebuild = matrix.composedRebuilds()
            val reduced = PresolveMatrixCodec.materialize(matrix, token) ?: return Preparation()
            if (cancellation()) return Preparation()
            val variables = reduced.factors.flatMap { (it as Clause).literals.map(Lit::variable) }
                .distinct().sorted().toIntArray()
            val mapping = IntArray(source.numBoolVars) { -1 }
            for (index in variables.indices) mapping[variables[index]] = index
            val compact: Array<Factor> = reduced.factors.map { factor ->
                val clause = factor as Clause
                charge(clause.literals.size.toLong())
                Clause(IntArray(clause.literals.size) { index ->
                    val literal = clause.literals[index]
                    Lit.make(mapping[Lit.variable(literal)], Lit.isPositive(literal))
                })
            }.toTypedArray()
            val problem = Problem(
                variables.size, 0, emptyArray(), compact,
                settings = source.settings, semantics = source.semantics,
            ).bake(token)
            if (cancellation()) return Preparation()
            return Preparation(ClausePrimalProjection(problem, fixed, variables, rebuild))
        }
    }
}
