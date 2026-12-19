package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.circuit.FixedTourCompletion
import com.eignex.klause.factor.circuit.SuccessorRelocation
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PROPAGATION_PREPARATION_BATCH_SIZE
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.SingleIntObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class CircuitMoveCompletion private constructor(
    private val state: LocalSearchState,
    private val objective: SingleIntObjective,
    private val accounting: WorkMeter?,
) {
    private var assumptions = Assumptions.None
    private var revision = -1L
    private val recent by lazy(LazyThreadSafetyMode.NONE) { LinkedHashMap<Tour, Sample?>() }
    private var projectionSteps: Iterator<PropagationProblem?>? = null
    private var completion: FixedTourCompletion? = null
    private var funded: Boolean? = null

    fun propose(
        factorId: Int,
        sink: MoveSink,
        variables: IntArray,
        successors: IntArray,
        relocation: SuccessorRelocation,
        cancellation: ExecutionControl,
    ): Boolean {
        if (cancellation()) return false
        if (assumptions !== state.assumptions || revision != state.assignmentRevision) {
            assumptions = state.assumptions
            revision = state.assignmentRevision
            recent.clear()
        }
        val relocated = successors.copyOf().also(relocation::applyTo)
        for (node in variables.indices) {
            val v = variables[node]
            if (relocated[node] != successors[node] && !sink.allowsDefinedInt(v)) return false
        }
        val tour = Tour(factorId, relocated)
        val hasOwners = state.seeding.ownerInt != null
        val sample = if (!hasOwners && tour in recent) recent[tour] else {
            val repair = prepare(cancellation) ?: return false
            val retained = IntArrayList()
            if (hasOwners) {
                for (v in state.rootDomains.indices) {
                    if (!sink.allowsDefinedInt(v) && !assumptions.isFrozenInt(v)) retained.add(v)
                }
            }
            val point = repair.complete(
                variables, relocated, state.assignment, assumptions, retained.toIntArray(),
                cancellation, accounting,
            )
            if (cancellation()) return false
            if (!hasOwners) {
                if (recent.size == RETAINED_TOURS) recent.remove(recent.keys.first())
                recent[tour] = point
            }
            point
        } ?: return false
        val current = state.assignment.intValue(objective.varId)
        val value = sample.intValue(objective.varId)
        if (if (objective.ascending) value >= current else value <= current) return false
        val parts = parts(sink, sample) ?: return false
        if (parts.size < 2) return false
        sink.addCompound(parts)
        return true
    }

    private fun prepare(cancellation: ExecutionControl): FixedTourCompletion? {
        completion?.let { return it }
        val model = state.model
        if (funded == null) funded = admitsProjection(cancellation)
        if (funded != true) return null
        val steps = projectionSteps ?: PropagationProblem.preparation(model.problem, model.selection).also {
            projectionSteps = it
        }
        while (!cancellation()) {
            val projection = steps.next()
            accounting?.charge(PROPAGATION_PREPARATION_BATCH_SIZE.toLong())
            if (projection != null) {
                projectionSteps = null
                return FixedTourCompletion(projection, objective).also { completion = it }
            }
        }
        return null
    }

    private fun admitsProjection(cancellation: ExecutionControl): Boolean? {
        val model = state.model
        var visits = 0L
        try {
            for ((index, factor) in model.problem.factors.withIndex()) {
                visits++
                if (cancellation()) return null
                if (model.selection?.usesBuiltInPropagation(index) == false) return false
                val transitions = (factor as? Regular)?.transitions?.size ?: 0
                visits += maxOf(factor.intVars.size.toLong() + factor.boolVars.size,
                    factor.structuralKeyWeight.toLong()) + transitions
                if (visits > PREPARATION_INCIDENCE) return false
            }
            return true
        } finally {
            accounting?.charge(minOf(visits, PREPARATION_INCIDENCE))
        }
    }

    fun admits(factorId: Int, successors: IntArray, cancellation: ExecutionControl): Boolean {
        (state.refPayload[factorId] as? Boolean)?.let { return it }
        return SuccessorGuardSearch(state, cancellation, accounting).hasGuard(successors)?.also {
            state.refPayload[factorId] = it
        } == true
    }

    private fun parts(sink: MoveSink, point: Sample): List<Move>? {
        accounting?.charge(point.numIntVars.toLong() + point.numBoolVars)
        val parts = ArrayList<Move>()
        for (v in 0 until point.numIntVars) {
            val value = point.intValue(v)
            if (value == state.assignment.intValue(v)) continue
            if (value !in state.rootDomains[v] || !sink.allowsDefinedInt(v)) return null
            if (sink.allowsInt(v)) parts.add(Move.IntSet(v, value))
        }
        for (v in 0 until point.numBoolVars) {
            if (point.boolValue(v) == state.assignment.boolValue(v)) continue
            if (!sink.allowsDefinedBool(v)) return null
            if (sink.allowsBool(v)) parts.add(Move.BoolFlip(v))
        }
        return parts
    }

    private class Tour(private val factorId: Int, private val successors: IntArray) {
        override fun hashCode(): Int = 31 * factorId + successors.contentHashCode()
        override fun equals(other: Any?): Boolean =
            other is Tour && factorId == other.factorId && successors.contentEquals(other.successors)
    }

    companion object {
        fun create(
            state: LocalSearchState,
            objective: SingleIntObjective,
            accounting: WorkMeter? = null,
        ): CircuitMoveCompletion? {
            val problem = state.problem
            if (!state.model.refutesModel || problem.numRealVars > 0 ||
                objective.varId !in state.rootDomains.indices || state.rootDomains[objective.varId].isFixed ||
                problem.numFactors.toLong() + problem.numIntVars + problem.numBoolVars > PREPARATION_LIMIT
            ) return null
            return CircuitMoveCompletion(state, objective, accounting)
        }

        private const val PREPARATION_LIMIT = 32_768L
        private const val PREPARATION_INCIDENCE = 65_536L
        private const val RETAINED_TOURS = 64
    }
}

private class SuccessorGuardSearch(
    private val state: LocalSearchState,
    private val cancellation: ExecutionControl,
    private val accounting: WorkMeter?,
) {
    private var visits = 0
    private val seen = IntHashSet()
    private val pending = IntArrayDeque()

    fun hasGuard(successors: IntArray): Boolean? {
        successors.forEach(::enqueue)
        try {
            while (pending.isNotEmpty()) {
                val variable = pending.removeFirst()
                for (id in state.projection.intOccurrences[variable]) {
                    if (cancellation()) return null
                    if (!spend(1)) return false
                    when (val factor = state.problem.factors[id]) {
                        is Linear -> when {
                            factor.isPlainIntegerRow -> affineAlias(variable, factor)?.let(::enqueue)
                            factor.isReifiedIntegerRow -> if (guardedPredicate(variable, factor)) return true
                        }
                        is ComparisonClause -> if (comparesAsGuard(variable, factor)) return true
                    }
                }
            }
            return false
        } finally {
            accounting?.charge(visits.toLong() + seen.size)
        }
    }

    private fun enqueue(variable: Int) {
        if (!state.rootDomains[variable].isFixed && seen.add(variable)) pending.addLast(variable)
    }

    private fun affineAlias(variable: Int, row: Linear): Int? {
        val constants = row.integerConstants ?: return null
        if (row.op != LinearOp.EQ || row.vars.size != 2 || !spend(2)) return null
        if ((0..1).any { constants.coeff(it) != 1L && constants.coeff(it) != -1L }) return null
        return if (row.vars[0] == variable) row.vars[1] else row.vars[0]
    }

    private fun guardedPredicate(variable: Int, row: Linear): Boolean {
        if ((row.op != LinearOp.EQ && row.op != LinearOp.NE) || !spend(row.vars.size)) return false
        if (row.vars.any { it != variable && !state.rootDomains[it].isFixed }) return false
        for (id in state.projection.boolOccurrences[row.activatorBoolVar]) {
            if (!spend(1)) return false
            val factor = state.problem.factors[id]
            if (factor is Clause && factor.literals.size > 1) return true
        }
        return false
    }

    private fun comparesAsGuard(variable: Int, clause: ComparisonClause): Boolean =
        spend(clause.vars.size) && clause.vars.any { it != variable } &&
            clause.vars.indices.any { clause.vars[it] == variable && clause.ops[it] == LinearOp.NE }

    private fun spend(count: Int): Boolean {
        if (count > GUARD_VISITS - visits) return false
        visits += count
        return true
    }
}

private const val GUARD_VISITS = 8_192
