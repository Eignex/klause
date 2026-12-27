package com.eignex.klause.localsearch

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.ExactIntSum

internal class WeightedClauseOccurrences private constructor(
    private val positiveRows: Array<IntArray>,
    private val negativeRows: Array<IntArray>,
    val variables: IntArray,
) {
    fun positive(variable: Int): IntArray = positiveRows.getOrNull(variable) ?: emptyIntArray()

    fun negative(variable: Int): IntArray = negativeRows.getOrNull(variable) ?: emptyIntArray()

    companion object {
        fun prepare(source: WeightedClauseSource, control: ExecutionControl): WeightedClauseOccurrences? {
            if (control()) return null
            val posCounts = IntArray(source.numOriginalBoolVars)
            val negCounts = IntArray(source.numOriginalBoolVars)
            var pending = 0L
            fun shouldStop(): Boolean {
                if (++pending < INITIALIZATION_BATCH) return false
                control.charge(pending)
                pending = 0
                return control()
            }
            for (literals in source.softLiterals) {
                for (literal in literals) {
                    val variable = Lit.variable(literal)
                    if (Lit.isPositive(literal)) posCounts[variable]++ else negCounts[variable]++
                    if (shouldStop()) return null
                }
            }
            val positiveRows = Array(posCounts.size) { emptyIntArray() }
            val negativeRows = Array(negCounts.size) { emptyIntArray() }
            val variables = IntArrayList()
            for (variable in posCounts.indices) {
                val pos = posCounts[variable]
                val neg = negCounts[variable]
                if (pos != 0) positiveRows[variable] = IntArray(pos)
                if (neg != 0) negativeRows[variable] = IntArray(neg)
                if (pos != 0 || neg != 0) variables.add(variable)
                posCounts[variable] = 0
                negCounts[variable] = 0
                if (shouldStop()) return null
            }
            for (clause in source.softLiterals.indices) {
                for (literal in source.softLiterals[clause]) {
                    val variable = Lit.variable(literal)
                    if (Lit.isPositive(literal)) {
                        positiveRows[variable][posCounts[variable]++] = clause
                    } else {
                        negativeRows[variable][negCounts[variable]++] = clause
                    }
                    if (shouldStop()) return null
                }
            }
            control.charge(pending)
            return if (control()) {
                null
            } else {
                WeightedClauseOccurrences(positiveRows, negativeRows, variables.toIntArray())
            }
        }
    }
}

internal class PreparedWeightedClauseObjective(
    val objective: WeightedClauseObjective,
    val occurrences: WeightedClauseOccurrences,
    val extendPooled: ((Sample, ExecutionControl) -> Sample?)? = null,
    val projectPooled: ((Sample, ExecutionControl) -> Sample?)? = null,
) : Objective by objective

internal class WeightedClauseScoring(
    private val objective: WeightedClauseObjective,
    private val occurrences: WeightedClauseOccurrences,
    private val current: Assignment,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val checkpoint: LocalSearchCheckpoint? = null,
) : IncrementalObjective {
    private val source = objective.source
    private val cost = ExactIntSum()
    private val delta = ExactIntSum()
    private val satCount = IntArray(source.numSoftClauses)
    private val flipped = IntHashSet()
    private val visited = IntHashSet()
    private val visitedList = IntArrayList()
    private var clauseSatDelta: IntArray? = null
    private var currentCostValid = false
    val isValid: Boolean get() = currentCostValid
    val variables: IntArray get() = occurrences.variables

    override fun evaluate(sample: Sample): Double = objective.evaluate(sample)

    override fun evaluate(assignment: Assignment): Double =
        if (assignment === current && currentCostValid) cost.toDouble() else objective.evaluate(assignment)

    fun invalidate() {
        currentCostValid = false
    }

    fun prepareCost(): Sequence<Long> = sequence {
        if (currentCostValid) return@sequence
        cost.clear()
        cost.addDelta(source.fixedCost, 0, 1)
        var pending = 0L
        for (clause in source.softLiterals.indices) {
            var satisfied = 0
            for (literal in source.softLiterals[clause]) {
                if (++pending == INITIALIZATION_BATCH.toLong()) {
                    yield(pending)
                    pending = 0
                }
                if (Lit.evaluate(literal, current.boolValue(Lit.variable(literal)))) {
                    satisfied++
                }
            }
            satCount[clause] = satisfied
            if (satisfied == 0) cost.addDelta(source.softWeights[clause], 0, 1)
        }
        currentCostValid = true
        if (pending > 0) yield(pending)
    }

    fun exactCost(): BigFraction {
        check(currentCostValid)
        return cost.toFraction()
    }

    fun beforeFlip(variable: Int) {
        if (!currentCostValid) return
        val wasTrue = current.boolValue(variable)
        val losing = if (wasTrue) occurrences.positive(variable) else occurrences.negative(variable)
        val gaining = if (wasTrue) occurrences.negative(variable) else occurrences.positive(variable)
        val weights = source.softWeights
        var pending = 0L
        for (clause in losing) {
            if (++pending == INITIALIZATION_BATCH.toLong()) {
                charge(pending)
                pending = 0L
                if (cancellation() || checkpoint?.inspectionBudgetExhausted == true) {
                    // The move still commits. A partial cost or satCount is rebuilt before reuse.
                    invalidate()
                    return
                }
            }
            val next = --satCount[clause]
            if (next == 0) cost.addDelta(weights[clause], 0, 1)
        }
        for (clause in gaining) {
            if (++pending == INITIALIZATION_BATCH.toLong()) {
                charge(pending)
                pending = 0L
                if (cancellation() || checkpoint?.inspectionBudgetExhausted == true) {
                    invalidate()
                    return
                }
            }
            val previous = satCount[clause]++
            if (previous == 0) cost.addDelta(weights[clause], 1, 0)
        }
        if (pending > 0) charge(pending)
    }

    fun charge(units: Long) {
        if (checkpoint == null) cancellation.charge(units) else checkpoint.charge(units)
    }

    override fun deltaIfApplied(assignment: Assignment, move: Move): Double = delta(assignment, move) {}

    fun deltaBoolFlip(assignment: Assignment, variable: Int, poll: () -> Unit): Double {
        delta.clear()
        if (currentCostValid && assignment === current) {
            flipDeltaIncremental(delta, variable, poll)
        } else {
            flipDeltaScan(delta, assignment, variable, poll)
        }
        return delta.toDouble()
    }

    fun delta(assignment: Assignment, move: Move, poll: () -> Unit): Double {
        delta.clear()
        when (move) {
            is Move.BoolFlip -> if (currentCostValid && assignment === current) {
                flipDeltaIncremental(delta, move.varId, poll)
            } else {
                flipDeltaScan(delta, assignment, move.varId, poll)
            }
            is Move.Compound -> compoundDelta(assignment, move, poll)
            else -> Unit
        }
        return delta.toDouble()
    }

    private inline fun flipDeltaIncremental(sum: ExactIntSum, variable: Int, poll: () -> Unit) {
        val wasTrue = current.boolValue(variable)
        val losing = if (wasTrue) occurrences.positive(variable) else occurrences.negative(variable)
        val gaining = if (wasTrue) occurrences.negative(variable) else occurrences.positive(variable)
        val weights = source.softWeights
        for (clause in losing) {
            poll()
            if (satCount[clause] == 1) sum.addDelta(weights[clause], 0, 1)
        }
        for (clause in gaining) {
            poll()
            if (satCount[clause] == 0) sum.addDelta(weights[clause], 1, 0)
        }
    }

    private inline fun flipDeltaScan(sum: ExactIntSum, assignment: Assignment, variable: Int, poll: () -> Unit) {
        scanClausesForFlip(sum, assignment, variable, occurrences.positive(variable), poll)
        scanClausesForFlip(sum, assignment, variable, occurrences.negative(variable), poll)
    }

    private inline fun scanClausesForFlip(
        sum: ExactIntSum,
        assignment: Assignment,
        variable: Int,
        clauses: IntArray,
        poll: () -> Unit,
    ) {
        for (clause in clauses) {
            poll()
            var previous = false
            var otherSatisfied = false
            for (literal in source.softLiterals[clause]) {
                poll()
                val id = Lit.variable(literal)
                val satisfied = Lit.evaluate(literal, assignment.boolValue(id))
                if (id == variable) {
                    previous = satisfied
                } else if (satisfied) {
                    otherSatisfied = true
                    break
                }
            }
            if (!otherSatisfied) {
                sum.addDelta(source.softWeights[clause], if (previous) 0 else 1, if (previous) 1 else 0)
            }
        }
    }

    private fun compoundDelta(assignment: Assignment, move: Move.Compound, poll: () -> Unit) {
        flipped.clear()
        for (part in move.parts) {
            poll()
            if (part is Move.BoolFlip && !flipped.remove(part.varId)) flipped.add(part.varId)
        }
        if (flipped.isEmpty()) return
        if (currentCostValid && assignment === current) {
            compoundDeltaIncremental(poll)
            return
        }
        visited.clear()
        flipped.forEach { variable ->
            scanCompoundClauses(assignment, occurrences.positive(variable), poll)
            scanCompoundClauses(assignment, occurrences.negative(variable), poll)
        }
    }

    private fun compoundDeltaIncremental(poll: () -> Unit) {
        val satDelta = clauseSatDelta ?: IntArray(source.numSoftClauses).also { clauseSatDelta = it }
        visited.clear()
        visitedList.clear()
        try {
            flipped.forEach { variable ->
                val wasTrue = current.boolValue(variable)
                val losing = if (wasTrue) occurrences.positive(variable) else occurrences.negative(variable)
                val gaining = if (wasTrue) occurrences.negative(variable) else occurrences.positive(variable)
                for (clause in losing) {
                    poll()
                    if (visited.add(clause)) visitedList.add(clause)
                    satDelta[clause]--
                }
                for (clause in gaining) {
                    poll()
                    if (visited.add(clause)) visitedList.add(clause)
                    satDelta[clause]++
                }
            }
            val weights = source.softWeights
            for (i in 0 until visitedList.size) {
                val clause = visitedList[i]
                val before = satCount[clause]
                val after = before + satDelta[clause]
                if ((before == 0) != (after == 0)) {
                    delta.addDelta(weights[clause], if (before == 0) 1 else 0, if (after == 0) 1 else 0)
                }
            }
        } finally {
            for (i in 0 until visitedList.size) satDelta[visitedList[i]] = 0
        }
    }

    private inline fun scanCompoundClauses(assignment: Assignment, clauses: IntArray, poll: () -> Unit) {
        for (clause in clauses) {
            poll()
            if (!visited.add(clause)) continue
            var previous = false
            var next = false
            for (literal in source.softLiterals[clause]) {
                poll()
                val id = Lit.variable(literal)
                val value = Lit.evaluate(literal, assignment.boolValue(id))
                previous = previous || value
                next = next || (value != flipped.contains(id))
                if (previous && next) break
            }
            delta.addDelta(source.softWeights[clause], if (previous) 0 else 1, if (next) 0 else 1)
        }
    }
}
