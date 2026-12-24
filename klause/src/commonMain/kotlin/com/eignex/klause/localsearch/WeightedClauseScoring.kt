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
    private val rows: Array<IntArray>,
    val variables: IntArray,
) {
    operator fun get(variable: Int): IntArray = rows.getOrNull(variable) ?: emptyIntArray()

    companion object {
        fun prepare(source: WeightedClauseSource, control: ExecutionControl): WeightedClauseOccurrences? {
            if (control()) return null
            val counts = IntArray(source.numOriginalBoolVars)
            var pending = 0L
            fun shouldStop(): Boolean {
                if (++pending < INITIALIZATION_BATCH) return false
                control.charge(pending)
                pending = 0
                return control()
            }
            for (literals in source.softLiterals) {
                for (literal in literals) {
                    counts[Lit.variable(literal)]++
                    if (shouldStop()) return null
                }
            }
            val rows = Array(counts.size) { emptyIntArray() }
            val variables = IntArrayList()
            for (variable in counts.indices) {
                val count = counts[variable]
                if (count != 0) {
                    rows[variable] = IntArray(count)
                    variables.add(variable)
                }
                counts[variable] = 0
                if (shouldStop()) return null
            }
            for (clause in source.softLiterals.indices) {
                for (literal in source.softLiterals[clause]) {
                    val variable = Lit.variable(literal)
                    rows[variable][counts[variable]++] = clause
                    if (shouldStop()) return null
                }
            }
            control.charge(pending)
            return if (control()) null else WeightedClauseOccurrences(rows, variables.toIntArray())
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
    private val flipped = IntHashSet()
    private val visited = IntHashSet()
    private var currentCostValid = false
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
            var violated = true
            for (literal in source.softLiterals[clause]) {
                if (++pending == INITIALIZATION_BATCH.toLong()) {
                    yield(pending)
                    pending = 0
                }
                if (Lit.evaluate(literal, current.boolValue(Lit.variable(literal)))) {
                    violated = false
                    break
                }
            }
            if (violated) cost.addDelta(source.softWeights[clause], 0, 1)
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
        var pending = 0L
        flipDelta(cost, current, variable) {
            if (++pending == INITIALIZATION_BATCH.toLong()) {
                charge(pending)
                pending = 0L
                if (cancellation() || checkpoint?.inspectionBudgetExhausted == true) {
                    // The move still commits. A partial cost is rebuilt before the assignment can publish.
                    invalidate()
                    return
                }
            }
        }
        if (pending > 0) charge(pending)
    }

    fun charge(units: Long) {
        if (checkpoint == null) cancellation.charge(units) else checkpoint.charge(units)
    }

    override fun deltaIfApplied(assignment: Assignment, move: Move): Double = delta(assignment, move) {}

    fun deltaBoolFlip(assignment: Assignment, variable: Int, poll: () -> Unit): Double {
        delta.clear()
        flipDelta(delta, assignment, variable, poll)
        return delta.toDouble()
    }

    fun delta(assignment: Assignment, move: Move, poll: () -> Unit): Double {
        delta.clear()
        when (move) {
            is Move.BoolFlip -> flipDelta(delta, assignment, move.varId, poll)
            is Move.Compound -> compoundDelta(assignment, move, poll)
            else -> Unit
        }
        return delta.toDouble()
    }

    private inline fun flipDelta(sum: ExactIntSum, assignment: Assignment, variable: Int, poll: () -> Unit) {
        for (clause in occurrences[variable]) {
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
        visited.clear()
        for (part in move.parts) {
            poll()
            if (part is Move.BoolFlip && !flipped.remove(part.varId)) flipped.add(part.varId)
        }
        flipped.forEach { variable ->
            for (clause in occurrences[variable]) {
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
}
