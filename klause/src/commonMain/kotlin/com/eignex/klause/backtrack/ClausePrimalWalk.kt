package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import kotlin.random.Random

internal class ClausePrimalWalk(
    sample: Sample,
    private val factors: Array<out Factor>,
    private val costs: List<Int>,
    private val pins: Assumptions,
    seed: Long?,
    private val nodeBudget: NodeBudget?,
    cancellation: ExecutionControl = ExecutionControl.Never,
) {
    constructor(
        sample: Sample,
        clauses: List<Clause>,
        costs: List<Int>,
        pins: Assumptions,
        seed: Long?,
        nodeBudget: NodeBudget?,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ) : this(sample, clauses.toTypedArray(), costs, pins, seed, nodeBudget, cancellation)

    private val values = sample.bools
    private val occurrenceStarts: IntArray
    private val occurrenceClauses: IntArray
    private val counts = IntArray(factors.size)
    private val weights = LongArray(factors.size) { 1L }
    private val unsatisfied = IntArray(factors.size)
    private val positions = IntArray(factors.size) { -1 }
    private var unsatisfiedSize = 0
    private val random = Random(seed ?: 0L)
    private var saved: BooleanArray? = null
    private val fixed = DynamicBits(values.size).apply { reserve(values.size) }
    private val satisfied = DynamicBits(factors.size).apply { reserve(factors.size) }
    private var visits = 0L
    private var trialMoves = 0
    private var contradiction = false

    // Scoring and flips visit clause literals directly rather than invoking the generic local-search evaluator.
    val work: Long get() = visits / PROPAGATION_WORK_PER_NODE

    init {
        visits += 2L * values.size + 4L * factors.size
        val degree = IntArray(values.size)
        val seenClause = IntArray(values.size) { -1 }
        var totalOccurrences = 0
        for (index in factors.indices) {
            val clause = factors[index] as Clause
            for (literal in clause.literals) {
                visits++
                val variable = Lit.variable(literal)
                if (seenClause[variable] != index) {
                    seenClause[variable] = index
                    degree[variable]++
                    totalOccurrences++
                }
                if (Lit.evaluate(literal, values[variable])) counts[index]++
            }
            require(counts[index] > 0)
        }
        occurrenceStarts = IntArray(values.size + 1)
        var offset = 0
        for (variable in values.indices) {
            occurrenceStarts[variable] = offset
            offset += degree[variable]
            degree[variable] = occurrenceStarts[variable]
        }
        occurrenceStarts[values.size] = offset
        occurrenceClauses = IntArray(totalOccurrences)
        seenClause.fill(-1)
        for (index in factors.indices) {
            val clause = factors[index] as Clause
            for (literal in clause.literals) {
                val variable = Lit.variable(literal)
                if (seenClause[variable] != index) {
                    seenClause[variable] = index
                    occurrenceClauses[degree[variable]++] = index
                }
            }
        }
        val costly = BooleanArray(values.size)
        for (variable in costs) {
            visits++
            costly[variable] = true
        }
        for (variable in values.indices) {
            visits++
            if (cancellation()) break
            if (values[variable] && !costly[variable] &&
                pins.boolValueOrNull(variable) == null && score(variable) == 0L
            ) {
                flip(variable)
            }
        }
    }

    fun begin(variable: Int, cancellation: ExecutionControl) {
        check(saved == null)
        saved = values.copyOf()
        visits += values.size
        trialMoves = 0
        contradiction = false
        flip(variable)
        deriveUnits(cancellation)
    }

    fun advance(cancellation: ExecutionControl, workLimit: Long): Boolean? {
        val startWork = work
        while (!contradiction && unsatisfiedSize > 0 && trialMoves < values.size) {
            if (cancellation() || (workLimit >= 0L && work - startWork >= workLimit)) return null
            if (nodeBudget?.allowance?.movesLeft() == 0L) return null
            val clause = factors[unsatisfied[random.nextInt(unsatisfiedSize)]] as Clause
            visits += clause.literals.size
            val candidates = clause.literals.map { Lit.variable(it) }.distinct().filter { !fixed[it] }
            if (candidates.isEmpty()) {
                contradiction = true
                break
            }
            val selected = if (random.nextInt(5) == 0) {
                candidates[random.nextInt(candidates.size)]
            } else {
                var scores = candidates.map { score(it) }
                if (scores.max() <= 0L) {
                    for (index in 0 until unsatisfiedSize) {
                        visits++
                        val id = unsatisfied[index]
                        weights[id] = (weights[id] + 1L).coerceAtMost(1_000_000_000L)
                    }
                    scores = candidates.map { score(it) }
                }
                val best = scores.max()
                val choices = candidates.indices.filter { scores[it] == best }
                candidates[choices[random.nextInt(choices.size)]]
            }
            flip(selected)
            visits++
            trialMoves++
            nodeBudget?.allowance?.spendMoves(1L)
        }
        val feasible = !contradiction && unsatisfiedSize == 0
        if (!feasible) {
            val previous = checkNotNull(saved)
            for (variable in values.indices) {
                visits++
                if (values[variable] != previous[variable]) flip(variable)
            }
            check(unsatisfiedSize == 0)
        }
        saved = null
        return feasible
    }

    fun sample(): Sample {
        check(saved == null && unsatisfiedSize == 0)
        visits += values.size
        return Sample(values.copyOf(), longArrayOf())
    }

    private fun score(variable: Int): Long {
        var score = 0L
        for (pos in occurrenceStarts[variable] until occurrenceStarts[variable + 1]) {
            val index = occurrenceClauses[pos]
            val clause = factors[index] as Clause
            visits += clause.literals.size
            val before = counts[index]
            var after = before
            for (literal in clause.literals) {
                if (Lit.variable(literal) == variable) {
                    after += if (Lit.evaluate(literal, values[variable])) -1 else 1
                }
            }
            if (before == 0 && after > 0) score += weights[index]
            if (before > 0 && after == 0) score -= weights[index]
        }
        return score
    }

    private fun flip(variable: Int) {
        values[variable] = !values[variable]
        for (pos in occurrenceStarts[variable] until occurrenceStarts[variable + 1]) {
            val index = occurrenceClauses[pos]
            val before = counts[index]
            val clause = factors[index] as Clause
            visits += clause.literals.size
            for (literal in clause.literals) {
                if (Lit.variable(literal) == variable) {
                    counts[index] += if (Lit.evaluate(literal, values[variable])) 1 else -1
                }
            }
            if (before > 0 && counts[index] == 0) {
                positions[index] = unsatisfiedSize
                unsatisfied[unsatisfiedSize++] = index
            } else if (before == 0 && counts[index] > 0) {
                val position = positions[index]
                val last = unsatisfied[--unsatisfiedSize]
                unsatisfied[position] = last
                positions[last] = position
                positions[index] = -1
            }
        }
    }

    private fun deriveUnits(cancellation: ExecutionControl) {
        visits += 2L * values.size + 2L * factors.size + costs.size + pins.numBools
        val assignments = IntArray(values.size) { -1 }
        val remaining = IntArray(factors.size) { (factors[it] as Clause).literals.size }
        satisfied.clear()
        val queue = IntArrayDeque()
        for (variable in costs) queue.addLast(Lit.make(variable, values[variable]))
        pins.forEachBool { variable, value -> queue.addLast(Lit.make(variable, value)) }
        fixed.clear()
        while (queue.isNotEmpty()) {
            if (cancellation()) {
                contradiction = true
                return
            }
            val queued = queue.removeFirst()
            val variable = Lit.variable(queued)
            val value = Lit.isPositive(queued)
            if (assignments[variable] >= 0) {
                if ((assignments[variable] == 1) != value) contradiction = true
                if (contradiction) return
                continue
            }
            assignments[variable] = if (value) 1 else 0
            fixed[variable] = true
            if (values[variable] != value) flip(variable)
            for (pos in occurrenceStarts[variable] until occurrenceStarts[variable + 1]) {
                val index = occurrenceClauses[pos]
                val clause = factors[index] as Clause
                visits += 3L * clause.literals.size
                remaining[index] -= clause.literals.count { Lit.variable(it) == variable }
                if (clause.literals.any { Lit.variable(it) == variable && Lit.evaluate(it, value) }) {
                    satisfied[index] = true
                }
                if (satisfied[index]) continue
                if (remaining[index] == 0) {
                    contradiction = true
                    return
                }
                if (remaining[index] == 1) {
                    val literal = clause.literals.first { assignments[Lit.variable(it)] < 0 }
                    queue.addLast(literal)
                }
            }
        }
    }
}
