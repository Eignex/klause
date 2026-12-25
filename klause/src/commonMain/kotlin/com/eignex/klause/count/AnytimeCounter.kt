package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

// Anytime exact projected counting. Independent Boolean clause components multiply their intervals; other models
// use depth-first feasibility search over the whole projection.
//
// Each node is a solver-proven feasible prefix of the projection variables. Expanding it pins the next variable to
// each value: a feasible full assignment adds one to lower, a feasible prefix becomes a child, an infeasible one is
// pruned from upper, and an undecided one stays in upper, so the result cannot claim exactness. upper is lower plus
// the open and undecided subtree sizes, where a subtree at depth d has at most Π domain-sizes[d..] completions.
// lower only rises and upper only falls; an upper bound beyond Long is reported as Long.MAX_VALUE.
internal object AnytimeCounter {

    private class Node(val depth: Int, val bools: Map<Int, Boolean>, val ints: Map<Int, Long>)

    fun run(problem: BakedProblem, config: ExactCountConfig): Sequence<Count> = sequence {
        val budget = CountCheckBudget(config.maxChecks)
        val intervals = if (config.cancellation()) {
            traverse(problem, config, budget)
        } else {
            val components = BooleanCountComponents.partition(problem, config)
            components?.run(config, budget) ?: traverse(problem, config, budget)
        }
        for (interval in intervals) yield(interval.snapshot(problem))
    }

    internal fun monolithic(problem: BakedProblem, config: ExactCountConfig): Sequence<Count> =
        traverse(problem, config, CountCheckBudget(config.maxChecks)).map { it.snapshot(problem) }

    internal fun traverse(
        problem: BakedProblem,
        config: ExactCountConfig,
        budget: CountCheckBudget,
    ): Sequence<ExactCountInterval> = sequence {
        val boolVars = config.samplingSet?.distinct()?.toIntArray()
            ?: if (config.intSamplingSet == null) problem.allBoolVars() else emptyIntArray()
        val intVars = config.intSamplingSet?.distinct()?.toIntArray()
            ?: if (config.samplingSet == null) IntArray(problem.numIntVars) { it } else emptyIntArray()
        val depth = boolVars.size + intVars.size

        // suffix[d] = number of possible value combinations of projection vars d..depth-1.
        val suffix = Array(depth + 1) { BIG_ONE }
        for (d in depth - 1 downTo 0) {
            val sizeAtD = if (d < boolVars.size) {
                BIG_TWO
            } else {
                val domain = problem.rootIntDomain(intVars[d - boolVars.size])
                domain.spanOrNull()?.let { bigIntOf(it.size) }
                    ?: (bigIntOf(domain.max) - bigIntOf(domain.min) + BIG_ONE - bigIntOf(domain.holeCount))
            }
            suffix[d] = sizeAtD * suffix[d + 1]
        }

        val cancellation = config.cancellation
        if (cancellation.stoppedAfter() || !budget.take()) {
            yield(ExactCountInterval(BIG_ZERO, suffix[0]))
            return@sequence
        }
        val solver = BacktrackSolver(problem, LpSolveContext.Production)
        var lower = BIG_ZERO
        var openMass = BIG_ZERO // Includes unchecked children of a partially expanded node.
        var undecidedMass = BIG_ZERO

        fun snapshot() = ExactCountInterval(lower, lower + openMass + undecidedMass)

        // Root feasibility (and the trivial empty-projection case).
        when (solver.solve(checkParams(config, Assumptions.None))) {
            is SolveResult.Sat -> if (depth == 0) {
                lower = BIG_ONE
            } else {
                openMass = suffix[0]
            }

            is SolveResult.Unsat -> { /* count 0 */ }

            is SolveResult.Unknown -> undecidedMass = suffix[0]
        }

        val stack = ArrayDeque<Node>()
        if (depth > 0 && !openMass.isZero()) stack.addLast(Node(0, emptyMap(), emptyMap()))
        yield(snapshot())

        var sinceReport = 0L
        var cancelled = false
        while (stack.isNotEmpty() && budget.available && !cancelled) {
            val node = stack.removeLast()
            val d = node.depth
            val isBool = d < boolVars.size
            val varId = if (isBool) boolVars[d] else intVars[d - boolVars.size]
            val values = if (isBool) sequenceOf(0L, 1L) else valuesOf(problem, varId)

            for (raw in values) {
                if (cancellation.stoppedAfter()) {
                    cancelled = true
                    break
                }
                if (!budget.take()) break
                val childBools = if (isBool) node.bools + (varId to (raw == 1L)) else node.bools
                val childInts = if (isBool) node.ints else node.ints + (varId to raw)
                sinceReport++
                val res = solver.solve(checkParams(config, Assumptions(bools = childBools, ints = childInts)))
                // A check replaces only this child's share; unchecked siblings retain their mass.
                openMass -= suffix[d + 1]
                when (res) {
                    is SolveResult.Sat ->
                        if (d + 1 == depth) {
                            lower += BIG_ONE
                        } else {
                            stack.addLast(Node(d + 1, childBools, childInts))
                            openMass += suffix[d + 1]
                        }

                    is SolveResult.Unsat -> { /* pruned: this value contributes nothing */ }

                    is SolveResult.Unknown -> undecidedMass += suffix[d + 1]
                }
            }

            if (sinceReport >= config.reportEvery) {
                sinceReport = 0
                yield(snapshot())
            }
        }
        yield(snapshot())
    }

    private fun checkParams(config: ExactCountConfig, assumptions: Assumptions) = BacktrackPresets.satOptimized(
        cancellation = config.cancellation,
    ).copy(
        assumptions = assumptions,
        maxDecisions = config.maxDecisionsPerCheck,
    )

    private fun valuesOf(problem: BakedProblem, intVar: Int): Sequence<Long> {
        val domain = problem.rootIntDomain(intVar)
        return generateSequence(domain.min) { value ->
            if (value == domain.max) null else domain.higher(value)
        }
    }
}

internal class CountCheckBudget(private val limit: Long) {
    private var used = 0L
    val available: Boolean get() = used < limit

    fun take(): Boolean {
        if (!available) return false
        used++
        return true
    }
}

internal data class ExactCountInterval(val lower: BigInt, val upper: BigInt) {
    operator fun times(other: ExactCountInterval) = ExactCountInterval(lower * other.lower, upper * other.upper)

    fun snapshot(problem: BakedProblem): Count {
        val lo = clampToLong(lower)
        val hi = clampToLong(upper)
        return Count(
            estimate = lo + (hi - lo) / 2,
            lower = lo,
            upper = hi,
            exact = lower == upper && lower.fitsLong(),
            confidence = 1.0,
            semantics = problem.semantics,
        )
    }

    private fun clampToLong(mass: BigInt): Long =
        if (mass.fitsLong()) mass.toLongExact() else Long.MAX_VALUE
}
