package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongArrayList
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
// Each stack frame iterates one projection variable's domain lazily, descending into each feasible child before
// checking its siblings so stack storage stays O(depth). A feasible full assignment adds one to lower, an
// infeasible prefix is pruned from upper, and an undecided one stays in upper, so the result cannot claim
// exactness. Only the suffix tail whose product fits in Long is materialized; deeper subtrees above Long.MAX_VALUE
// are tracked by subtree count so exactness recovers if they are all pruned.
internal object AnytimeCounter {

    internal val ABOVE_LONG_MAX: BigInt = bigIntOf(Long.MAX_VALUE) + BIG_ONE

    private class Frame(
        val depth: Int,
        val varId: Int,
        val domain: IntDomain?,
        val assumptions: Assumptions,
    ) {
        val isBool: Boolean get() = domain == null
        var hasNext: Boolean = true
        var nextValue: Long = domain?.min ?: 0L

        fun consumeNext(): Long {
            val value = nextValue
            val dom = domain
            if (dom == null) {
                if (value == 0L) nextValue = 1L else hasNext = false
            } else {
                if (value == dom.max) hasNext = false else nextValue = dom.higher(value)
            }
            return value
        }
    }

    private class MassTracker(
        private val exactFromDepth: Int,
        private val suffixTail: LongArray,
    ) {
        var lower: BigInt = BIG_ZERO
        private var exactOpenMass: BigInt = BIG_ZERO
        private var overflowOpenCount: BigInt = BIG_ZERO
        private var exactUndecidedMass: BigInt = BIG_ZERO
        private var overflowUndecidedCount: BigInt = BIG_ZERO

        fun addOpenSubtrees(subtreeDepth: Int, count: BigInt) {
            if (subtreeDepth < exactFromDepth) {
                overflowOpenCount += count
            } else {
                exactOpenMass += count * bigIntOf(suffixTail[subtreeDepth - exactFromDepth])
            }
        }

        fun removeOneOpenSubtree(subtreeDepth: Int) {
            if (subtreeDepth < exactFromDepth) {
                overflowOpenCount -= BIG_ONE
            } else {
                exactOpenMass -= bigIntOf(suffixTail[subtreeDepth - exactFromDepth])
            }
        }

        fun addOneUndecidedSubtree(subtreeDepth: Int) {
            if (subtreeDepth < exactFromDepth) {
                overflowUndecidedCount += BIG_ONE
            } else {
                exactUndecidedMass += bigIntOf(suffixTail[subtreeDepth - exactFromDepth])
            }
        }

        fun snapshot(): ExactCountInterval {
            val upper = if (!overflowOpenCount.isZero() || !overflowUndecidedCount.isZero()) {
                ABOVE_LONG_MAX
            } else {
                lower + exactOpenMass + exactUndecidedMass
            }
            return ExactCountInterval(lower, upper)
        }
    }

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
        val (exactFromDepth, suffixTail) = buildSuffixTail(problem, boolVars, intVars, depth)

        val cancellation = config.cancellation
        if (cancellation.stoppedAfter() || !budget.take()) {
            val totalUpper = if (exactFromDepth > 0) ABOVE_LONG_MAX else bigIntOf(suffixTail[0])
            yield(ExactCountInterval(BIG_ZERO, totalUpper))
            return@sequence
        }

        val solver = BacktrackSolver(problem, LpSolveContext.Production)
        val mass = MassTracker(exactFromDepth, suffixTail)
        val stack = ArrayDeque<Frame>()

        fun newFrame(d: Int, assumptions: Assumptions): Frame {
            val isBool = d < boolVars.size
            val varId = if (isBool) boolVars[d] else intVars[d - boolVars.size]
            val dom = if (isBool) null else problem.rootIntDomain(varId)
            return Frame(d, varId, dom, assumptions)
        }

        // Root feasibility (and the trivial empty-projection case).
        when (solver.solve(checkParams(config, Assumptions.None))) {
            is SolveResult.Sat -> if (depth == 0) {
                mass.lower = BIG_ONE
            } else {
                mass.addOpenSubtrees(subtreeDepth = 1, count = domainSizeBig(problem, boolVars, intVars, 0))
                stack.addLast(newFrame(0, Assumptions.None))
            }

            is SolveResult.Unsat -> { /* count 0 */ }

            is SolveResult.Unknown -> mass.addOneUndecidedSubtree(subtreeDepth = 0)
        }

        yield(mass.snapshot())

        var sinceReport = 0L
        var cancelled = false
        while (stack.isNotEmpty() && budget.available && !cancelled) {
            val frame = stack.last()
            if (!frame.hasNext) {
                stack.removeLast()
                continue
            }
            if (cancellation.stoppedAfter()) {
                cancelled = true
                break
            }
            if (!budget.take()) break

            val raw = frame.consumeNext()
            val childAssumptions = if (frame.isBool) {
                frame.assumptions.withBool(frame.varId, raw == 1L)
            } else {
                frame.assumptions.withInt(frame.varId, raw)
            }
            sinceReport++
            val res = solver.solve(checkParams(config, childAssumptions))
            val childDepth = frame.depth + 1
            // A check replaces only this child's share; unchecked siblings retain their mass.
            mass.removeOneOpenSubtree(childDepth)
            when (res) {
                is SolveResult.Sat -> if (childDepth == depth) {
                    mass.lower += BIG_ONE
                } else {
                    mass.addOpenSubtrees(
                        subtreeDepth = childDepth + 1,
                        count = domainSizeBig(problem, boolVars, intVars, childDepth),
                    )
                    stack.addLast(newFrame(childDepth, childAssumptions))
                }

                is SolveResult.Unsat -> { /* pruned: this value contributes nothing */ }

                is SolveResult.Unknown -> mass.addOneUndecidedSubtree(childDepth)
            }

            if (sinceReport >= config.reportEvery) {
                sinceReport = 0
                yield(mass.snapshot())
            }
        }
        yield(mass.snapshot())
    }

    // Compute only the suffix tail whose product fits in Long: for N free Booleans this scans at most
    // 63 trailing coordinates instead of storing N dense big integers.
    private fun buildSuffixTail(
        problem: BakedProblem,
        boolVars: IntArray,
        intVars: IntArray,
        depth: Int,
    ): Pair<Int, LongArray> {
        var exactFromDepth = depth
        var tailProduct = 1L
        val reversedTail = LongArrayList()
        reversedTail.add(1L)
        for (d in depth - 1 downTo 0) {
            val sizeLong = domainSizeLongOrNull(problem, boolVars, intVars, d)
            if (sizeLong == null || (sizeLong > 1L && tailProduct > Long.MAX_VALUE / sizeLong)) {
                break
            }
            tailProduct *= sizeLong
            reversedTail.add(tailProduct)
            exactFromDepth = d
        }
        val suffixTail = LongArray(reversedTail.size) { reversedTail[reversedTail.size - 1 - it] }
        return exactFromDepth to suffixTail
    }

    private fun domainSizeLongOrNull(
        problem: BakedProblem,
        boolVars: IntArray,
        intVars: IntArray,
        d: Int,
    ): Long? {
        if (d < boolVars.size) return 2L
        val domain = problem.rootIntDomain(intVars[d - boolVars.size])
        domain.spanOrNull()?.let { return it.size.toLong() }
        val span = domain.max - domain.min
        if (span >= 0L && span < Long.MAX_VALUE) return span + 1L - domain.holeCount
        val exact = bigIntOf(domain.max) - bigIntOf(domain.min) + BIG_ONE - bigIntOf(domain.holeCount)
        return if (exact.fitsLong()) exact.toLongExact() else null
    }

    private fun domainSizeBig(
        problem: BakedProblem,
        boolVars: IntArray,
        intVars: IntArray,
        d: Int,
    ): BigInt {
        if (d < boolVars.size) return BIG_TWO
        val domain = problem.rootIntDomain(intVars[d - boolVars.size])
        return domain.spanOrNull()?.let { bigIntOf(it.size) }
            ?: (bigIntOf(domain.max) - bigIntOf(domain.min) + BIG_ONE - bigIntOf(domain.holeCount))
    }

    private fun checkParams(config: ExactCountConfig, assumptions: Assumptions) = BacktrackPresets.satOptimized(
        cancellation = config.cancellation,
    ).copy(
        assumptions = assumptions,
        maxDecisions = config.maxDecisionsPerCheck,
    )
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
