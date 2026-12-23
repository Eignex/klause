package com.eignex.klause.brute

import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.checkDiscreteFloatFactors
import com.eignex.klause.localsearch.discreteFloatFactorIds
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Optimizer
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.Solver
import com.eignex.klause.solver.SolverParams
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScore
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl
import com.eignex.kpermute.LongPermutation
import com.eignex.kpermute.longPermutation
import com.eignex.util.arrays.emptyIntArray
import kotlin.random.Random

/**
 * Per-call params for [BruteForceSolver], which is exact within its step budget.
 *
 *  - [randomSeed] — iteration order.
 *  - [minHammingDistance] / [recentWindow] — opt-in diversity filter on [BruteForceSolver.enumerate];
 *    `0` disables it.
 *  - [maxSteps] — cap on assignments visited per call; [Long.MAX_VALUE] exhausts the space. A capped
 *    [BruteForceSolver.minimize] returns the best sample seen rather than a proven optimum.
 */
data class BruteForceParams(
    val randomSeed: Long? = null,
    val minHammingDistance: Int = 0,
    val recentWindow: Int = 0,
    val maxSteps: Long = Long.MAX_VALUE,
    /**
     * Wall-clock-independent operation budget: one instruction is one assignment visited, the unit
     * [maxSteps] counts, and the smaller cap wins. `null` means no instruction cap.
     */
    val maxInstructions: Long? = null,
) : SolverParams {
    internal val effectiveStepCap: Long get() = minOf(maxSteps, maxInstructions ?: Long.MAX_VALUE)
}

/**
 * Exhaustive [Solver] / [Optimizer] for small-problem validation. Walks assignments in a
 * permuted order, yielding feasible ones or retaining the minimum objective.
 * Spaces exceeding [Long.MAX_VALUE] are split into chunks whose products fit a `Long`,
 * each with its own [LongPermutation]; chunk combinations are traversed lexicographically.
 * Only Boolean and integer variables are walked; each feasible discrete assignment yields one completion of the
 * real variables, and an assignment whose reals stay undecided withholds the proof.
 */
class BruteForceSolver(override val problem: BakedProblem) :
    Solver<BruteForceParams>,
    Optimizer<BruteForceParams> {

    private val chunks: List<Chunk> = buildChunks(problem)
    private val exactRows =
        if (problem.semantics.relaxesFeasibility) emptyIntArray() else problem.discreteFloatFactorIds()

    override fun describe(params: BruteForceParams): String =
        """
        brute-force
          enumeration: exhaustive
          chunks:      ${chunks.size}
        """.trimIndent()

    override fun solve(params: BruteForceParams): SolveResult {
        val budget = StepBudget(params.effectiveStepCap)
        val leaves = realLeaves()
        for (sample in walkWithBudget(params, budget, leaves)) {
            return SolveResult.Sat(sample)
        }
        return when {
            budget.capped -> SolveResult.Unknown(TerminationReason.BudgetExhausted, semantics = problem.semantics)
            leaves?.leftOpen == true ->
                SolveResult.Unknown(TerminationReason.Unsupported, semantics = problem.semantics)
            else -> SolveResult.Unsat(semantics = problem.semantics)
        }
    }

    /**
     * Lowest-scoring assignment [objective] admits within the step cap: the minimum over admitted points when
     * the walk exhausts the space, otherwise the best seen. An exhausted walk whose feasible points are all
     * rejected returns [MinimizeResult.Unknown] with [TerminationReason.SolutionsRejected].
     *
     * Real variables take the completion that minimizes a [LinearObjective]. Any other objective scores one feasible
     * completion of each discrete assignment, so a score that may read a real is never proved optimal.
     */
    override fun minimize(objective: Objective, params: BruteForceParams): MinimizeResult {
        // Linear values order by their coefficients, since sums past 2^53 can tie once rounded.
        val linear = objective as? LinearObjective
        val scorer = ObjectiveScorer.of(objective, problem.semantics)
        var bestScore = ObjectiveScore.NONE
        var best: Sample? = null
        var feasible = false
        val leaves = realLeaves(linear)
        // Another completion could score lower when the score reads a real that no engine minimizes.
        var open = leaves != null && linear == null && scorer.support?.realIds?.isEmpty() != true
        val budget = StepBudget(params.effectiveStepCap)
        for (s in walkWithBudget(params, budget, leaves)) {
            feasible = true
            leaves?.descent?.let { ray ->
                return MinimizeResult.Unbounded(s, objective.evaluate(s), ray).withSourceSemantics(problem.semantics)
            }
            val score = if (linear != null) ObjectiveScore.exact(linear.evaluateExact(s)) else scorer.incumbentScore(s)
            // Another completion of a refused point could be admitted.
            if (score == null && leaves != null && scorer.selects) open = true
            if (score == null) continue
            if (score < bestScore) {
                bestScore = score
                best = s
            }
        }
        val settled = !budget.capped && leaves?.leftOpen != true
        val stop = if (budget.capped) TerminationReason.BudgetExhausted else TerminationReason.Unsupported
        val reportedExact = bestScore.exact.takeIf { linear == null }
        return when {
            best != null && settled && !open ->
                MinimizeResult.Optimal(best, bestScore.value, exactObjective = reportedExact)
            best != null -> MinimizeResult.BestFound(best, bestScore.value, stop, exactObjective = reportedExact)
            // Feasible points exist, so the model is not refuted; none of them may be reported.
            feasible && !budget.capped -> MinimizeResult.Unknown(TerminationReason.SolutionsRejected)
            settled -> MinimizeResult.Infeasible()
            else -> MinimizeResult.Unknown(stop)
        }.withSourceSemantics(problem.semantics)
    }

    /** With replacement: each yield is the first satisfying assignment of a freshly seeded walk, so
     *  duplicates can reappear. */
    override fun samples(params: BruteForceParams): Sequence<Sample> = sequence {
        var seed = params.randomSeed ?: 0L
        while (true) {
            val first = walk(params.copy(randomSeed = seed)).firstOrNull() ?: return@sequence
            yield(first)
            seed += 0x9E3779B97F4A7C15uL.toLong()
        }
    }

    override fun enumerate(params: BruteForceParams): Sequence<Sample> = sequence {
        val window = ArrayDeque<Sample>()
        for (s in walk(params)) {
            if (farEnough(s, window, params.minHammingDistance)) {
                yield(s)
                if (params.recentWindow > 0) {
                    if (window.size >= params.recentWindow) window.removeFirst()
                    window.addLast(s)
                }
            }
        }
    }

    private fun walk(params: BruteForceParams): Sequence<Sample> =
        walkWithBudget(params, StepBudget(params.effectiveStepCap), realLeaves())

    // Null when a discrete assignment is the whole point.
    private fun realLeaves(objective: LinearObjective? = null): RealLeaves? =
        if (problem.numRealVars == 0) null else RealLeaves(problem, objective)

    private fun walkWithBudget(
        params: BruteForceParams,
        budget: StepBudget,
        leaves: RealLeaves?,
    ): Sequence<Sample> {
        val seed = params.randomSeed ?: 0L
        val state = LocalSearchState(problem, Random(seed))
        if (chunks.isEmpty()) {
            // No discrete variables: exactly one assignment to test.
            return sequence {
                if (!budget.consume()) return@sequence
                feasiblePoint(state, leaves)?.let { yield(it) }
            }
        }
        // Distinct sub-seeds keep equal-size chunks from walking in lock-step; overflow is harmless.
        val perms = chunks.mapIndexed { i, c ->
            longPermutation(size = c.totalSize, seed = seed + i * 0x9E3779B97F4A7C15uL.toLong())
        }
        return walkChunks(perms, depth = 0, state = state, budget = budget, leaves = leaves)
    }

    // One budget shared across every depth of the recursive `walkChunks`.
    private class StepBudget(var remaining: Long) {
        var capped: Boolean = false
            private set

        fun hasRemaining(): Boolean {
            if (remaining > 0) return true
            capped = true
            return false
        }

        fun consume(): Boolean {
            if (!hasRemaining()) return false
            remaining--
            return true
        }
    }

    // The assignment state holds as a feasible point, or null when its discrete part or its reals admit none. The state
    // sums binary64 rows in floating point, so exact semantics decide those over discrete variables exactly.
    private fun feasiblePoint(state: LocalSearchState, leaves: RealLeaves?): Sample? {
        state.recompute()
        val candidate = if (leaves != null || exactRows.isNotEmpty()) state.completionCandidate() ?: return null
        else state.assignment.snapshot().takeIf { state.cost == 0L } ?: return null
        if (checkDiscreteFloatFactors(problem, exactRows, candidate, ExecutionControl.Never) !is Completion.Witness) {
            return null
        }
        val point = if (leaves != null) leaves.complete(candidate) else candidate
        return point?.withSourceSemantics(problem.semantics)
    }

    private fun walkChunks(
        perms: List<LongPermutation>,
        depth: Int,
        state: LocalSearchState,
        budget: StepBudget,
        leaves: RealLeaves?,
    ): Sequence<Sample> = sequence {
        if (depth == perms.size) {
            if (!budget.consume()) return@sequence
            feasiblePoint(state, leaves)?.let { yield(it) }
            return@sequence
        }
        for (idx in perms[depth]) {
            if (!budget.hasRemaining()) return@sequence
            applyChunkIndex(chunks[depth], idx, state)
            yieldAll(walkChunks(perms, depth + 1, state, budget, leaves))
        }
    }

    // Mixed-radix decode: each dim consumes its radix from the running quotient.
    private fun applyChunkIndex(chunk: Chunk, idx: Long, state: LocalSearchState) {
        var remaining = idx
        for (dim in chunk.dims) {
            val digit = (remaining % dim.radix).toInt()
            remaining /= dim.radix
            when (dim.kind) {
                DimKind.BOOL -> state.assignment.setBool(dim.varId, digit == 1)

                // `digit` is an ordinal into the present values, not an offset from min:
                // holey domains (e.g. {0,2}) must enumerate real members, never the hole.
                DimKind.INT -> state.assignment.setInt(
                    dim.varId,
                    problem.rootIntDomain(dim.varId).values.valueAt(digit),
                )
            }
        }
    }

    private fun farEnough(candidate: Sample, window: ArrayDeque<Sample>, minDistance: Int): Boolean {
        if (minDistance <= 0 || window.isEmpty()) return true
        for (p in window) if (candidate.hammingDistanceTo(p) < minDistance) return false
        return true
    }

    private enum class DimKind { BOOL, INT }
    private data class Dim(val kind: DimKind, val varId: Int, val radix: Long)
    private data class Chunk(val dims: List<Dim>, val totalSize: Long)

    /** Shared constants and space gating for [BruteForceSolver]. */
    companion object {
        /** Largest per-chunk product. Stays well below [Long.MAX_VALUE] so adding one more
         *  dim's worth of multiplication can't overflow even for radix = Int.MAX_VALUE. */
        const val CHUNK_CAP: Long = 1L shl 60

        /** Default assignment-space cap for callers gating brute-force inclusion. */
        const val DEFAULT_MAX_SPACE: Long = 1_000_000L

        /** True when the total assignment space fits [cap]; the solver itself accepts any size. */
        fun fits(problem: BakedProblem, cap: Long = DEFAULT_MAX_SPACE): Boolean {
            val size = computeSpaceSize(problem)
            return size in 1..cap
        }

        // `Long.MAX_VALUE` on overflow.
        private fun computeSpaceSize(problem: BakedProblem): Long {
            var size = 1L
            repeat(problem.numBoolVars) {
                if (size > Long.MAX_VALUE / 2) return Long.MAX_VALUE
                size *= 2
            }
            for (v in 0 until problem.numIntVars) {
                val r = problem.rootIntDomain(v).valueCount
                if (r <= 0) return Long.MAX_VALUE
                if (size > Long.MAX_VALUE / r) return Long.MAX_VALUE
                size *= r
            }
            return size
        }

        // Dim order affects only the iteration shape, not correctness.
        private fun buildChunks(problem: BakedProblem): List<Chunk> {
            val dims = ArrayList<Dim>(problem.numBoolVars + problem.numIntVars)
            for (b in 0 until problem.numBoolVars) dims.add(Dim(DimKind.BOOL, b, 2L))
            for (i in 0 until problem.numIntVars) {
                dims.add(Dim(DimKind.INT, i, problem.rootIntDomain(i).valueCount))
            }
            val chunks = ArrayList<Chunk>()

            @Suppress("DoubleMutabilityForCollection") // reassigned each expansion step
            var current = ArrayList<Dim>()
            var currentSize = 1L
            for (dim in dims) {
                require(dim.radix in 1..CHUNK_CAP) {
                    "Variable radix ${dim.radix} (varId ${dim.varId}, kind ${dim.kind}) " +
                        "exceeds per-chunk cap $CHUNK_CAP"
                }
                if (currentSize > CHUNK_CAP / dim.radix) {
                    chunks.add(Chunk(current, currentSize))
                    current = ArrayList()
                    currentSize = 1L
                }
                current.add(dim)
                currentSize *= dim.radix
            }
            if (current.isNotEmpty()) chunks.add(Chunk(current, currentSize))
            return chunks
        }
    }
}
