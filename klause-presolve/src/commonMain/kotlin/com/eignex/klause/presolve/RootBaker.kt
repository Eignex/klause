package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.powerOfTwo
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import kotlin.random.Random

/**
 * Bake-time root probing, owned by the presolve lane rather than the immutable model.
 *
 * The propagation projection performs the cheap base bake; the failed-literal and singleton arc
 * consistency (SAC) probing tiers live here so the engine never depends on `presolve`.
 *
 * SAC: Debruyne and Bessière, "Some Practicable Filtering Techniques for the Constraint Satisfaction
 * Problem", IJCAI 1997, https://mlanthology.org/ijcai/1997/debruyne1997ijcai-some
 */
object RootBaker {

    /**
     * [problem] re-baked with the deductions of the [config]-enabled probing tiers. Returns [problem]
     * unchanged when no tier is enabled, it is an already-folded pass view, or its base bake is `Unsat`.
     */
    fun reseed(problem: BakedProblem, config: BakeConfig): BakedProblem =
        reseed(problem, config, problem.cancellation, tuning = null)

    @InternalKlauseApi
    fun reseed(
        problem: BakedProblem,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning? = PresolveTuning.DEFAULT,
    ): BakedProblem {
        if (!config.anyEnabled || problem.alreadyFolded) return problem
        val extra = bakeInternal(problem, config, cancellation, tuning)
        return fold(problem, extra, cancellation)
    }

    @InternalKlauseApi
    fun reseedBounded(
        problem: BakedProblem,
        config: BakeConfig,
        cancellation: ExecutionControl = problem.cancellation,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): BakedProblem {
        val base = problem.baked
        if (base !is PropagationResult.Implied) return problem
        var fixpointComplete = true
        val extra = observeTier(problem, PresolvePass.PROBE_INT_HOLES, base, cancellation) { initial, token ->
            val outcome = BoundedIntegerProbing.bakeWithStatus(problem, initial, config, token, tuning)
            fixpointComplete = outcome.complete
            outcome.result
        }
        if (extra === problem.baked) return problem
        // Bounded integer probing propagates every refuted value to fixpoint inside its live session, so folding
        // `extra` directly into `problem` avoids running a redundant third full-model root bake unless an exclusion
        // went unpropagated at the probe cap or cancellation.
        return if (extra !is PropagationResult.Unsat && !fixpointComplete) {
            fold(problem, extra, cancellation)
        } else {
            BakedProblem.overSameColumns(
                base = problem,
                domains = problem.rootIntDomains(),
                factors = problem.factors,
                trustedRootDeductions = extra,
                trustedRootBakeComplete = extra is PropagationResult.Unsat || problem.rootBakeComplete,
                alreadyFolded = extra is PropagationResult.Unsat,
                impliedFactorMask = problem.impliedFactorMask,
                cancellation = cancellation,
            )
        }
    }

    // Re-bakes [problem] over its columns with updated factors/domains and optional probing tiers.
    @Suppress("LongParameterList")
    @InternalKlauseApi
    fun rebuild(
        problem: BakedProblem,
        factors: Array<Factor> = problem.factors,
        intDomains: Array<IntDomain> = problem.rootIntDomains(),
        bakeConfig: BakeConfig = BakeConfig.NONE,
        numBoolVars: Int = problem.numBoolVars,
        seedDeductions: PropagationResult = PropagationResult.Implied.EMPTY,
        impliedFactorMask: BooleanArray? = null,
        hasSymmetryBreaking: Boolean = false,
        cancellation: ExecutionControl = problem.cancellation,
        realLower: DoubleArray = problem.realLower,
        realUpper: DoubleArray = problem.realUpper,
    ): BakedProblem = reseed(
        BakedProblem.overSameColumns(
            problem,
            intDomains,
            factors,
            seedDeductions = seedDeductions,
            numBoolVars = numBoolVars,
            impliedFactorMask = impliedFactorMask,
            hasSymmetryBreaking = hasSymmetryBreaking,
            realLower = realLower,
            realUpper = realUpper,
            cancellation = cancellation,
        ),
        bakeConfig,
    )

    private fun fold(
        problem: BakedProblem,
        extra: PropagationResult,
        cancellation: ExecutionControl = problem.cancellation,
    ): BakedProblem = if (extra === problem.baked) {
        problem
    } else {
        rebuild(
            problem = problem,
            seedDeductions = extra,
            impliedFactorMask = problem.impliedFactorMask,
            hasSymmetryBreaking = problem.hasSymmetryBreaking,
            cancellation = cancellation,
        )
    }

    /**
     * The base bake of [problem] merged with every finding of the [config]-enabled probing tiers. A fired
     * deadline yields a sound partial bake, since probing only ever tightens.
     */
    fun bake(problem: BakedProblem, config: BakeConfig): PropagationResult =
        bakeInternal(problem, config, problem.cancellation, tuning = null)

    private fun bakeInternal(
        problem: BakedProblem,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning?,
    ): PropagationResult {
        val base = problem.baked
        if (base !is PropagationResult.Implied) return base
        if (!config.anyEnabled) return base
        var result: PropagationResult = base
        if (config.probeFailedLiterals) {
            result = observeTier(problem, PresolvePass.PROBE_FAILED_LITERALS, result, cancellation) { initial, token ->
                BoundedIntegerProbing.bakeBools(problem, initial, token)
            }
            if (result is PropagationResult.Unsat) return result
        }
        if (config.probeIntBounds || config.probeIntHoles) {
            // Both tiers share weights so a failed probe steers subsequent integer candidates.
            val factorWeights by lazy { DoubleArray(problem.numFactors) { 1.0 } }
            val rng by lazy { Random(config.probeSeed) }
            result = observeTier(problem, PresolvePass.PROBE_INT_BOUNDS, result, cancellation) { initial, token ->
                val mode = IntProbeMode(
                    includeBounds = true, includeHoles = false, factorWeights = factorWeights, rng = rng,
                )
                BoundedIntegerProbing.bakeIntWithStatus(
                    problem, initial, config, sacBudgetSlice(token, tuning), mode,
                ).result
            }
            if (result is PropagationResult.Unsat) return result
            if (config.probeIntHoles) {
                result = observeTier(problem, PresolvePass.PROBE_INT_HOLES, result, cancellation) { initial, token ->
                    val mode = IntProbeMode(
                        includeBounds = false, includeHoles = true, factorWeights = factorWeights, rng = rng,
                    )
                    BoundedIntegerProbing.bakeIntWithStatus(
                        problem, initial, config, sacBudgetSlice(token, tuning), mode,
                    ).result
                }
            }
        }
        return result
    }

    private fun sacBudgetSlice(token: ExecutionControl, tuning: PresolveTuning?): ExecutionControl {
        if (tuning == null) return token
        val budget = token.presolveBudget() ?: return token
        return budget.passSlice(
            tuning.exhaustivePassWorkLimit,
            PresolveTuning.DEFAULT.exhaustivePassWorkLimit,
            token,
        )
    }

    private fun observeTier(
        problem: BakedProblem,
        pass: PresolvePass,
        base: PropagationResult,
        cancellation: ExecutionControl = problem.cancellation,
        action: (PropagationResult.Implied, ExecutionControl) -> PropagationResult,
    ): PropagationResult {
        val budget = cancellation.presolveBudget()
        val token = budget?.observeStops(cancellation) ?: cancellation
        return budget.observe(pass, PresolveLane.FINITE, { problem.presolveSize() }) { invocation ->
            when {
                !pass.namespaceEligible(problem) -> {
                    invocation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                    base
                }
                token() -> base
                else -> action(base as PropagationResult.Implied, token).also { result ->
                    if (result is PropagationResult.Implied && result !== base) {
                        invocation?.recordTierYield(problem, base, result)
                    }
                    if (result is PropagationResult.Unsat) {
                        invocation?.outcome = PresolveInvocationOutcome.REFUTED
                    } else if (result !== base && invocation?.outcome != PresolveInvocationOutcome.INTERRUPTED) {
                        invocation?.outcome = PresolveInvocationOutcome.CHANGED
                    }
                }
            }
        }
    }

    private fun PresolveInvocation.recordTierYield(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        result: PropagationResult.Implied,
    ) {
        fixedColumns = result.numBools + result.numInts - base.numBools - base.numInts
        val narrowed = IntHashSet()
        val known = base.deductions
        val found = result.deductions
        for (i in found.intMinKeys.indices) {
            val v = found.intMinKeys[i]
            val previous = known.intMinOrNull(v) ?: problem.rootIntDomain(v).min
            if (found.intMinValues[i] > previous && result.intValueOrNull(v) == null) narrowed.add(v)
        }
        for (i in found.intMaxKeys.indices) {
            val v = found.intMaxKeys[i]
            val previous = known.intMaxOrNull(v) ?: problem.rootIntDomain(v).max
            if (found.intMaxValues[i] < previous && result.intValueOrNull(v) == null) narrowed.add(v)
        }
        if (found.intHoleVarIds.isNotEmpty()) {
            val previousHoles = HashMap<Int, LongHashSet>()
            known.forEachIntHole { v, value -> previousHoles.getOrPut(v) { LongHashSet() }.add(value) }
            found.forEachIntHole { v, value ->
                if (result.intValueOrNull(v) == null && previousHoles[v]?.contains(value) != true) narrowed.add(v)
            }
        }
        for (i in found.intSetKeys.indices) {
            val v = found.intSetKeys[i]
            val previous = known.intSetKeys.binarySearchInt(v)
            val size = found.intSetOffsets[i + 1] - found.intSetOffsets[i]
            if (previous < 0 || size < known.intSetOffsets[previous + 1] - known.intSetOffsets[previous]) {
                narrowed.add(v)
            }
        }
        narrowedColumns = result.numInts - base.numInts + narrowed.size
    }

    // Descending `Σ factorWeights(f) / dom(v)`, spending the budget first on heavily constrained variables;
    // conflict weights steer later passes toward related variables (Boussemart, Hemery, Lecoutre and Sais,
    // "Boosting Systematic Search by Weighting Constraints", ECAI 2004). Seeded random ties avoid id bias.
    @InternalKlauseApi
    fun sacProbeOrder(
        problem: BakedProblem,
        acc: PropagationResult.Implied,
        factorWeights: DoubleArray,
        rng: Random,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): IntArray {
        val numIntVars = problem.numIntVars
        val intOccurrences by lazy { PropagationProblem(problem).intOccurrences }
        val scores = DoubleArray(numIntVars) { v ->
            if (cancellation.stoppedAfter()) return@DoubleArray Double.NEGATIVE_INFINITY
            if (acc.intValueOrNull(v) != null) return@DoubleArray Double.NEGATIVE_INFINITY
            val orig = problem.rootIntDomain(v)
            val lo = acc.deductions.intMinOrNull(v) ?: orig.min
            val hi = acc.deductions.intMaxOrNull(v) ?: orig.max
            // The unsigned distance always fits, but the full signed range contains 2^64 values.
            val span = hi.toULong() - lo.toULong()
            val dom = if (span == ULong.MAX_VALUE) powerOfTwo(Long.SIZE_BITS) else (span + 1uL).toDouble()
            var wdeg = 0.0
            val occ = intOccurrences[v]
            for (i in occ.indices) {
                cancellation.charge(1)
                if (i and 63 == 0 && cancellation()) break
                wdeg += factorWeights[occ[i]]
            }
            wdeg / dom
        }
        if (cancellation()) return IntArray(0)
        val tie = IntArray(numIntVars) { rng.nextInt() }
        val order = argsortBy(numIntVars) { a, b ->
            val sa = scores[a]
            val sb = scores[b]
            if (sa != sb) sb.compareTo(sa) else tie[a].compareTo(tie[b])
        }
        if (cancellation.stoppedAfter(numIntVars.toLong())) return IntArray(0)
        return order
    }

    /**
     * [problem] with an explicit contradiction appended, for a caller whose oracle certified infeasibility
     * but needs a concrete infeasible model. Two equalities pinning one variable to consecutive values, a
     * Boolean forced both ways, or a vacuous infeasible pseudo-Boolean row (`0 >= 1`) when no discrete
     * variable exists conflicts regardless of domains.
     *
     * The open-side marks are carried through, so the refutation is not read as one derived inside a box
     * the model never stated, which is the difference between `unsat` and `unknown`.
     */
    fun provenInfeasible(problem: BakedProblem, config: BakeConfig): BakedProblem {
        val factors = ArrayList<Factor>(problem.factors.size + 2)
        factors.addAll(problem.factors)
        when {
            problem.numIntVars > 0 -> {
                val min = problem.rootIntDomain(0).min
                val c = if (min < Long.MAX_VALUE) min else min - 1
                factors.add(Linear(longArrayOf(1), intArrayOf(0), LinearOp.EQ, c))
                factors.add(Linear(longArrayOf(1), intArrayOf(0), LinearOp.EQ, c + 1))
            }

            problem.numBoolVars > 0 -> {
                factors.add(Clause(intArrayOf(Lit.make(0, true))))
                factors.add(Clause(intArrayOf(Lit.make(0, false))))
            }

            else -> factors.add(PseudoBoolean(emptyLongArray(), emptyIntArray(), PbOp.GE, 1L))
        }
        return rebuild(
            problem = problem,
            factors = factors.toTypedArray(),
            bakeConfig = config,
            // The certified refutation survives cancellation of mandatory construction.
            seedDeductions = PropagationResult.Unsat(),
            impliedFactorMask = problem.impliedFactorMask?.let { mask ->
                BooleanArray(factors.size) { it < mask.size && mask[it] }
            },
            hasSymmetryBreaking = problem.hasSymmetryBreaking,
        )
    }
}
