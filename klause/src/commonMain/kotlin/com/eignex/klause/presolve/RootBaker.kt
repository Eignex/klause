package com.eignex.klause.presolve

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
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.runRootPropagation
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.powerOfTwo
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import com.eignex.util.concurrent.ExecutionScope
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

    internal fun reseed(
        problem: BakedProblem,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning? = PresolveTuning.DEFAULT,
        scope: ExecutionScope? = null,
    ): BakedProblem {
        if (!config.anyEnabled || problem.alreadyFolded) return problem
        val extra = bakeInternal(problem, config, cancellation, tuning, scope)
        return fold(problem, extra, cancellation)
    }

    internal fun reseedBounded(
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
    internal fun rebuild(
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
        scope: ExecutionScope? = null,
    ): PropagationResult {
        val base = problem.baked
        if (base !is PropagationResult.Implied) return base
        if (!config.anyEnabled) return base
        val passes = buildList {
            if (config.probeFailedLiterals) add(PresolvePass.PROBE_FAILED_LITERALS)
            if (config.probeIntBounds || config.probeIntHoles) add(PresolvePass.PROBE_INT_BOUNDS)
            if (config.probeIntHoles) add(PresolvePass.PROBE_INT_HOLES)
        }

        // Serial probes share their search order. Concurrent tiers own their weights and randomness.
        class Order {
            val weights by lazy { DoubleArray(problem.numFactors) { 1.0 } }
            val rng by lazy { Random(config.probeSeed) }
        }

        fun run(pass: PresolvePass, input: PropagationResult, control: ExecutionControl, order: Order) =
            observeTier(problem, pass, input, control) { initial, token ->
                when (pass) {
                    PresolvePass.PROBE_FAILED_LITERALS -> probeFreeBools(problem, initial, token)
                    PresolvePass.PROBE_INT_BOUNDS ->
                        probeBoundSac(problem, initial, config, order.weights, order.rng, sacBudgetSlice(token, tuning))
                    PresolvePass.PROBE_INT_HOLES ->
                        probeIntHoles(problem, initial, config, order.weights, order.rng, sacBudgetSlice(token, tuning))
                    else -> error("Unexpected construction pass")
                }
            }

        val budget = cancellation.presolveBudget()
        val share = (cancellation.admission?.quotaAvailable ?: 0L) / passes.size
        val parallel = scope != null && budget != null && !cancellation.workScheduled && share > 0 &&
            passes.count { it.namespaceEligible(problem) } > 1
        if (parallel) {
            val parent = checkNotNull(budget)
            class Tier(val pass: PresolvePass, val seed: PropagationResult.Implied) {
                val grant = PresolveBudget(share).also { it.tuning = parent.tuning }
                var deductions: PropagationResult = seed
            }

            var root: PropagationResult = base
            val pending = ArrayDeque(passes.filter { it.namespaceEligible(problem) })
            PassQueue<Tier>(checkNotNull(scope), cancellation).run(
                stopped = { root is PropagationResult.Unsat || cancellation() },
                next = { pending.removeFirstOrNull()?.let { Tier(it, root as PropagationResult.Implied) } },
                short = { false },
                analyze = { tier, stop ->
                    tier.deductions = run(tier.pass, tier.seed, tier.grant.orSpent(stop), Order())
                },
                commit = { tier ->
                    tier.grant.lastInvocation?.matrixAnalysis = mapOf("ConcurrentPass" to 1L)
                    parent.settlePass(tier.grant, retainObservations = true)
                    // All deductions are necessary conditions on the same baked model. Intersection
                    // preserves independent holes and pins, and conflicting facts refute the root.
                    val before = root as PropagationResult.Implied
                    val extra = tier.deductions
                    root = when {
                        extra === tier.seed -> before
                        extra is PropagationResult.Unsat || before === tier.seed -> extra
                        else -> before.merge(extra as PropagationResult.Implied)
                    }
                },
                abandon = { parent.settlePass(it.grant) },
            )
            return root
        }

        val order = Order()
        var result: PropagationResult = base
        for (pass in passes) {
            if (result is PropagationResult.Unsat) break
            result = run(pass, result, cancellation, order)
        }
        return result
    }

    private fun sacBudgetSlice(token: ExecutionControl, tuning: PresolveTuning?): ExecutionControl {
        if (tuning == null) return token
        val budget = token.presolveBudget() ?: return token
        return token or budget.slice(budget.remaining() / tuning.integerProbeBudgetDivisor)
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

    private fun probeIntHoles(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        factorWeights: DoubleArray,
        rng: Random,
        cancellation: ExecutionControl,
    ): PropagationResult {
        var acc: PropagationResult.Implied = base
        val prober = SacProber(problem, config, factorWeights, cancellation)
        prober.forEachOpenVariable(rng, { acc }) { v, curMin, curMax ->
            val orig = problem.rootIntDomain(v)
            val accAsAssumptions = acc.toAssumptions()
            var changed = false
            var candidate = orig.higher(curMin)
            // Committing a refutation can narrow or pin any variable, this one included, so membership is read from the
            // deductions as they stand.
            while (candidate < curMax && acc.intValueOrNull(v) == null) {
                if (cancellation()) return acc
                if (prober.spentOn(v)) break
                if (prober.spent()) return acc
                val k = candidate
                candidate = orig.higher(k)
                if (!acc.deductions.admitsInt(v, k)) continue
                val pin = prober.probe(v, accAsAssumptions.withInt(v, k))
                if (pin is PropagationResult.Unsat) {
                    val next = prober.commit(v, pin, acc.withHole(v, k), accAsAssumptions.withIntHole(v, k))
                    if (next !is PropagationResult.Implied) return next
                    acc = next
                    changed = true
                }
            }
            changed
        }
        return acc
    }

    // Descending `Σ factorWeights(f) / dom(v)`, spending the budget first on heavily constrained variables;
    // conflict weights steer later passes toward related variables (Boussemart, Hemery, Lecoutre and Sais,
    // "Boosting Systematic Search by Weighting Constraints", ECAI 2004). Seeded random ties avoid id bias.
    internal fun sacProbeOrder(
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

    private fun probeBoundSac(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        factorWeights: DoubleArray,
        rng: Random,
        cancellation: ExecutionControl,
    ): PropagationResult {
        var acc: PropagationResult.Implied = base
        val prober = SacProber(problem, config, factorWeights, cancellation)
        prober.forEachOpenVariable(rng, { acc }) { v, curMin, curMax ->
            val accAsAssumptions = acc.toAssumptions()
            val pinMin = prober.probe(v, accAsAssumptions.withInt(v, curMin))
            if (pinMin is PropagationResult.Unsat) {
                val tightened = accAsAssumptions.withTightenedMin(v, curMin + 1)
                val next = prober.commit(v, pinMin, acc.withMin(v, curMin + 1), tightened)
                if (next !is PropagationResult.Implied) return next
                acc = next
                return@forEachOpenVariable true
            }
            if (cancellation()) return acc
            if (prober.spentOn(v)) return@forEachOpenVariable false
            if (prober.spent()) return acc
            val pinMax = prober.probe(v, accAsAssumptions.withInt(v, curMax))
            if (pinMax !is PropagationResult.Unsat) return@forEachOpenVariable false
            val tightened = accAsAssumptions.withTightenedMax(v, curMax - 1)
            val next = prober.commit(v, pinMax, acc.withMax(v, curMax - 1), tightened)
            if (next !is PropagationResult.Implied) return next
            acc = next
            true
        }
        return acc
    }

    private fun probeFreeBools(
        problem: BakedProblem,
        initial: PropagationResult.Implied,
        cancellation: ExecutionControl,
    ): PropagationResult {
        fun probe(assumptions: Assumptions): PropagationResult? {
            val result = runRootPropagation(problem, assumptions, cancellation, skipExpensiveBake = false)
            if (result != null) cancellation.recordPresolveProbe()
            return result
        }

        var acc = initial
        fun applyFixing(v: Int, value: Boolean): PropagationResult? {
            val pinned = acc.merge(PropagationResult.Implied(mapOf(v to value), emptyMap()))
            if (pinned !is PropagationResult.Implied) return pinned
            acc = pinned
            if (cancellation()) return acc
            val repair = probe(acc.toAssumptions())
            if (repair !is PropagationResult.Implied) return repair ?: acc
            val merged = acc.merge(repair)
            if (merged !is PropagationResult.Implied) return merged
            acc = merged
            return null
        }
        var changed = true
        while (changed) {
            if (cancellation()) return acc
            changed = false
            for (v in 0 until problem.numBoolVars) {
                if (cancellation()) return acc
                if (acc.boolValueOrNull(v) != null) continue
                val assumptions = acc.toAssumptions()
                val tryTrue = probe(assumptions.withBool(v, true)) ?: return acc
                if (tryTrue is PropagationResult.Unsat) {
                    applyFixing(v, false)?.let { return it }
                    changed = true
                    continue
                }
                if (cancellation()) return acc
                val tryFalse = probe(assumptions.withBool(v, false)) ?: return acc
                if (tryFalse is PropagationResult.Unsat) {
                    applyFixing(v, true)?.let { return it }
                    changed = true
                }
            }
        }
        return acc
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

// Propagates singleton probes of integer variables within the configured per-variable and total call budgets.
private class SacProber(
    private val problem: BakedProblem,
    private val config: BakeConfig,
    private val factorWeights: DoubleArray,
    private val cancellation: ExecutionControl,
) {
    private val perVarCalls = IntArray(problem.numIntVars)
    private var totalCalls = 0

    fun spentOn(v: Int): Boolean = interruptWhen(perVarCalls[v] >= config.probeBudgetPerVar)

    fun spent(): Boolean = interruptWhen(totalCalls >= config.probeTotalBudget)

    private fun interruptWhen(exhausted: Boolean): Boolean {
        if (exhausted) cancellation.interruptPresolveInvocation()
        return exhausted
    }

    // Passes over the unfixed variables of [current] until a pass deduces nothing or the budget is spent.
    // [probeVariable] receives a variable with its current bounds and returns whether it deduced something.
    inline fun forEachOpenVariable(
        rng: Random,
        current: () -> PropagationResult.Implied,
        probeVariable: (v: Int, curMin: Long, curMax: Long) -> Boolean,
    ) {
        var changed = true
        while (changed) {
            if (cancellation()) return
            changed = false
            for (v in RootBaker.sacProbeOrder(problem, current(), factorWeights, rng, cancellation)) {
                if (cancellation()) return
                val acc = current()
                if (acc.intValueOrNull(v) != null) continue
                if (spentOn(v)) continue
                if (spent()) return
                val orig = problem.rootIntDomain(v)
                val curMin = effectiveMin(acc.deductions, v, orig.min)
                val curMax = effectiveMax(acc.deductions, v, orig.max)
                if (curMin < curMax && probeVariable(v, curMin, curMax)) changed = true
            }
        }
    }

    fun probe(v: Int, assumptions: Assumptions): PropagationResult {
        perVarCalls[v]++
        totalCalls++
        cancellation.recordPresolveProbe()
        return problem.propagate(assumptions, cancellation)
    }

    // Extends [restricted], which excludes the value [refuted] ruled out, with what [assumptions] then imply.
    fun commit(
        v: Int,
        refuted: PropagationResult.Unsat,
        restricted: PropagationResult.Implied,
        assumptions: Assumptions,
    ): PropagationResult {
        for (f in refuted.conflictFactors) {
            if (f in factorWeights.indices) factorWeights[f] += 1.0
        }
        if (cancellation()) return restricted
        val implied = probe(v, assumptions)
        return if (implied is PropagationResult.Implied) restricted.merge(implied) else implied
    }
}

private fun effectiveMin(deductions: DeducedRestrictions, v: Int, origMin: Long): Long =
    maxOf(deductions.intMinOrNull(v) ?: origMin, listedBoundOrNull(deductions, v, last = false) ?: Long.MIN_VALUE)

private fun effectiveMax(deductions: DeducedRestrictions, v: Int, origMax: Long): Long =
    minOf(deductions.intMaxOrNull(v) ?: origMax, listedBoundOrNull(deductions, v, last = true) ?: Long.MAX_VALUE)

private fun listedBoundOrNull(deductions: DeducedRestrictions, v: Int, last: Boolean): Long? {
    val setIdx = deductions.intSetKeys.binarySearchInt(v)
    if (setIdx < 0) return null
    val start = deductions.intSetOffsets[setIdx]
    val end = deductions.intSetOffsets[setIdx + 1]
    return if (start < end) deductions.intSetValues[if (last) end - 1 else start] else null
}
