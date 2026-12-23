package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.runRootPropagation
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.binarySearchLong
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
    fun reseed(problem: BakedProblem, config: BakeConfig): BakedProblem {
        if (!config.anyEnabled || problem.alreadyFolded) return problem
        val extra = bake(problem, config)
        return fold(problem, extra)
    }

    internal fun reseedBounded(
        problem: BakedProblem,
        config: BakeConfig,
        cancellation: ExecutionControl = problem.cancellation,
    ): BakedProblem {
        val base = problem.baked
        if (base !is PropagationResult.Implied) return problem
        val extra = observeTier(problem, PresolvePass.PROBE_INT_HOLES, base, cancellation) { initial, token ->
            BoundedIntegerProbing.bake(problem, initial, config, token)
        }
        return fold(problem, extra, cancellation)
    }

    private fun fold(
        problem: BakedProblem,
        extra: PropagationResult,
        cancellation: ExecutionControl = problem.cancellation,
    ): BakedProblem {
        if (extra === problem.baked) return problem
        return BakedProblem(
            settings = problem.settings,
            semantics = problem.semantics,
            numBoolVars = problem.numBoolVars,
            numIntVars = problem.numIntVars,
            intDomains = problem.rootIntDomains(),
            factors = problem.factors,
            seedDeductions = extra,
            cancellation = cancellation,
            impliedFactorMask = problem.impliedFactorMask,
            hasSymmetryBreaking = problem.hasSymmetryBreaking,
            numRealVars = problem.numRealVars,
            realLower = problem.realLower,
            realUpper = problem.realUpper,
            // See PresolveShared.rebuildProblem: the open-side marks address a namespace presolve keeps.
            packedOpenIntLo = problem.intBounds.openLowerBits,
            packedOpenIntHi = problem.intBounds.openUpperBits,
            projectionProviders = problem.projectionProviders,
            projectionSelection = problem.factorProjections?.let { captured ->
                { view -> captured.forEngineView(view) }
            },
        )
    }

    /**
     * The base bake of [problem] merged with every finding of the [config]-enabled probing tiers. A fired
     * deadline yields a sound partial bake, since probing only ever tightens.
     */
    fun bake(problem: BakedProblem, config: BakeConfig): PropagationResult {
        val base = problem.baked
        if (base !is PropagationResult.Implied) return base
        if (!config.anyEnabled) return base
        var result: PropagationResult = base
        if (config.probeFailedLiterals) {
            result = observeTier(problem, PresolvePass.PROBE_FAILED_LITERALS, result) { initial, token ->
                probeFreeBools(problem, initial, token)
            }
            if (result is PropagationResult.Unsat) return result
        }
        if (config.probeIntBounds || config.probeIntHoles) {
            // Both tiers share weights so a failed probe steers subsequent integer candidates.
            val factorWeights by lazy { DoubleArray(problem.numFactors) { 1.0 } }
            val rng by lazy { Random(config.probeSeed) }
            result = observeTier(problem, PresolvePass.PROBE_INT_BOUNDS, result) { initial, token ->
                probeBoundSac(problem, initial, config, factorWeights, rng, token)
            }
            if (result is PropagationResult.Unsat) return result
            if (config.probeIntHoles) {
                result = observeTier(problem, PresolvePass.PROBE_INT_HOLES, result) { initial, token ->
                    probeIntHoles(problem, initial, config, factorWeights, rng, token)
                }
            }
        }
        return result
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
        for (i in result.intMinKeys.indices) {
            val v = result.intMinKeys[i]
            val previous = base.intMinOrNullCompat(v) ?: problem.rootIntDomain(v).min
            if (result.intMinValues[i] > previous && result.intValueOrNull(v) == null) narrowed.add(v)
        }
        for (i in result.intMaxKeys.indices) {
            val v = result.intMaxKeys[i]
            val previous = base.intMaxOrNullCompat(v) ?: problem.rootIntDomain(v).max
            if (result.intMaxValues[i] < previous && result.intValueOrNull(v) == null) narrowed.add(v)
        }
        val previousHoles = HashMap<Int, LongHashSet>()
        base.forEachIntHole { v, value -> previousHoles.getOrPut(v) { LongHashSet() }.add(value) }
        result.forEachIntHole { v, value ->
            if (result.intValueOrNull(v) == null && previousHoles[v]?.contains(value) != true) narrowed.add(v)
        }
        for (i in result.intSetKeys.indices) {
            val v = result.intSetKeys[i]
            val previous = base.intSetKeys.binarySearchInt(v)
            val size = result.intSetOffsets[i + 1] - result.intSetOffsets[i]
            if (previous < 0 || size < base.intSetOffsets[previous + 1] - base.intSetOffsets[previous]) narrowed.add(v)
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
        var changed = true
        while (changed) {
            if (cancellation()) return acc
            changed = false
            for (v in sacProbeOrder(problem, acc, factorWeights, rng)) {
                if (cancellation()) return acc
                if (acc.intValueOrNull(v) != null) continue
                if (prober.spentOn(v)) continue
                if (prober.spent()) return acc
                val orig = problem.rootIntDomain(v)
                val setIdx = acc.intSetKeys.binarySearchInt(v)
                val setStart = if (setIdx >= 0) acc.intSetOffsets[setIdx] else 0
                val setEnd = if (setIdx >= 0) acc.intSetOffsets[setIdx + 1] else 0
                val curMin = effectiveMin(acc, v, orig.min)
                val curMax = effectiveMax(acc, v, orig.max)
                if (curMin >= curMax) continue
                val accAsAssumptions = acc.toAssumptions()
                val existingHoles = LongHashSet()
                for (i in 0 until acc.intHoleVarIds.size) {
                    if (acc.intHoleVarIds[i] == v) existingHoles.add(acc.intHoleValues[i])
                }
                var candidate = orig.higher(curMin)
                while (candidate < curMax) {
                    if (cancellation()) return acc
                    if (prober.spentOn(v)) break
                    if (prober.spent()) return acc
                    val k = candidate
                    candidate = orig.higher(k)
                    if (k in existingHoles) continue
                    if (setIdx >= 0 && acc.intSetValues.binarySearchLong(k, setStart, setEnd) < 0) continue
                    val pin = prober.probe(v, accAsAssumptions.withInt(v, k))
                    if (pin is PropagationResult.Unsat) {
                        val next = prober.commit(v, pin, acc.withHole(v, k), accAsAssumptions.withIntHole(v, k))
                        if (next !is PropagationResult.Implied) return next
                        acc = next
                        changed = true
                    }
                }
            }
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
            cancellation.charge(1)
            if (cancellation()) return@DoubleArray Double.NEGATIVE_INFINITY
            if (acc.intValueOrNull(v) != null) return@DoubleArray Double.NEGATIVE_INFINITY
            val orig = problem.rootIntDomain(v)
            val lo = acc.intMinOrNullCompat(v) ?: orig.min
            val hi = acc.intMaxOrNullCompat(v) ?: orig.max
            val dom = (hi - lo + 1).coerceAtLeast(1)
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
        cancellation.charge(numIntVars.toLong())
        if (cancellation()) return IntArray(0)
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
        var changed = true
        while (changed) {
            if (cancellation()) return acc
            changed = false
            for (v in sacProbeOrder(problem, acc, factorWeights, rng)) {
                if (cancellation()) return acc
                if (acc.intValueOrNull(v) != null) continue
                if (prober.spentOn(v)) continue
                if (prober.spent()) return acc
                val orig = problem.rootIntDomain(v)
                val curMin = effectiveMin(acc, v, orig.min)
                val curMax = effectiveMax(acc, v, orig.max)
                if (curMin >= curMax) continue
                val accAsAssumptions = acc.toAssumptions()
                val pinMin = prober.probe(v, accAsAssumptions.withInt(v, curMin))
                if (pinMin is PropagationResult.Unsat) {
                    val tightened = accAsAssumptions.withTightenedMin(v, curMin + 1)
                    val next = prober.commit(v, pinMin, acc.withMin(v, curMin + 1), tightened)
                    if (next !is PropagationResult.Implied) return next
                    acc = next
                    changed = true
                    continue
                }
                if (cancellation()) return acc
                if (prober.spentOn(v)) continue
                if (prober.spent()) return acc
                val pinMax = prober.probe(v, accAsAssumptions.withInt(v, curMax))
                if (pinMax is PropagationResult.Unsat) {
                    val tightened = accAsAssumptions.withTightenedMax(v, curMax - 1)
                    val next = prober.commit(v, pinMax, acc.withMax(v, curMax - 1), tightened)
                    if (next !is PropagationResult.Implied) return next
                    acc = next
                    changed = true
                }
            }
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
        var terminal: PropagationResult? = null
        fun applyFixing(v: Int, value: Boolean): Boolean {
            val pinned = acc.merge(PropagationResult.Implied(mapOf(v to value), emptyMap()))
            if (pinned !is PropagationResult.Implied) {
                terminal = pinned
                return false
            }
            acc = pinned
            if (cancellation()) {
                terminal = acc
                return false
            }
            val repair = probe(acc.toAssumptions())
            if (repair !is PropagationResult.Implied) {
                terminal = repair ?: acc
                return false
            }
            val merged = acc.merge(repair)
            if (merged !is PropagationResult.Implied) {
                terminal = merged
                return false
            }
            acc = merged
            return true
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
                    if (!applyFixing(v, false)) return checkNotNull(terminal)
                    changed = true
                    continue
                }
                if (cancellation()) return acc
                val tryFalse = probe(assumptions.withBool(v, false)) ?: return acc
                if (tryFalse is PropagationResult.Unsat) {
                    if (!applyFixing(v, true)) return checkNotNull(terminal)
                    changed = true
                }
            }
        }
        return acc
    }

    private fun effectiveMin(acc: PropagationResult.Implied, v: Int, origMin: Long): Long {
        val setIdx = acc.intSetKeys.binarySearchInt(v)
        val setMin = if (setIdx >= 0 && acc.intSetOffsets[setIdx] < acc.intSetOffsets[setIdx + 1]) {
            acc.intSetValues[acc.intSetOffsets[setIdx]]
        } else {
            Long.MIN_VALUE
        }
        return maxOf(acc.intMinOrNullCompat(v) ?: origMin, setMin)
    }

    private fun effectiveMax(acc: PropagationResult.Implied, v: Int, origMax: Long): Long {
        val setIdx = acc.intSetKeys.binarySearchInt(v)
        val setMax = if (setIdx >= 0 && acc.intSetOffsets[setIdx] < acc.intSetOffsets[setIdx + 1]) {
            acc.intSetValues[acc.intSetOffsets[setIdx + 1] - 1]
        } else {
            Long.MAX_VALUE
        }
        return minOf(acc.intMaxOrNullCompat(v) ?: origMax, setMax)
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
        return reseed(
            BakedProblem(
                settings = problem.settings,
                semantics = problem.semantics,
                numBoolVars = problem.numBoolVars,
                numIntVars = problem.numIntVars,
                intDomains = problem.rootIntDomains(),
                factors = factors,
                cancellation = problem.cancellation,
                // The certified refutation survives cancellation of mandatory construction.
                seedDeductions = PropagationResult.Unsat(),
                impliedFactorMask = problem.impliedFactorMask?.let { mask ->
                    BooleanArray(factors.size) { it < mask.size && mask[it] }
                },
                hasSymmetryBreaking = problem.hasSymmetryBreaking,
                numRealVars = problem.numRealVars,
                realLower = problem.realLower,
                realUpper = problem.realUpper,
                packedOpenIntLo = problem.intBounds.openLowerBits,
                packedOpenIntHi = problem.intBounds.openUpperBits,
                projectionProviders = problem.projectionProviders,
                projectionSelection = problem.factorProjections?.let { captured ->
                    { view -> captured.forEngineView(view) }
                },
            ),
            config,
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
