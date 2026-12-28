package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.ResumableSatisfaction
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo

/** Bounded private refinement of a completed objective-query core. */
enum class CoreRefinementMode {
    /** Resolve supported conflict reasons to named assumptions. */
    REASONS,

    /** Select bounded reason projection and propagation probes automatically. */
    AUTO,
}

internal object CoreRefinement {
    internal class SessionProbeContext(
        val handle: ResumableSatisfaction,
        val weightOf: (Int) -> BigInt,
        val baseHard: Assumptions,
        val workBudget: Long,
        val cancellation: ExecutionControl,
        val onProbe: () -> Unit,
        val chargeOverhead: (Long) -> Unit,
        val recordProbeWork: (Long) -> Unit,
    ) {
        private val startPropWork = handle.propagationWork
        private var overheadWork = 0L

        fun spendOverhead(units: Long) {
            overheadWork += units
            chargeOverhead(units)
        }

        fun budgetExhausted(): Boolean =
            (handle.propagationWork - startPropWork) + overheadWork >= workBudget || cancellation()

        fun probe(subset: IntArray): SolveResult.Unsat? {
            if (budgetExhausted()) return null
            onProbe()
            spendOverhead(subset.size.toLong() + 1L)
            val before = handle.propagationWork
            val pins = if (subset.isEmpty()) baseHard else baseHard.mergedWith(softAssumptionsOf(subset))
            val stop = cancellation or ExecutionControl {
                (handle.propagationWork - startPropWork) + overheadWork >= workBudget
            }
            val res = handle.probeAssumptions(pins, stop)
            val delta = (handle.propagationWork - before).coerceAtLeast(0L)
            if (delta > 0L) recordProbeWork(delta)
            if (cancellation()) return null
            return res
        }

        fun probePrefix(confirmed: IntArrayList, prefix: IntArray, prefixLen: Int): SolveResult.Unsat? {
            val total = confirmed.size + prefixLen
            val subset = IntArray(total)
            for (i in 0 until confirmed.size) subset[i] = confirmed[i]
            for (i in 0 until prefixLen) subset[confirmed.size + i] = prefix[i]
            return probe(subset)
        }
    }

    // Shrinks an UNSAT core using zero-decision assumption-based propagation probes on the active persistent
    // query session, avoiding session reconstruction and scaling via binary prefix bisection under a work-funded
    // budget. Heavier literals sit earlier in the prefix so bisection drops cheaper literals first.
    suspend fun SequenceScope<Unit>.refineSession(
        original: IntArray,
        zeroDecisionCore: Boolean,
        context: SessionProbeContext,
    ): IntArray {
        if (original.size < CORE_REFINEMENT_MIN_LITERALS || context.workBudget <= 0L || context.cancellation()) {
            return original
        }
        if (!zeroDecisionCore && context.probe(emptyIntArray()) != null) return emptyIntArray()
        yield(Unit)
        if (context.budgetExhausted()) return original

        var remaining = original.sortedWith { a, b -> context.weightOf(b).compareTo(context.weightOf(a)) }.toIntArray()
        context.spendOverhead(remaining.size.toLong())

        if (!zeroDecisionCore) {
            yield(Unit)
            val check = context.probe(remaining) ?: return original
            remaining = projectToCore(remaining, check.assumptionCore)
            yield(Unit)
            if (remaining.size <= 1 || context.budgetExhausted()) return remaining
        }
        return bisectCore(remaining, context)
    }

    private suspend fun SequenceScope<Unit>.bisectCore(
        remaining: IntArray,
        context: SessionProbeContext,
    ): IntArray {
        val confirmed = IntArrayList()
        var remLen = remaining.size
        while (remLen > 0) {
            yield(Unit)
            if (context.budgetExhausted()) break
            val pivot = findPivot(confirmed, remaining, remLen, context)
            if (pivot < 0) return combineCertified(confirmed, remaining, pivot.inv())
            confirmed.add(remaining[pivot])
            remLen = pivot
            if (remLen == 0) break
            yield(Unit)
            if (context.budgetExhausted()) break
            val check = context.probePrefix(confirmed, remaining, 0)
            if (check != null) return projectToCore(confirmed.toIntArray(), check.assumptionCore)
        }
        return combineCertified(confirmed, remaining, remLen)
    }

    // Returns the confirmed pivot index in `0 until remLen`, or `(hi + 1).inv()` when interrupted before convergence.
    private suspend fun SequenceScope<Unit>.findPivot(
        confirmed: IntArrayList,
        remaining: IntArray,
        remLen: Int,
        context: SessionProbeContext,
    ): Int {
        var lo = 0
        var hi = remLen - 1
        while (lo < hi) {
            yield(Unit)
            if (context.budgetExhausted()) break
            val mid = (lo + hi) ushr 1
            val unsat = context.probePrefix(confirmed, remaining, mid + 1)
            if (unsat != null) {
                hi = narrowUpper(remaining, lo, mid, unsat.assumptionCore)
            } else if (context.budgetExhausted()) {
                return (hi + 1).inv()
            } else {
                lo = mid + 1
            }
        }
        return if (lo < hi || context.cancellation()) (hi + 1).inv() else lo
    }

    private fun narrowUpper(remaining: IntArray, lo: Int, mid: Int, core: Assumptions?): Int {
        if (core == null) return mid
        var narrowed = mid
        while (narrowed > lo) {
            val lit = remaining[narrowed]
            if (core.boolValueOrNull(Lit.variable(lit)) == !Lit.isPositive(lit)) break
            narrowed--
        }
        return narrowed
    }

    fun refine(
        problem: BakedProblem,
        literals: IntArray,
        caller: Assumptions,
        cancellation: ExecutionControl,
        candidates: IntArray = literals,
        workLimit: Long = CORE_AUTO_REFINEMENT_WORK_LIMIT,
        onProbe: () -> Unit = {},
        charge: (Long) -> Unit,
    ): IntArray {
        if (literals.size < CORE_REFINEMENT_MIN_LITERALS || cancellation()) return literals
        val providers = problem.projectionProviders
        if (providers != null && providers != FactorProjectionProviders.Default) return literals
        var used = 0L
        fun spend(visits: Long) {
            used += visits
            charge(visits)
        }

        var buildEntries = problem.numBoolVars.toLong() + problem.numIntVars + problem.numFactors
        if (buildEntries > workLimit) return literals
        for (factor in problem.factors) {
            spend(1L)
            val size = when (factor) {
                is Clause -> factor.literals.size.toLong()
                is Cardinality -> factor.literals.size.toLong()
                is ReifiedCardinality -> factor.literals.size.toLong() + 1L
                is PseudoBoolean ->
                    if (factor.integerConstants != null) factor.literals.size.toLong() else return literals
                is ReifiedPseudoBoolean ->
                    if (factor.integerConstants != null) factor.literals.size.toLong() + 1L else return literals
                is Linear -> if (factor.isIntegerOnly && factor.integerConstants != null && !factor.isImplied) {
                    factor.vars.size.toLong() + if (factor.isEquivalent) 1L else 0L
                } else {
                    return literals
                }
                else -> return literals
            }
            if (size > workLimit - buildEntries - used || cancellation()) return literals
            buildEntries += size
        }
        if (buildEntries >= workLimit - used || cancellation()) return literals
        var session: PropagationSession? = null
        var propagationWork: (() -> Long)? = null
        var settled = 0L
        fun settle() {
            val work = propagationWork?.invoke() ?: return
            if (work > settled) spend(work - settled)
            settled = work
        }
        val stop = ExecutionControl {
            settle()
            used >= workLimit
        } or cancellation
        val deductions = caller.deductions
        val callerSize = caller.numBools.toLong() + caller.numInts + deductions.intMinKeys.size +
            deductions.intMaxKeys.size + deductions.intHoleVarIds.size + deductions.intSetKeys.size +
            deductions.intSetValues.size
        return try {
            spend(buildEntries)
            session = PropagationSession(PropagationProblem(problem), stop, propagationCancelFloor = 0,
                onPropagationWork = { propagationWork = it })
            var current = literals
            for (literal in candidates) {
                if (stop()) break
                if (current.size == 1) break
                val trialWork = current.size + callerSize
                if (trialWork >= workLimit - used) break
                spend(trialWork)
                val trial = current.filter { it != literal }.toIntArray()
                val pins = Assumptions(bools = trial.associate { Lit.variable(it) to !Lit.isPositive(it) })
                // Caller conditions belong to every refutation, including those with private cost selectors.
                onProbe()
                val result = session.seed(pins.mergedWith(caller))
                if (session.fixpointCancelled || stop()) break
                if (result is PropagationResult.Unsat) current = trial
            }
            current
        } finally {
            session?.releaseRetainedState()
            settle()
        }
    }

    private fun projectToCore(subset: IntArray, core: Assumptions?): IntArray {
        if (core == null) return subset
        var kept = 0
        for (lit in subset) {
            if (core.boolValueOrNull(Lit.variable(lit)) == !Lit.isPositive(lit)) kept++
        }
        if (kept == subset.size) return subset
        val out = IntArray(kept)
        var w = 0
        for (lit in subset) {
            if (core.boolValueOrNull(Lit.variable(lit)) == !Lit.isPositive(lit)) out[w++] = lit
        }
        return out
    }

    private fun combineCertified(confirmed: IntArrayList, remaining: IntArray, remLen: Int): IntArray {
        val out = IntArray(confirmed.size + remLen)
        for (i in 0 until confirmed.size) out[i] = confirmed[i]
        for (i in 0 until remLen) out[confirmed.size + i] = remaining[i]
        return out
    }
}

// Pins every soft literal to false.
internal fun softAssumptionsOf(softLiterals: IntArray): Assumptions {
    val keys = softLiterals.sortedArray()
    val values = BooleanArray(keys.size)
    for (index in keys.indices) {
        val literal = keys[index]
        keys[index] = Lit.variable(literal)
        values[index] = !Lit.isPositive(literal)
    }
    return Assumptions(keys, values, emptyIntArray(), emptyLongArray())
}
