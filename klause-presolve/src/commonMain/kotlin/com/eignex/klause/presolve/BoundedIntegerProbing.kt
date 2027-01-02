package com.eignex.klause.presolve

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.RootBakeOutcome
import com.eignex.klause.propagation.RootProbeSession
import com.eignex.klause.propagation.bakedWithTrustedRoot
import com.eignex.klause.propagation.withRootProbeSession
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random

internal class IntProbeMode(
    val includeBounds: Boolean,
    val includeHoles: Boolean,
    val initialCredit: Int? = null,
    val creditPerRefutation: Int = 0,
    val factorWeights: DoubleArray,
    val rng: Random,
) {
    fun forSubset(numFactors: Int): IntProbeMode = IntProbeMode(
        includeBounds, includeHoles, initialCredit, creditPerRefutation, DoubleArray(numFactors) { 1.0 }, rng,
    )
}

// Unified persistent-session root probing kernel for failed-literal Boolean probing and integer SAC
// (both bounded credit-gated probing and explicit bound/hole SAC tiers from RootBaker).
internal object BoundedIntegerProbing {
    fun bakeWithStatus(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): RootBakeOutcome {
        val budget = cancellation.presolveBudget() ?: return RootBakeOutcome(base, complete = true)
        val token = budget.passSlice(
            tuning.exhaustivePassWorkLimit, PresolveTuning.DEFAULT.exhaustivePassWorkLimit, cancellation,
        )
        val mode = IntProbeMode(
            includeBounds = true, includeHoles = true,
            initialCredit = tuning.integerProbeInitialCredit,
            creditPerRefutation = tuning.integerProbeCreditPerRefutation,
            factorWeights = DoubleArray(problem.numFactors) { 1.0 },
            rng = Random(config.probeSeed),
        )
        return bakeIntWithStatus(problem, base, config, token, mode)
    }

    @Suppress("ReturnCount")
    fun bakeIntWithStatus(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        cancellation: ExecutionControl,
        mode: IntProbeMode,
    ): RootBakeOutcome {
        if (problem.numIntVars == 0) return RootBakeOutcome(base, complete = true)
        if (config.probeTotalBudget == 0 || config.probeBudgetPerVar == 0) {
            cancellation.interruptPresolveInvocation()
            return RootBakeOutcome(base, complete = true)
        }
        if (cancellation()) return RootBakeOutcome(base, complete = true)
        return when (val projection = ComponentRootBake.projectUnfixedIntComponents(problem, base, cancellation)) {
            ProbeComponentProjection.NoneToProbe -> RootBakeOutcome(base, complete = true)
            ProbeComponentProjection.WholeModel -> bakeIntDirect(problem, base, config, cancellation, mode)
            is ProbeComponentProjection.Subset -> {
                val sub = projection.projected
                val subBase = ComponentRootBake.projectProbeSeed(
                    base, sub.bools, sub.ints, problem.numBoolVars, problem.numIntVars,
                )
                val subBaked = sub.problem.bakedWithTrustedRoot(
                    domains = Array(sub.ints.size) { problem.rootIntDomain(sub.ints[it]) },
                    deductions = subBase,
                    complete = problem.rootBakeComplete,
                    refuted = false,
                    alreadyFolded = true,
                    cancellation = cancellation,
                )
                val subOutcome = bakeIntDirect(
                    subBaked, subBase, config, cancellation, mode.forSubset(sub.problem.numFactors),
                )
                val lifted = if (subOutcome.result === subBase) base
                else ComponentRootBake.liftProbeResult(subOutcome.result, base, sub.bools, sub.ints)
                RootBakeOutcome(lifted, complete = subOutcome.complete)
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    fun bakeBools(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        cancellation: ExecutionControl,
    ): PropagationResult {
        if (problem.numBoolVars == 0 || cancellation()) return base
        return problem.withRootProbeSession(base.toAssumptions(), cancellation) { opened ->
            if (opened !is RootProbeSession.Ready) {
                return@withRootProbeSession (opened as? RootProbeSession.Refuted)?.result ?: base
            }
            val session = opened.session
            val control = opened.accounting
            var acc: PropagationResult.Implied = base
            fun commitBool(v: Int, value: Boolean): PropagationResult? {
                val pinned = acc.merge(PropagationResult.Implied(mapOf(v to value), emptyMap()))
                if (pinned !is PropagationResult.Implied) return pinned
                acc = pinned
                if (control()) return acc
                val repair = session.pinBoolAtRoot(v, value).also { control.recordPresolveProbe() }
                if (repair !is PropagationResult.Implied) return repair
                val merged = acc.merge(repair)
                if (merged !is PropagationResult.Implied) return merged
                acc = merged
                return if (session.fixpointCancelled || control()) acc else null
            }
            var changed = true
            while (changed && !control()) {
                changed = false
                for (v in 0 until problem.numBoolVars) {
                    if (control()) return@withRootProbeSession acc
                    if (session.boolValue(v) != null) continue
                    for (branch in booleanArrayOf(true, false)) {
                        if (control()) return@withRootProbeSession acc
                        val probe = session.probeBool(v, branch) ?: return@withRootProbeSession acc
                        control.recordPresolveProbe()
                        if (probe is PropagationResult.Unsat) {
                            commitBool(v, !branch)?.let { return@withRootProbeSession it }
                            changed = true
                            break
                        }
                        session.popLast()
                    }
                }
            }
            acc
        }
    }

    @Suppress("ReturnCount")
    private fun bakeIntDirect(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        token: ExecutionControl,
        mode: IntProbeMode,
    ): RootBakeOutcome {
        if (token()) {
            token.interruptPresolveInvocation()
            return RootBakeOutcome(base, complete = true)
        }
        return problem.withRootProbeSession(base.toAssumptions(), token, collectConflictFactors = true) { opened ->
            if (opened !is RootProbeSession.Ready) {
                return@withRootProbeSession RootBakeOutcome(
                    (opened as? RootProbeSession.Refuted)?.result ?: base, complete = true,
                )
            }
            val session = opened.session
            val accounting = opened.accounting
            val run = ProbeRun(problem, base, config, session, accounting, mode)
            val result = run.run()
            if (result is PropagationResult.Unsat) return@withRootProbeSession RootBakeOutcome(result, complete = true)
            accounting.charge(problem.numBoolVars.toLong() + problem.numIntVars)
            val extra = opened.rootDeductions(base.toAssumptions())
            val merged = if (extra.isEmpty && extra.deductions.isEmpty) result
            else (result as PropagationResult.Implied).merge(extra)
            RootBakeOutcome(merged, complete = !run.pendingUnpropagated && !session.fixpointCancelled && !accounting())
        }
    }

    private class ProbeRun(
        private val problem: BakedProblem,
        private var acc: PropagationResult.Implied,
        private val config: BakeConfig,
        private val session: PropagationSession,
        private val cancellation: ExecutionControl,
        private val mode: IntProbeMode,
    ) {
        private val perVar = IntArray(problem.numIntVars)
        private var calls = 0
        private var credit = mode.initialCredit ?: Int.MAX_VALUE
        private val creditLimited = mode.initialCredit != null
        private var stopped = false
        var pendingUnpropagated = false
            private set

        @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
        fun run(): PropagationResult {
            val phases = buildList {
                if (mode.includeBounds) add(false)
                if (mode.includeHoles) add(true)
            }
            var changed: Boolean
            do {
                val before = acc
                val order = RootBaker.sacProbeOrder(problem, acc, mode.factorWeights, mode.rng, cancellation)
                for (interior in phases) {
                    for (v in order) {
                        if (cancellation.stoppedAfter()) return acc
                        if (perVar[v] >= config.probeBudgetPerVar) {
                            cancellation.interruptPresolveInvocation()
                            continue
                        }
                        val domain = session.intDomain(v)
                        if (domain.isFixed) continue
                        if (!interior) {
                            probe(v, domain.min)?.let { return it }
                            if (stopped) return acc
                            val afterMin = session.intDomain(v)
                            if (!afterMin.isFixed && afterMin.min == domain.min) {
                                probe(v, afterMin.max)?.let { return it }
                            }
                        } else {
                            var candidate = domain.higher(domain.min)
                            while (candidate < session.intDomain(v).max) {
                                val value = candidate
                                candidate = session.intDomain(v).higher(value)
                                if (value !in session.intDomain(v)) continue
                                probe(v, value)?.let { return it }
                                if (stopped) return acc
                                if (perVar[v] >= config.probeBudgetPerVar) break
                            }
                        }
                        if (stopped) return acc
                    }
                }
                changed = acc !== before
            } while (changed)
            return acc
        }

        private fun takeCall(variable: Int): Boolean {
            if (perVar[variable] >= config.probeBudgetPerVar) {
                cancellation.interruptPresolveInvocation()
                return false
            }
            if (calls >= config.probeTotalBudget || (creditLimited && credit == 0) || cancellation()) {
                cancellation.interruptPresolveInvocation()
                stopped = true
                return false
            }
            perVar[variable]++
            calls++
            if (creditLimited) credit--
            return true
        }

        private fun probe(variable: Int, value: Long): PropagationResult.Unsat? {
            if (!takeCall(variable)) return null
            val domainBefore = session.intDomain(variable)
            val result = session.probeInt(variable, value)
            if (result == null) {
                cancellation.interruptPresolveInvocation()
                stopped = true
            } else if (result is PropagationResult.Unsat) {
                cancellation.recordPresolveProbe()
                for (factor in result.conflictFactors) {
                    if (factor in mode.factorWeights.indices) mode.factorWeights[factor] += 1.0
                }
                if (creditLimited) {
                    credit = minOf(
                        config.probeTotalBudget.toLong() - calls,
                        credit.toLong() + mode.creditPerRefutation,
                    ).toInt()
                }
                acc = when (value) {
                    domainBefore.min -> acc.withMin(variable, value + 1L)
                    domainBefore.max -> acc.withMax(variable, value - 1L)
                    else -> acc.withHole(variable, value)
                }
                if (!takeCall(variable)) {
                    pendingUnpropagated = true
                    stopped = true
                    return null
                }
                val repair = session.excludeIntAtRoot(variable, value).also { cancellation.recordPresolveProbe() }
                if (repair is PropagationResult.Unsat) return repair
                val merged = acc.merge(repair as PropagationResult.Implied)
                if (merged is PropagationResult.Unsat) return merged
                acc = merged as PropagationResult.Implied
                if (session.fixpointCancelled || cancellation()) stopped = true
            } else {
                cancellation.recordPresolveProbe()
                session.popLast()
            }
            return null
        }
    }
}
