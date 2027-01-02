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

// Unified persistent-session root probing kernel for bounded credit-gated integer SAC.
internal object BoundedIntegerProbing {
    fun bakeWithStatus(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): RootBakeOutcome {
        val budget = cancellation.presolveBudget()
        val token = budget?.passSlice(
            tuning.scaledWork(tuning.integerProbeWorkLimit, config.effortScale),
            cancellation,
        ) ?: cancellation
        val mode = IntProbeMode(
            includeBounds = true, includeHoles = true,
            initialCredit = tuning.scaledCount(tuning.integerProbeInitialCredit, config.effortScale),
            creditPerRefutation = tuning.integerProbeCreditPerRefutation,
            factorWeights = DoubleArray(problem.numFactors) { 1.0 },
            rng = Random(config.probeSeed),
        )
        return bakeIntWithStatus(problem, base, token, mode)
    }

    @Suppress("ReturnCount")
    fun bakeIntWithStatus(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        cancellation: ExecutionControl,
        mode: IntProbeMode,
    ): RootBakeOutcome {
        if (problem.numIntVars == 0) return RootBakeOutcome(base, complete = true)
        if (cancellation()) return RootBakeOutcome(base, complete = true)
        return when (val projection = ComponentRootBake.projectUnfixedIntComponents(problem, base, cancellation)) {
            ProbeComponentProjection.NoneToProbe -> RootBakeOutcome(base, complete = true)
            ProbeComponentProjection.WholeModel -> bakeIntDirect(problem, base, cancellation, mode)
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
                    subBaked, subBase, cancellation, mode.forSubset(sub.problem.numFactors),
                )
                val lifted = if (subOutcome.result === subBase) base
                else ComponentRootBake.liftProbeResult(subOutcome.result, base, sub.bools, sub.ints)
                RootBakeOutcome(lifted, complete = subOutcome.complete)
            }
        }
    }

    @Suppress("ReturnCount")
    private fun bakeIntDirect(
        problem: BakedProblem,
        base: PropagationResult.Implied,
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
            val run = ProbeRun(problem, base, session, accounting, mode)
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
        private val session: PropagationSession,
        private val cancellation: ExecutionControl,
        private val mode: IntProbeMode,
    ) {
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
                            }
                        }
                        if (stopped) return acc
                    }
                }
                changed = acc !== before
            } while (changed)
            return acc
        }

        private fun takeCall(): Boolean {
            if ((creditLimited && credit == 0) || cancellation()) {
                cancellation.interruptPresolveInvocation()
                stopped = true
                return false
            }
            if (creditLimited) credit--
            return true
        }

        private fun probe(variable: Int, value: Long): PropagationResult.Unsat? {
            if (!takeCall()) return null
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
                    credit = minOf(Int.MAX_VALUE.toLong(), credit.toLong() + mode.creditPerRefutation).toInt()
                }
                acc = when (value) {
                    domainBefore.min -> acc.withMin(variable, value + 1L)
                    domainBefore.max -> acc.withMax(variable, value - 1L)
                    else -> acc.withHole(variable, value)
                }
                if (!takeCall()) {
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
