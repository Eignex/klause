package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RootBakeOutcome
import com.eignex.klause.propagation.RootWorkAccounting
import com.eignex.klause.propagation.bakedWithTrustedRoot
import com.eignex.klause.propagation.rootDeductions
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random

internal object BoundedIntegerProbing {
    fun bake(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): PropagationResult = bakeWithStatus(problem, base, config, cancellation, tuning).result

    @Suppress("ReturnCount")
    fun bakeWithStatus(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        cancellation: ExecutionControl,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ): RootBakeOutcome {
        if (problem.numIntVars == 0) return RootBakeOutcome(base, complete = true)
        if (config.probeTotalBudget == 0 || config.probeBudgetPerVar == 0) {
            cancellation.interruptPresolveInvocation()
            return RootBakeOutcome(base, complete = true)
        }
        val budget = cancellation.presolveBudget() ?: return RootBakeOutcome(base, complete = true)
        val token = cancellation or budget.slice(budget.remaining() / tuning.integerProbeBudgetDivisor)
        if (token()) return RootBakeOutcome(base, complete = true)
        return when (val projection = ComponentRootBake.projectUnfixedIntComponents(problem, base, token)) {
            ProbeComponentProjection.NoneToProbe -> RootBakeOutcome(base, complete = true)
            ProbeComponentProjection.WholeModel -> bakeDirect(problem, base, config, budget, token, tuning)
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
                    cancellation = token,
                )
                val subOutcome = bakeDirect(subBaked, subBase, config, budget, token, tuning)
                if (subOutcome.result === subBase) {
                    RootBakeOutcome(base, complete = subOutcome.complete)
                } else {
                    RootBakeOutcome(
                        ComponentRootBake.liftProbeResult(subOutcome.result, base, sub.bools, sub.ints),
                        complete = subOutcome.complete,
                    )
                }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun bakeDirect(
        problem: BakedProblem,
        base: PropagationResult.Implied,
        config: BakeConfig,
        budget: PresolveBudget,
        token: ExecutionControl,
        tuning: PresolveTuning,
    ): RootBakeOutcome {
        if (!budget.admitsRootConstruction(problem, token)) {
            token.interruptPresolveInvocation()
            return RootBakeOutcome(base, complete = true)
        }
        val state = PropagationState(PropagationProblem(problem), base.toAssumptions(), nativeSat = true)
        state.cancelFloor = 0
        val accounting = RootWorkAccounting(token, state)
        return try {
            if (!state.seeded) return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
            val queue = state.beginRootFixpoint()
            while (queue.hasNext()) {
                queue.next()
                if (accounting()) return RootBakeOutcome(base, complete = true)
            }
            while (state.rootFixpointPending) {
                if (accounting()) return RootBakeOutcome(base, complete = true)
                val conflict = state.advanceRootFixpoint(accounting)
                if (conflict != null) return RootBakeOutcome(PropagationResult.Unsat(), complete = true)
            }
            if (state.runCancelled || accounting()) return RootBakeOutcome(base, complete = true)
            val session = PropagationSession.prepared(state, accounting, null)
            session.analyzeConflicts = false
            val run = ProbeRun(problem, base, config, session, accounting, tuning)
            val result = run.run()
            if (result is PropagationResult.Unsat) return RootBakeOutcome(result, complete = true)
            accounting.charge(problem.numBoolVars.toLong() + problem.numIntVars)
            val extra = state.rootDeductions(base.toAssumptions(), accounting)
            val merged = if (extra.isEmpty && extra.deductions.isEmpty) result
            else (result as PropagationResult.Implied).merge(extra)
            RootBakeOutcome(merged, complete = !run.pendingUnpropagated && !session.fixpointCancelled && !accounting())
        } finally {
            accounting.flush()
        }
    }

    private class ProbeRun(
        private val problem: BakedProblem,
        private var acc: PropagationResult.Implied,
        private val config: BakeConfig,
        private val session: PropagationSession,
        private val cancellation: ExecutionControl,
        tuning: PresolveTuning = PresolveTuning.DEFAULT,
    ) {
        private val perVar = IntArray(problem.numIntVars)
        private var calls = 0
        private var credit = tuning.integerProbeInitialCredit
        private val creditPerRefutation = tuning.integerProbeCreditPerRefutation
        private val weights = DoubleArray(problem.numFactors) { 1.0 }
        private val rng = Random(config.probeSeed)
        private var stopped = false
        var pendingUnpropagated = false
            private set

        fun run(): PropagationResult {
            var changed: Boolean
            do {
                val before = acc
                val order = RootBaker.sacProbeOrder(problem, acc, weights, rng, cancellation)
                for (interior in listOf(false, true)) {
                    for (v in order) {
                        cancellation.charge(1)
                        if (cancellation()) return acc
                        if (perVar[v] >= config.probeBudgetPerVar) {
                            cancellation.interruptPresolveInvocation()
                            continue
                        }
                        val domain = session.intDomain(v)
                        if (domain.isFixed) continue
                        if (!interior) {
                            probe(v, domain.min)?.let { return it }
                            if (stopped) return acc
                            if (!session.intDomain(v).isFixed) {
                                probe(v, session.intDomain(v).max)?.let { return it }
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
            if (calls >= config.probeTotalBudget || credit == 0 || cancellation()) {
                cancellation.interruptPresolveInvocation()
                stopped = true
                return false
            }
            perVar[variable]++
            calls++
            credit--
            cancellation.recordPresolveProbe()
            return true
        }

        private fun probe(variable: Int, value: Long): PropagationResult.Unsat? {
            if (!takeCall(variable)) return null
            val result = session.probeInt(variable, value)
            if (result == null) {
                cancellation.interruptPresolveInvocation()
                stopped = true
            } else if (result is PropagationResult.Unsat) {
                for (factor in result.conflictFactors) if (factor in weights.indices) weights[factor] += 1.0
                credit = minOf(
                    config.probeTotalBudget.toLong() - calls,
                    credit.toLong() + creditPerRefutation,
                ).toInt()
                acc = acc.withHole(variable, value)
                if (!takeCall(variable)) {
                    pendingUnpropagated = true
                    stopped = true
                    return null
                }
                val exclusion = session.equalityLit(variable, value, positive = false)
                val repair = session.addLearnedClause(Clause(intArrayOf(exclusion)), lbd = 1, permanent = true)
                if (repair is PropagationResult.Unsat) return repair
                val merged = acc.merge(repair as PropagationResult.Implied)
                if (merged is PropagationResult.Unsat) return merged
                acc = merged as PropagationResult.Implied
                if (session.fixpointCancelled || cancellation()) stopped = true
            } else {
                session.popLast()
            }
            return null
        }
    }
}
