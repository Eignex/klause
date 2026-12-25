package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal class MonotoneClausePrimal private constructor(
    private val solver: BacktrackSolver,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val lifetime: ExecutionControl,
    private val variables: List<Int>,
    private val factors: Array<out Factor>,
    private var literalWork: Long,
    private val activeBudgetMillis: Long,
    private var activeMillis: Long,
) : AutoCloseable {
    private var occurrenceSlots: MutableIntIntMap? = null
    private var occurrenceStarts: IntArray? = null
    private var occurrenceClauses: IntArray? = null
    private val sortedVariables = variables.toIntArray().apply { sort() }
    private var accepted = withVariables(params.assumptions) { true }
    private var index = 0
    private var bootstrap = true
    private var walk: ClausePrimalWalk? = null
    private var walking = true
    private var walkIndex = 0
    private var walkTrial = false
    private var repair: ResumableMinimize? = null
    private var projection: ClausePrimalProjection? = null
    private var completedWork = 0L
    private var trial: Assumptions? = null
    private var pure: List<Int> = emptyList()
    private var trialSample: Sample? = null
    private var bestValue = Double.POSITIVE_INFINITY
    private var activeStart: TimeSource.Monotonic.ValueTimeMark? = null
    private val phaseToken = object : ExecutionControl() {
        override val workScheduled: Boolean get() = lifetime.workScheduled()
        override fun isCancelled(): Boolean = lifetime() || params.nodeBudget?.allowance?.exhausted() == true ||
            (!lifetime.workScheduled() &&
                activeMillis + (activeStart?.elapsedNow()?.inWholeMilliseconds ?: 0L) >= activeBudgetMillis)
        override fun deadline() = lifetime.deadline()
    }
    private var closed = false
    private var polishing: Sample? = null
    private var polishingVariables: List<Int> = emptyList()
    private var polishingIndex = 0
    private var polishingPureCount = 0

    var trials: Long = 0L
        private set
    var models: Long = 0L
        private set
    var proposals: Long = 0L
        private set

    var rejected: Long = 0L
        private set

    var infeasible: Long = 0L
        private set

    var incomplete: Long = 0L
        private set

    val work: Long
        get() = completedWork + (repair?.work ?: 0L) + (walk?.work ?: 0L) + literalWork / PROPAGATION_WORK_PER_NODE
    val isDone: Boolean
        get() = closed || (polishing == null && (index == variables.size || phaseToken()))

    fun advance(
        sliceMillis: Long = solver.tuning.clausePrimalDefaultCallMillis,
        sliceNodes: Long = -1L,
    ): Sample? {
        val start = TimeSource.Monotonic.markNow()
        activeStart = start
        try {
            return advanceBody(sliceMillis, sliceNodes)
        } finally {
            activeMillis += start.elapsedNow().inWholeMilliseconds
            activeStart = null
        }
    }

    private fun advanceBody(sliceMillis: Long, sliceNodes: Long): Sample? {
        if (lifetime()) return null
        if (polishing != null) {
            finishPolishing()?.let { return it }
            if (polishing != null) return null
        }
        if (params.cancellation() || isDone) return null
        val startWork = work
        val start = TimeSource.Monotonic.markNow()
        while (!isDone && !params.cancellation()) {
            val walker = walk
            if (walker != null && walking) {
                if (walkIndex == variables.size) {
                    walking = false
                    continue
                }
                if (!walkTrial) {
                    trials++
                    walker.begin(variables[walkIndex], phaseToken)
                    walkTrial = true
                }
                val nodes = if (sliceNodes < 0L) -1L else (sliceNodes - (work - startWork)).coerceAtLeast(0L)
                val cancellation = if (lifetime.workScheduled() || sliceMillis == Long.MAX_VALUE) {
                    params.cancellation or phaseToken
                } else {
                    val millis = (sliceMillis - start.elapsedNow().inWholeMilliseconds).coerceAtLeast(0L)
                    params.cancellation or phaseToken or ExecutionControl.after(millis.milliseconds)
                }
                val outcome = walker.advance(cancellation, nodes) ?: return null
                walkTrial = false
                walkIndex++
                if (!outcome) {
                    incomplete++
                    continue
                }
                models++
                val sample = walker.sample()
                accepted = withVariables(params.assumptions) { variable -> sample.boolValue(variable) }
                preparePolishing(sample, emptyList())
                finishPolishing()?.let { return it }
                if (polishing != null) return null
                continue
            }
            if (!bootstrap && accepted.boolValueOrNull(variables[index]) == false) {
                index++
                continue
            }
            if (trial == null) {
                trials++
                val next = if (bootstrap) accepted else accepted.withBool(variables[index], false)
                retireRepair()
                val scope = if (bootstrap) purePins(next).first else next
                val prepared = ClausePrimalProjection.prepare(
                    solver.problem, scope, params.nativeSat, phaseToken,
                ) { literalWork += it }
                val reduced = prepared.projection
                if (reduced == null) {
                    if (prepared.infeasible) infeasible++ else incomplete++
                    if (bootstrap) {
                        close()
                        return null
                    }
                    index++
                    continue
                }
                projection = reduced
                pure = emptyList()
                openRepair(
                    BacktrackSolver(reduced.problem, solver.lpSolveContext, tuning = solver.tuning),
                    Assumptions.None,
                ) ?: return null
                trial = next
            }
            val nodes = if (sliceNodes < 0L) -1L else (sliceNodes - (work - startWork)).coerceAtLeast(0L)
            val millis = if (lifetime.workScheduled() || sliceMillis == Long.MAX_VALUE) {
                Long.MAX_VALUE
            } else {
                (sliceMillis - start.elapsedNow().inWholeMilliseconds).coerceAtLeast(0L)
            }
            val search = checkNotNull(repair)
            val terminal = search.runSlice(phaseToken, millis, nodes) { trialSample = it.sample }
            if (terminal == null && trialSample == null) return null
            if (!bootstrap) index++
            val completedTrial = checkNotNull(trial)
            trial = null
            val raw = trialSample ?: (terminal as? MinimizeResult.WithSample)?.sample
            val sample = raw?.let { projection?.lift(it) ?: it }
            trialSample = null
            if (sample == null) {
                if (bootstrap) {
                    close()
                    return null
                }
                if (terminal is MinimizeResult.Infeasible) infeasible++ else incomplete++
                continue
            }
            models++
            if (bootstrap) {
                bootstrap = false
                walk = ClausePrimalWalk(
                    sample, factors, objective.boolWeightValues.indices.filter { objective.boolWeightValues[it] > 0L },
                    params.assumptions, params.randomSeed, params.nodeBudget, phaseToken,
                )
                continue
            }
            accepted = completedTrial
            preparePolishing(sample, pure)
            finishPolishing()?.let { return it }
            if (polishing != null) return null
        }
        return null
    }

    private fun openRepair(model: BacktrackSolver, assumptions: Assumptions): ResumableMinimize? = try {
        ResumableMinimize(
            model, LinearObjective(),
            BacktrackPresets.satOptimized(
                params.randomSeed, inprocess = false, cancellation = phaseToken,
            ).copy(
                assumptions = assumptions, nativeSat = params.nativeSat, pbLearning = false,
                nodeBudget = params.nodeBudget, targetPhasing = false, valueSelector = IndomainMin,
            ),
            rebindable = true,
            ownsWorkDebt = false,
        ).also { repair = it }
    } catch (cancelled: SearchInitializationCancelled) {
        completedWork += cancelled.work
        close()
        null
    }

    private fun retireRepair() {
        val previous = repair ?: return
        previous.close()
        completedWork += previous.work
        repair = null
        projection = null
    }

    private fun preparePolishing(sample: Sample, pureVariables: List<Int>) {
        polishing = Sample(sample.bools, sample.ints)
        polishingVariables = pureVariables + variables
        polishingIndex = 0
        polishingPureCount = pureVariables.size
        clearOccurrences()
    }

    private fun clearOccurrences() {
        occurrenceSlots = null
        occurrenceStarts = null
        occurrenceClauses = null
    }

    private fun withVariables(base: Assumptions, valueOf: (Int) -> Boolean): Assumptions =
        base.mergedWith(Assumptions(
            boolKeys = sortedVariables,
            boolValues = BooleanArray(sortedVariables.size) { valueOf(sortedVariables[it]) },
            intKeys = emptyIntArray(),
            intValues = emptyLongArray(),
        ))

    private fun purePins(trial: Assumptions): Pair<Assumptions, List<Int>> {
        val pins = ByteArray(solver.problem.numBoolVars)
        trial.forEachBool { variable, value ->
            if (variable in pins.indices) pins[variable] = if (value) 2 else 1
        }
        val pure = IntArrayList()
        while (!params.cancellation() && !phaseToken()) {
            val polarity = residualPolarity(pins) ?: break
            var added = false
            for (variable in polarity.indices) {
                val p = polarity[variable]
                if (p == 1 || p == 2) {
                    pins[variable] = if (p == 1) 2 else 1
                    pure.add(variable)
                    added = true
                }
            }
            if (!added) break
        }
        if (pure.size == 0) return trial to emptyList()
        val pureKeys = pure.toIntArray()
        pureKeys.sort()
        val pureBoolValues = BooleanArray(pureKeys.size) { pins[pureKeys[it]].toInt() == 2 }
        val pureList = ArrayList<Int>(pure.size)
        for (i in 0 until pure.size) pureList.add(pure[i])
        return trial.mergedWith(Assumptions(pureKeys, pureBoolValues, emptyIntArray(), emptyLongArray())) to pureList
    }

    private fun residualPolarity(pins: ByteArray): IntArray? {
        val polarity = IntArray(solver.problem.numBoolVars)
        for (factor in factors) {
            if (params.cancellation() || phaseToken()) return null
            val clause = factor as Clause
            literalWork += clause.literals.size
            var satisfied = false
            for (literal in clause.literals) {
                val pin = pins[Lit.variable(literal)].toInt()
                if (pin != 0 && Lit.evaluate(literal, pin == 2)) {
                    satisfied = true
                    break
                }
            }
            if (satisfied) continue
            for (literal in clause.literals) {
                val variable = Lit.variable(literal)
                if (pins[variable].toInt() == 0) polarity[variable] = polarity[variable] or
                    if (Lit.isPositive(literal)) 1 else 2
            }
        }
        return polarity
    }

    // Visits each clause once per slot it mentions, false once the lifetime ends.
    private inline fun forEachOccurrence(slots: MutableIntIntMap, count: Int, visit: (Int, Int) -> Unit): Boolean {
        val seenClause = IntArray(count) { -1 }
        for (clauseIndex in factors.indices) {
            if (lifetime()) return false
            val clause = factors[clauseIndex] as Clause
            for (literal in clause.literals) {
                val slot = slots.getOrDefault(Lit.variable(literal), -1)
                if (slot >= 0 && seenClause[slot] != clauseIndex) {
                    seenClause[slot] = clauseIndex
                    visit(slot, clauseIndex)
                }
            }
        }
        return true
    }

    private fun ensureOccurrences(): Boolean {
        if (occurrenceStarts != null) return true
        val slots = MutableIntIntMap(polishingVariables.size)
        var uniqueCount = 0
        for (variable in polishingVariables) {
            if (slots.getOrDefault(variable, -1) < 0) slots.put(variable, uniqueCount++)
        }
        val counts = IntArray(uniqueCount)
        var totalEntries = 0
        val counted = forEachOccurrence(slots, uniqueCount) { slot, _ ->
            counts[slot]++
            totalEntries++
        }
        if (!counted) return false
        val starts = IntArray(uniqueCount + 1)
        var offset = 0
        for (slot in 0 until uniqueCount) {
            starts[slot] = offset
            offset += counts[slot]
            counts[slot] = starts[slot]
        }
        starts[uniqueCount] = offset
        val clauseIndices = IntArray(totalEntries)
        val filled = forEachOccurrence(slots, uniqueCount) { slot, clauseIndex ->
            clauseIndices[counts[slot]++] = clauseIndex
        }
        if (!filled) return false
        occurrenceSlots = slots
        occurrenceStarts = starts
        occurrenceClauses = clauseIndices
        return true
    }

    private fun finishPolishing(): Sample? {
        val candidate = checkNotNull(polishing)
        if (!ensureOccurrences()) return null
        val slots = checkNotNull(occurrenceSlots)
        val starts = checkNotNull(occurrenceStarts)
        val clauseIndices = checkNotNull(occurrenceClauses)
        val values = candidate.bools
        val budget = if (lifetime.workScheduled()) lifetime
        else lifetime or ExecutionControl.after(solver.tuning.clausePrimalPolishingBudgetMillis.milliseconds)
        while (polishingIndex < polishingVariables.size) {
            if (budget()) return null
            val pureVariable = polishingIndex < polishingPureCount
            val variable = polishingVariables[polishingIndex++]
            if (!pureVariable && !values[variable]) continue
            // Every reader needs another satisfied literal before removing this
            // variable's contribution. Polishing must preserve feasibility without
            // asking a repair search to certify the changed point.
            val slot = slots.getOrDefault(variable, -1)
            var canFlip = true
            if (slot >= 0) {
                for (pos in starts[slot] until starts[slot + 1]) {
                    val clause = factors[clauseIndices[pos]] as Clause
                    var satisfiedElsewhere = false
                    for (literal in clause.literals) {
                        literalWork++
                        val other = Lit.variable(literal)
                        if (other != variable && Lit.evaluate(literal, values[other])) {
                            satisfiedElsewhere = true
                            break
                        }
                    }
                    if (!satisfiedElsewhere) {
                        canFlip = false
                        break
                    }
                }
            }
            if (canFlip) values[variable] = !values[variable]
        }
        polishing = null
        clearOccurrences()
        val value = objective.evaluate(candidate)
        return if (value < bestValue) {
            bestValue = value
            proposals++
            candidate
        } else {
            null
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        repair?.close()
        // The enclosing search charges differences of `work`, so a released walk leaves its share behind.
        completedWork += walk?.work ?: 0L
        walk = null
        polishing = null
        clearOccurrences()
    }

    companion object {
        fun create(
            solver: BacktrackSolver,
            objective: LinearObjective,
            params: BacktrackParams,
            lifetime: ExecutionControl,
            activeBudgetMillis: Long = solver.tuning.clausePrimalActiveMillis,
        ): MonotoneClausePrimal? {
            val start = TimeSource.Monotonic.markNow()
            val problem = solver.problem
            if (problem.numIntVars != 0 || problem.numRealVars != 0 ||
                objective.intCoefficientValues.any { it != 0L }
            ) return null
            val costVariables = ArrayList<Int>()
            val maxCostVariables = solver.tuning.clausePrimalMaxCostVariables
            for ((variable, weight) in objective.boolWeightValues.withIndex()) {
                if (weight < 0L || (weight > 0L && costVariables.size == maxCostVariables)) return null
                if (weight > 0L) costVariables.add(variable)
            }
            if (costVariables.isEmpty()) return null
            costVariables.sortWith(compareByDescending<Int> { objective.boolWeightValues[it] }.thenByDescending { it })
            val rootImplied = problem.rootDeductions as? PropagationResult.Implied
            if (costVariables.any { variable ->
                    variable >= problem.numBoolVars || params.assumptions.boolValueOrNull(variable) != null
                }
            ) return null
            val variables = costVariables.filter { rootImplied?.boolValueOrNull(it) == null }
            if (variables.isEmpty()) return null
            var literalWork = 0L
            for (factor in problem.factors) {
                if (lifetime() || (!lifetime.workScheduled() &&
                        start.elapsedNow().inWholeMilliseconds >= activeBudgetMillis)
                ) return null
                val clause = factor as? Clause ?: return null
                for (literal in clause.literals) {
                    literalWork++
                    val variable = Lit.variable(literal)
                    if (variable >= problem.numBoolVars) return null
                    if (!Lit.isPositive(literal) &&
                        (objective.boolWeightValues.getOrNull(variable) ?: 0L) > 0L
                    ) return null
                }
            }
            val rootPins = rootImplied?.toAssumptions() ?: Assumptions.None
            val scopedParams = params.copy(assumptions = rootPins.mergedWith(params.assumptions))
            return MonotoneClausePrimal(
                solver, objective, scopedParams, lifetime, variables,
                problem.factors, literalWork,
                activeBudgetMillis, start.elapsedNow().inWholeMilliseconds,
            )
        }
    }
}
