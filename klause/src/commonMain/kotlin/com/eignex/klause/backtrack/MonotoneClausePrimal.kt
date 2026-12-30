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
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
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
    private var trialSample: Sample? = null
    private var bestValue = Double.POSITIVE_INFINITY
    private val phaseToken = object : ExecutionControl() {
        override val workScheduled: Boolean get() = lifetime.workScheduled()
        override fun isCancelled(): Boolean = lifetime() || params.nodeBudget?.allowance?.exhausted() == true
        override fun deadline() = lifetime.deadline()
    }
    private var closed = false
    private var polishing: BooleanArray? = null
    private var polishingIndex = 0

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
        sliceMillis: Long = Long.MAX_VALUE,
        sliceNodes: Long = -1L,
    ): Sample? {
        if (lifetime()) return null
        val startWork = work
        val start = if (lifetime.workScheduled() || sliceMillis == Long.MAX_VALUE) {
            null
        } else {
            TimeSource.Monotonic.markNow()
        }
        val slice = SliceWindow(startWork, sliceNodes, start, sliceMillis)
        if (polishing != null) {
            finishPolishing(slice)?.let { return it }
            if (polishing != null) return null
        }
        if (params.cancellation() || isDone || slice.exhausted()) return null
        while (!isDone && !params.cancellation() && !slice.exhausted()) {
            val walker = walk
            if (walker != null && walking) {
                val stepped = stepWalk(walker, slice)
                if (stepped != null) return stepped
                if (polishing != null || walkTrial) return null
                continue
            }
            val stepped = stepRepair(slice)
            if (stepped != null) return stepped
            if (polishing != null || trial != null) return null
        }
        return null
    }

    private inner class SliceWindow(
        private val startWork: Long,
        private val sliceNodes: Long,
        private val start: TimeSource.Monotonic.ValueTimeMark?,
        private val sliceMillis: Long,
    ) {
        fun remainingNodes(): Long = if (sliceNodes < 0L) -1L else (sliceNodes - (work - startWork)).coerceAtLeast(0L)

        fun remainingMillis(): Long = if (start == null) {
            Long.MAX_VALUE
        } else {
            (sliceMillis - start.elapsedNow().inWholeMilliseconds).coerceAtLeast(0L)
        }

        fun exhausted(): Boolean = (sliceNodes >= 0L && work - startWork >= sliceNodes) ||
            (start != null && start.elapsedNow().inWholeMilliseconds >= sliceMillis)

        fun walkCancellation(): ExecutionControl = if (start == null) {
            params.cancellation or phaseToken
        } else {
            params.cancellation or phaseToken or ExecutionControl.after(remainingMillis().milliseconds)
        }
    }

    private fun stepWalk(walker: ClausePrimalWalk, slice: SliceWindow): Sample? {
        if (walkIndex == variables.size) {
            walking = false
            return null
        }
        if (!walkTrial) {
            trials++
            walker.begin(variables[walkIndex], phaseToken)
            walkTrial = true
            if (slice.exhausted()) return null
        }
        val outcome = walker.advance(slice.walkCancellation(), slice.remainingNodes()) ?: return null
        walkTrial = false
        walkIndex++
        if (!outcome) {
            incomplete++
            return null
        }
        models++
        val sample = walker.sample()
        literalWork += sortedVariables.size
        accepted = withVariables(params.assumptions) { variable -> sample.boolValue(variable) }
        preparePolishing(sample)
        return finishPolishing(slice)
    }

    private fun stepRepair(slice: SliceWindow): Sample? {
        if (!bootstrap && accepted.boolValueOrNull(variables[index]) == false) {
            index++
            return null
        }
        if (trial == null) {
            trials++
            val next = if (bootstrap) accepted else accepted.withBool(variables[index], false)
            literalWork += accepted.numBools
            retireRepair()
            val scope = if (bootstrap) purePins(next) else next
            val prepared = ClausePrimalProjection.prepare(
                solver.problem, scope, params.nativeSat, phaseToken,
            ) { literalWork += it }
            val reduced = prepared.projection
            if (reduced == null) {
                if (prepared.infeasible) infeasible++ else incomplete++
                if (bootstrap) close() else index++
                return null
            }
            projection = reduced
            openRepair(
                BacktrackSolver(
                    reduced.problem, solver.lpSolveContext, tuning = solver.tuning, lpTuning = solver.lpTuning,
                ),
                Assumptions.None,
            ) ?: return null
            trial = next
            if (slice.exhausted()) return null
        }
        val search = checkNotNull(repair)
        val terminal = search.runSlice(phaseToken, slice.remainingMillis(), slice.remainingNodes()) {
            trialSample = it.sample
        }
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
            } else if (terminal is MinimizeResult.Infeasible) {
                infeasible++
            } else {
                incomplete++
            }
            return null
        }
        models++
        if (bootstrap) {
            bootstrap = false
            walk = ClausePrimalWalk(
                sample, factors, variables,
                params.assumptions, params.randomSeed, params.nodeBudget, phaseToken,
            )
            return null
        }
        accepted = completedTrial
        preparePolishing(sample)
        return finishPolishing(slice)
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

    private fun preparePolishing(sample: Sample) {
        polishing = sample.bools
        polishingIndex = 0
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

    private fun purePins(trial: Assumptions): Assumptions {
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
        if (pure.size == 0) return trial
        val pureKeys = pure.toIntArray()
        pureKeys.sort()
        val pureBoolValues = BooleanArray(pureKeys.size) { pins[pureKeys[it]].toInt() == 2 }
        return trial.mergedWith(Assumptions(pureKeys, pureBoolValues, emptyIntArray(), emptyLongArray()))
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
            literalWork += clause.literals.size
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
        val slots = MutableIntIntMap(variables.size)
        var uniqueCount = 0
        for (variable in variables) {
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

    private fun finishPolishing(slice: SliceWindow): Sample? {
        val values = checkNotNull(polishing)
        if (lifetime() || slice.exhausted()) return null
        if (!ensureOccurrences()) return null
        val slots = checkNotNull(occurrenceSlots)
        val starts = checkNotNull(occurrenceStarts)
        val clauseIndices = checkNotNull(occurrenceClauses)
        while (polishingIndex < variables.size) {
            if (lifetime() || slice.exhausted()) return null
            val variable = variables[polishingIndex++]
            if (!values[variable]) continue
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
            if (canFlip) values[variable] = false
        }
        polishing = null
        val candidate = Sample.fromOwned(values, emptyLongArray())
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
        ): MonotoneClausePrimal? {
            val problem = solver.problem
            if (problem.numIntVars != 0 || problem.numRealVars != 0 ||
                objective.intCoefficientValues.any { it != 0L }
            ) return null
            val costVariables = ArrayList<Int>()
            var literalWork = 0L
            val pollStride = PROPAGATION_WORK_PER_NODE.toInt()
            for ((variable, weight) in objective.boolWeightValues.withIndex()) {
                if (variable > 0 && variable % pollStride == 0 && lifetime()) return null
                if (weight < 0L) return null
                if (weight > 0L) costVariables.add(variable)
            }
            literalWork += objective.boolWeightValues.size
            if (costVariables.isEmpty()) return null
            costVariables.sortWith(compareByDescending<Int> { objective.boolWeightValues[it] }.thenByDescending { it })
            val rootImplied = problem.rootDeductions as? PropagationResult.Implied
            if (costVariables.any { variable ->
                    variable >= problem.numBoolVars || params.assumptions.boolValueOrNull(variable) != null
                }
            ) return null
            val variables = costVariables.filter { rootImplied?.boolValueOrNull(it) == null }
            if (variables.isEmpty()) return null
            for (factor in problem.factors) {
                if (lifetime()) return null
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
            )
        }
    }
}
