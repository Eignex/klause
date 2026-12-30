package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.search.BooleanWatchHandle
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BigInt

// The pseudo-Boolean rows of the native propagation lane, hosted by a shared session that adds them between queries.
//
// The rows run on a propagation state of their own, whose variables are only those that some row names, so a session
// pays nothing for its other Booleans. Every literal a row forces is published with its reason left to conflict
// analysis, which reads a row as the clause that explains the one deduction it asks about.
//
// The component claims no completeness at a leaf. Propagation decides a row whose variables are all assigned, and
// whoever adds a row over a variable that a leaf may leave open has to enforce it by other means.
internal class PseudoBooleanComponent : SearchComponent {
    // Null until the first row, so that a session without one never wakes this component.
    private var engine: PropagationState? = null
    internal var watchedBooleans: BooleanWatchHandle? = null
    private val localOf = MutableIntIntMap()
    private val sharedOf = IntArrayList()

    // The entry at `level` returns the engine to the end of that shared level. Only the levels below the deepest one
    // that pinned a variable have an entry.
    private val marks = ArrayList<PropagationState.LevelMark>()

    // How much of the engine's trail the session has been told about.
    private var published = 0
    private var refutedAtRoot = false

    // Adds the root-valid row `Σ weights(k)·literals(k) ≥ degree` for good. The variables are distinct, and the weights
    // and the degree are positive.
    fun addRow(weights: Array<BigInt>, literals: IntArray, degree: BigInt, context: SearchContext) {
        check(context.decisionLevel == 0) { "a pseudo-Boolean row is added at the root" }
        val state = engine ?: openEngine().also { engine = it }
        val spent = state.work
        val local = localLiterals(literals, state, context)
        state.addLearnedPb(weights, local, degree, lbd = 1, permanent = true)
        if (state.runToFixpoint(allFactors = false) != null) refutedAtRoot = true
        context.executionControls.cancellation.charge(state.work - spent)
        context.requestPropagation()
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        if (decision !is SearchDecision.Bool) return ComponentResult.Consistent
        return assertBoolean(decision.literal, context)
    }

    override fun assertBoolean(literal: Int, context: SearchContext): ComponentResult {
        val state = engine ?: return ComponentResult.Consistent
        val variable = localOf.getOrDefault(Lit.variable(literal), -1)
        if (variable < 0) return ComponentResult.Consistent
        if (refutedAtRoot) return ROOT_CONFLICT
        val value = Lit.isPositive(literal)
        if (state.assignments.assignedAt(variable)) {
            // A row that forces the opposite has not been published yet, and publishing it reports the conflict.
            return if (state.assignments.valueAt(variable) == value) ComponentResult.Consistent
            else publishForced(state, context)
        }
        val spent = state.work
        pin(variable, value, state, context.decisionLevel)
        // A fixpoint visits each row once per falsified literal, and one cut short could not be resumed.
        val conflicting = state.runToFixpoint(allFactors = false) != null
        context.executionControls.cancellation.charge(state.work - spent)
        // The conflict clause may cite literals forced on the way to the conflict.
        val told = publishForced(state, context)
        if (told !is ComponentResult.Consistent || !conflicting) return told
        if (context.decisionLevel == 0) refutedAtRoot = true
        val rows = checkNotNull(state.nativeEngine?.pbRows)
        return ComponentResult.Conflict(sharedClause(rows.conflictClause(state.nativeConflictPbRow)))
    }

    override fun propagate(context: SearchContext): ComponentResult {
        val state = engine ?: return ComponentResult.Consistent
        return if (refutedAtRoot) ROOT_CONFLICT else publishForced(state, context)
    }

    override fun retract(decisionLevel: Int) {
        if (marks.size <= decisionLevel) return
        val state = checkNotNull(engine)
        state.undoTo(marks[decisionLevel])
        while (marks.size > decisionLevel) marks.removeAt(marks.size - 1)
        published = minOf(published, state.undoTop)
    }

    override fun reasonFor(literal: Int): SearchExplanation? {
        val state = engine ?: return null
        val variable = localOf.getOrDefault(Lit.variable(literal), -1)
        if (variable < 0 || !state.assignments.assignedAt(variable)) return null
        if (state.assignments.valueAt(variable) != Lit.isPositive(literal)) return null
        val antecedents = if (state.booleanReasons.levelAt(variable) == 0) {
            emptyIntArray()
        } else {
            state.boolAntecedentsOf(variable) ?: return null
        }
        // The session keeps the clause it is given, so the engine's own copy would only pile up.
        state.lazyReasonMemo.clear()
        return sharedClause(antecedents + Lit.make(variable, Lit.isPositive(literal)))
    }

    private fun publishForced(state: PropagationState, context: SearchContext): ComponentResult {
        while (published < state.undoTop) {
            val variable = state.undoVarAt(published)
            val literal = Lit.make(sharedOf[variable], state.assignments.valueAt(variable))
            when (val result = context.publish(literal)) {
                ComponentResult.Consistent -> published++

                is ComponentResult.Conflict -> {
                    if (context.decisionLevel == 0) refutedAtRoot = true
                    return ComponentResult.Conflict(reasonFor(literal))
                }

                ComponentResult.Indeterminate -> return result
            }
        }
        return ComponentResult.Consistent
    }

    private fun pin(variable: Int, value: Boolean, state: PropagationState, level: Int) {
        if (level == 0) {
            pinAtRoot(variable, value, state)
            return
        }
        if (marks.size < level) {
            val mark = state.mark()
            while (marks.size < level) marks.add(mark)
        }
        state.pinBoolAsDecision(variable, value)
    }

    private fun pinAtRoot(variable: Int, value: Boolean, state: PropagationState) {
        // The last fixpoint leaves the row that fired last behind, which did not make this pin.
        state.currentLevel = 0
        state.currentFactor = -1
        state.pinBool(variable, value)
    }

    // The state grows once for all the variables that the row is the first to name.
    private fun localLiterals(literals: IntArray, state: PropagationState, context: SearchContext): IntArray {
        val firstNew = sharedOf.size
        val local = IntArray(literals.size) { index ->
            val shared = Lit.variable(literals[index])
            var variable = localOf.getOrDefault(shared, -1)
            if (variable < 0) {
                variable = sharedOf.size
                sharedOf.add(shared)
                localOf.put(shared, variable)
                watchedBooleans?.watch(shared)
            }
            Lit.make(variable, Lit.isPositive(literals[index]))
        }
        state.growBoolVars(sharedOf.size)
        for (variable in firstNew until sharedOf.size) {
            context.boolValue(sharedOf[variable])?.let { pinAtRoot(variable, it, state) }
        }
        return local
    }

    private fun sharedClause(local: IntArray): SearchExplanation = SearchExplanation(
        IntArray(local.size) { Lit.make(sharedOf[Lit.variable(local[it])], Lit.isPositive(local[it])) },
    )

    // The native lane takes only problems of clauses, so one true variable that no row names stands for no problem.
    private fun openEngine(): PropagationState {
        val source = Problem.of(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(Clause(intArrayOf(Lit.make(0, true)))),
        )
        val state = PropagationState(source, Assumptions.None, nativeSat = true)
        check(state.runToFixpoint(allFactors = true) == null) { "a unit clause has a model" }
        state.undoLogging = true
        sharedOf.add(Lit.NONE)
        return state
    }

    private companion object {
        val ROOT_CONFLICT = ComponentResult.Conflict(SearchExplanation(emptyIntArray()))
    }
}
