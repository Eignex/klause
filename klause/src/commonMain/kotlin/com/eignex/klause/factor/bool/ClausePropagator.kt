package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.findNonFalseLitExcept
import com.eignex.klause.factor.bool.internals.pinUnitLit
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.LearnedPropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.moveBoolWatcher
import com.eignex.klause.propagation.refreshAtomBlocker

internal class ClausePropagator(
    boolVars: IntArray?,
    override val intVars: IntArray,
    internal val literals: IntArray,
) : LearnedPropagator {

    // Learned clauses propagate from literals. Only conflict tracing needs their distinct variables.
    private var scope = boolVars
    override val boolVars: IntArray
        get() = scope ?: literals.litVars().also { scope = it }

    private var maxVarMemo: Int = -1

    internal fun allLiteralsBool(numBoolVars: Int): Boolean {
        if (literals.isEmpty()) return true
        var maxVar = maxVarMemo
        if (maxVar < 0) {
            for (lit in literals) {
                val variable = Lit.variable(lit)
                if (variable > maxVar) maxVar = variable
            }
            maxVarMemo = maxVar
        }
        return maxVar < numBoolVars
    }

    override val initialBoolWatchers: IntArray =
        if (literals.size == 1) {
            intArrayOf(literals[0])
        } else {
            intArrayOf(literals[0], literals[1])
        }

    override val initialBoolWatcherBlockers: IntArray? =
        if (literals.size == 1) null else intArrayOf(literals[1], literals[0])

    override fun propagate(state: PropagationState, factorId: Int): Boolean =
        propagateClause(state, factorId) { literals }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray = literals
}

// Base factor IDs resolve clauses in the declared Boolean namespace. Virtual atom clauses use the separate
// deferred level calculation in the source-bound propagator.
internal object IndexedPresolveClausePropagator : Propagator {
    fun literalsAt(state: PropagationState, factorId: Int): IntArray =
        (state.problem.factors[factorId] as Clause).literals

    override fun propagate(state: PropagationState, factorId: Int): Boolean =
        propagateClause(state, factorId) { literalsAt(state, factorId) }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray = literalsAt(state, factorId)
}

// Two-watched-literal propagation (Moskewicz et al., "Chaff: engineering an efficient SAT solver",
// DAC 2001, https://doi.org/10.1145/378239.379017). Watches are not snapshotted across push/pop: the
// invariant is only that they point at non-false literals, and the first propagate after a restore
// moves a watch left on a false literal.
private inline fun propagateClause(
    state: PropagationState,
    factorId: Int,
    readLiterals: () -> IntArray,
): Boolean {
    val literals = readLiterals()
    if (literals.size == 1) {
        val lit = literals[0]
        val t = state.litTruth(lit)
        state.settleClauseLevel(literals)
        return if (t == null) {
            state.pinLit(lit, antecedents = null)
        } else {
            t
        }
    }
    val watches = (state.refPayload[factorId] as IntArray?) ?: run {
        val w = intArrayOf(0, 1)
        state.refPayload[factorId] = w
        w
    }
    val firstLit = literals[watches[0]]
    val firstTruth = state.watchedLitTruth(firstLit)
    if (firstTruth == true) {
        val other = literals[watches[1]]
        if (Lit.variable(other) >= state.problem.numBoolVars && state.litFalse(other)) {
            state.refreshAtomBlocker(factorId, other, firstLit)
        }
        return true
    }
    val secondLit = literals[watches[1]]
    val secondTruth = state.watchedLitTruth(secondLit)
    if (secondTruth == true) {
        if (firstTruth == false) state.refreshAtomBlocker(factorId, firstLit, secondLit)
        return true
    }

    // Moving a watch changes only subscriptions, so truth stays valid for unchanged watches.
    state.work += state.watchPredicateWork(firstLit)
    if (firstTruth == false) {
        val rep = findNonFalseLitExcept(state, literals, watches[0], watches[1])
        if (rep >= 0) {
            state.moveBoolWatcher(factorId, literals[watches[0]], literals[rep], literals[watches[1]])
            watches[0] = rep
        }
    }
    state.work += state.watchPredicateWork(secondLit)
    if (secondTruth == false) {
        val rep = findNonFalseLitExcept(state, literals, watches[1], watches[0])
        if (rep >= 0) {
            state.moveBoolWatcher(factorId, literals[watches[1]], literals[rep], literals[watches[0]])
            watches[1] = rep
        }
    }

    val finalFirstLit = literals[watches[0]]
    val finalFirstTruth = state.watchTruthAfterMove(finalFirstLit, firstLit, firstTruth)
    if (finalFirstTruth == true) return true
    val finalSecondLit = literals[watches[1]]
    val finalSecondTruth = state.watchTruthAfterMove(finalSecondLit, secondLit, secondTruth)
    if (finalSecondTruth == true) return true

    state.work += state.watchPredicateWork(finalFirstLit) + state.watchPredicateWork(finalSecondLit)
    val w0False = finalFirstTruth == false
    val w1False = finalSecondTruth == false
    if (w0False || w1False) state.settleClauseLevel(literals)
    return when {
        w0False && w1False -> false
        w0False -> pinUnitLit(state, literals, watches[1])
        w1False -> pinUnitLit(state, literals, watches[0])
        else -> true
    }
}

// Reusing the truth does not change the work charged for a watched predicate.
private fun PropagationState.watchPredicateWork(lit: Int): Long =
    if (Lit.variable(lit) < problem.numBoolVars) 1L else 2L

private fun PropagationState.watchTruthAfterMove(lit: Int, previousLit: Int, truth: Boolean?): Boolean? {
    if (lit != previousLit) return watchedLitTruth(lit)
    work += watchPredicateWork(lit)
    return truth
}
