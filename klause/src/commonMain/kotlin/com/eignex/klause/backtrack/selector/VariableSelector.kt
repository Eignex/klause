package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.TierVarSelect
import com.eignex.klause.backtrack.TieredValueSelector
import com.eignex.klause.backtrack.TieredVariableSelector
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.VariableBranching
import kotlin.random.Random

/**
 * [VariableBranching] over finite domains, plus the hooks only that substrate delivers: a witness at a
 * solution, the reason set at a conflict, and the singletons a fixpoint forced. Heuristics that need none
 * of them are written against [com.eignex.klause.solver.search.BranchingState] and bound via [asSelector].
 */
interface VariableSelector : VariableBranching<PropagationSession> {
    /** Pick the next variable to branch on, or null when none still needs a decision. */
    @Suppress("PARAMETER_NAME_CHANGED_ON_OVERRIDE")
    override fun pick(session: PropagationSession, rng: Random): VarRef?

    /** A fresh, unshared instance for one solve; stateless selectors return this. */
    override fun fresh(): VariableSelector

    /**
     * Observation hook called once when this fresh selector is attached to its native session, before
     * search and LP branch proposals. The session may still await root initialization; this hook must
     * not mutate it.
     */
    fun onSessionCreated(session: PropagationSession) {}

    /** Called once per solution the search reaches. */
    fun onSolution(snapshot: Sample) {}

    /**
     * Conflict notification with the reason set the propagation engine assembled; [varRef] is the decision
     * that triggered it. Defaults to the variable-only [onConflict].
     */
    fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        onConflict(varRef)
    }

    /** Called after every successful propagation step with the variables it forced into singletons. */
    fun onPropagation(implied: PropagationResult.Implied) {}
}

internal interface SelectorConfigKeyed {
    fun configKey(): Any
}

internal interface SelectorNeeds {
    val needsConflictFactors: Boolean get() = false
    val needsPropagationImplied: Boolean get() = false
}

internal interface PrimitiveUnassignSelector {
    fun onUnassignBool(varId: Int)
    fun onUnassignInt(varId: Int)
}

internal interface IntConflictLiteralSelector {
    val supportsIntConflictLiterals: Boolean

    fun onSessionAttached(session: PropagationSession)

    fun pickBranch(
        session: PropagationSession,
        rng: Random,
        allowIntLiterals: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice?

    fun pickOpenIntLiteralForVar(
        session: PropagationSession,
        varId: Int,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): Boolean

    fun onConflictWithLiterals(
        varRef: VarRef?,
        conflict: BranchingConflict,
        unsat: PropagationResult.Unsat?,
        intLiterals: IntConflictLiteralBuffer?,
    )

    fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean)
}

internal interface IntConflictLiteralValuePolicy {
    fun allowsIntConflictLiteralBranching(): Boolean
    fun guidedIntValue(varId: Int): Long? = null
}

internal fun VariableSelector.asIntConflictLiteralSelector(): IntConflictLiteralSelector? = when (this) {
    is IntConflictLiteralSelector -> this
    is LastConflict -> object : IntConflictLiteralSelector {
        override val supportsIntConflictLiterals: Boolean
            get() = this@asIntConflictLiteralSelector.supportsIntConflictLiterals
        override fun onSessionAttached(session: PropagationSession) =
            this@asIntConflictLiteralSelector.onSessionAttached(session)
        override fun pickBranch(
            session: PropagationSession,
            rng: Random,
            allowIntLiterals: Boolean,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): IntBranchChoice? =
            this@asIntConflictLiteralSelector.pickBranch(session, rng, allowIntLiterals, out, openPredicate)
        override fun pickOpenIntLiteralForVar(
            session: PropagationSession,
            varId: Int,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): Boolean = this@asIntConflictLiteralSelector.pickOpenIntLiteralForVar(session, varId, out, openPredicate)
        override fun onConflictWithLiterals(
            varRef: VarRef?,
            conflict: BranchingConflict,
            unsat: PropagationResult.Unsat?,
            intLiterals: IntConflictLiteralBuffer?,
        ) = this@asIntConflictLiteralSelector.onConflictWithLiterals(varRef, conflict, unsat, intLiterals)
        override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) =
            this@asIntConflictLiteralSelector.onCommitIntLiteral(varId, isEq, threshold, preferFirst)
    }
    is TieredVariableSelector -> object : IntConflictLiteralSelector {
        override val supportsIntConflictLiterals: Boolean
            get() = this@asIntConflictLiteralSelector.supportsIntConflictLiterals
        override fun onSessionAttached(session: PropagationSession) =
            this@asIntConflictLiteralSelector.onSessionAttached(session)
        override fun pickBranch(
            session: PropagationSession,
            rng: Random,
            allowIntLiterals: Boolean,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): IntBranchChoice? =
            this@asIntConflictLiteralSelector.pickBranch(session, rng, allowIntLiterals, out, openPredicate)
        override fun pickOpenIntLiteralForVar(
            session: PropagationSession,
            varId: Int,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): Boolean = this@asIntConflictLiteralSelector.pickOpenIntLiteralForVar(session, varId, out, openPredicate)
        override fun onConflictWithLiterals(
            varRef: VarRef?,
            conflict: BranchingConflict,
            unsat: PropagationResult.Unsat?,
            intLiterals: IntConflictLiteralBuffer?,
        ) = this@asIntConflictLiteralSelector.onConflictWithLiterals(varRef, conflict, unsat, intLiterals)
        override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) =
            this@asIntConflictLiteralSelector.onCommitIntLiteral(varId, isEq, threshold, preferFirst)
    }
    else -> null
}

internal fun ValueSelector.allowsIntConflictLiteralBranching(): Boolean = when (this) {
    is IntConflictLiteralValuePolicy -> allowsIntConflictLiteralBranching()
    is TieredValueSelector -> allowsIntConflictLiteralBranching()
    IndomainRandom,
    IndomainCompactDiffnEnds,
    IndomainMin,
    IndomainMax,
    IndomainMiddle,
    IndomainMedian,
    IndomainSplit,
    -> true
    is SolutionGuided -> baseSelector.allowsIntConflictLiteralBranching()
    else -> false
}

internal fun ValueSelector.guidedIntValueOrNull(varId: Int): Long? = when (this) {
    is IntConflictLiteralValuePolicy -> guidedIntValue(varId)
    is TieredValueSelector -> guidedIntValue(varId)
    is SolutionGuided -> guidedIntValue(varId)
    else -> null
}

// A wrapper that only forwards unassignments resolves to the selector it wraps; one without a primitive hook gets
// its [VariableSelector.onUnassign] calls boxed.
internal fun VariableSelector.primitiveUnassign(): PrimitiveUnassignSelector = when (this) {
    is PrimitiveUnassignSelector -> this
    is ConflictOrdering -> base.primitiveUnassign()
    is LastConflict -> base.primitiveUnassign()
    is TieredVariableSelector -> fallback.primitiveUnassign()
    is Chb -> object : PrimitiveUnassignSelector {
        override fun onUnassignBool(varId: Int) = this@primitiveUnassign.onUnassignBool(varId)
        override fun onUnassignInt(varId: Int) = this@primitiveUnassign.onUnassignInt(varId)
    }
    else -> object : PrimitiveUnassignSelector {
        override fun onUnassignBool(varId: Int) = onUnassign(VarRef.Bool(varId))
        override fun onUnassignInt(varId: Int) = onUnassign(VarRef.IntVar(varId))
    }
}

internal fun VariableSelector.needsConflictFactors(): Boolean = when (this) {
    is SelectorNeeds -> needsConflictFactors
    is LastConflict -> needsConflictFactors()
    is TieredVariableSelector -> tiers.any { it.varSelect == TierVarSelect.DomWdeg } || fallback.needsConflictFactors()
    is DomWdeg -> true
    is Chb,
    is ActivityBasedSearch,
    is RegressionVariableSelector,
    SmallestDomain,
    MostConstrained,
    Occurrence,
    LargestDomain,
    SmallestLowerBound,
    LargestUpperBound,
    DomainMaxRegret,
    InputOrder,
    RandomVariable,
    -> false
    else -> true
}

internal fun VariableSelector.needsPropagationImplied(): Boolean = when (this) {
    is SelectorNeeds -> needsPropagationImplied
    is LastConflict -> needsPropagationImplied()
    is TieredVariableSelector -> fallback.needsPropagationImplied()
    is Chb, is ActivityBasedSearch -> true
    is DomWdeg,
    is RegressionVariableSelector,
    SmallestDomain,
    MostConstrained,
    Occurrence,
    LargestDomain,
    SmallestLowerBound,
    LargestUpperBound,
    DomainMaxRegret,
    InputOrder,
    RandomVariable,
    -> false
    else -> true
}

internal fun VariableSelector.configKey(): Any = when (this) {
    is Chb -> configKey()
    is LastConflict -> configKey()
    is SelectorConfigKeyed -> configKey()
    else -> this
}

internal fun ValueSelector.configKey(): Any = when (this) {
    is SolutionGuided -> configKey()
    is SelectorConfigKeyed -> configKey()
    else -> this
}
