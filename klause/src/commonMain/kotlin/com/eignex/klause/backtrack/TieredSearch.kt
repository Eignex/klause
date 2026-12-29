package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IntConflictLiteralSelector
import com.eignex.klause.backtrack.selector.IntConflictLiteralValuePolicy
import com.eignex.klause.backtrack.selector.ValueSelector
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.backtrack.selector.allowsIntConflictLiteralBranching
import com.eignex.klause.backtrack.selector.firstOpenVariable
import com.eignex.klause.backtrack.selector.guidedIntValueOrNull
import com.eignex.klause.backtrack.selector.highestOpenVariable
import com.eignex.klause.backtrack.selector.randomOpenVariable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.numbers.saturatedSub
import kotlin.random.Random

/**
 * Within-tier variable selection for [TieredVariableSelector]. A tier restricts the
 * candidate set to its listed variables, so the dynamic heap-backed heuristics aren't
 * reusable here; these are the strategies MiniZinc search annotations name, evaluated
 * by a linear scan over the tier's (typically small) variable list.
 */
enum class TierVarSelect {
    /** First free variable in the tier's listed order (`input_order`). */
    InputOrder,

    /** Smallest current domain (`first_fail`). */
    SmallestDomain,

    /** Largest current domain (`anti_first_fail`). */
    LargestDomain,

    /** Smallest domain minimum (`smallest`). */
    SmallestLowerBound,

    /** Largest domain maximum (`largest`). */
    LargestUpperBound,

    /** Uniformly random free variable (`random_order`). */
    RandomOrder,

    /** Largest gap between the two smallest domain values (`max_regret`). */
    MaxRegret,
}

/**
 * One search tier: the variable ids it owns (in annotation order), how to pick among
 * them, and how to order values for them. Mirrors one `int_search` / `bool_search`
 * block of a MiniZinc `seq_search`.
 */
class SearchTier(
    /** Bool var ids in this tier, in the annotated array's order. */
    val boolVars: IntArray,
    /** Int var ids in this tier, in the annotated array's order. */
    val intVars: IntArray,
    /** Variable selection within the tier. */
    val varSelect: TierVarSelect,
    /** Value ordering for variables this tier owns. */
    val valueSelector: ValueSelector,
)

/**
 * Static search phases over annotated variable arrays (MiniZinc `seq_search`). Picks from
 * the first tier that still has a free variable, using that tier's [TierVarSelect];
 * when every tier is fully assigned, delegates to [fallback] so the search completes the
 * remaining (typically introduced/auxiliary) variables. Conflict and propagation hooks
 * forward to the fallback so an activity-driven fallback keeps learning during the
 * tiered phase.
 */
class TieredVariableSelector(
    /** The search phases, in exploration order. */
    val tiers: List<SearchTier>,
    /** Completes the variables no tier owns once every tier is assigned. */
    val fallback: VariableSelector,
) : VariableSelector,
    IntConflictLiteralSelector {
    private val fallbackLiterals: IntConflictLiteralSelector? = fallback as? IntConflictLiteralSelector

    override val supportsIntConflictLiterals: Boolean
        get() = fallbackLiterals?.supportsIntConflictLiterals == true

    // Built per problem from its search annotations, then used for one search; not reused.
    override fun fresh() = this

    override fun onSessionCreated(session: PropagationSession) {
        fallback.onSessionCreated(session)
    }

    override fun pick(session: PropagationSession, rng: Random): VarRef? {
        for (tier in tiers) {
            pickInTier(tier, session, rng)?.let { return it }
        }
        return fallback.pick(session, rng)
    }

    override fun pickBranch(
        session: PropagationSession,
        rng: Random,
        allowIntLiterals: Boolean,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        for (tier in tiers) {
            pickInTier(tier, session, rng)?.let { return out.setVariable(it) }
        }
        return fallbackLiterals?.pickBranch(session, rng, allowIntLiterals, out, openPredicate)
            ?: fallback.pick(session, rng)?.let(out::setVariable)
    }

    override fun pickOpenIntLiteralForVar(
        session: PropagationSession,
        varId: Int,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): Boolean = fallbackLiterals?.pickOpenIntLiteralForVar(session, varId, out, openPredicate) ?: false

    private fun pickInTier(tier: SearchTier, session: PropagationSession, rng: Random): VarRef? =
        when (tier.varSelect) {
            TierVarSelect.InputOrder -> session.firstOpenVariable(tier.boolVars, tier.intVars)
            TierVarSelect.RandomOrder -> session.randomOpenVariable(rng, tier.boolVars, tier.intVars)
            TierVarSelect.SmallestDomain -> bestOpen(tier, session, boolScore = 2L.inv()) { it.valueCount.inv() }
            TierVarSelect.LargestDomain -> bestOpen(tier, session, boolScore = 2L) { it.valueCount }
            TierVarSelect.SmallestLowerBound -> bestOpen(tier, session, boolScore = 0L.inv()) { it.min.inv() }
            TierVarSelect.LargestUpperBound -> bestOpen(tier, session, boolScore = 1L) { it.max }
            TierVarSelect.MaxRegret -> bestOpen(tier, session, boolScore = 1L) {
                saturatedSub(it.higher(it.min), it.min)
            }
        }

    // `boolScore` is what `intScore` gives the domain {0, 1}.
    private inline fun bestOpen(
        tier: SearchTier,
        session: PropagationSession,
        boolScore: Long,
        intScore: (IntDomain) -> Long,
    ): VarRef? = session.highestOpenVariable(
        tier.boolVars,
        tier.intVars,
        boolScore = { boolScore },
        intScore = { intScore(session.intDomain(it)) },
    )

    override fun onConflict(varRef: VarRef) = fallback.onConflict(varRef)
    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) = fallback.onConflict(varRef, conflict)
    override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) = fallback.onConflict(varRef, unsat)
    override fun onConflictWithLiterals(
        varRef: VarRef?,
        conflict: BranchingConflict,
        unsat: PropagationResult.Unsat?,
        intLiterals: IntConflictLiteralBuffer?,
    ) {
        val litFallback = fallbackLiterals
        when {
            litFallback != null -> litFallback.onConflictWithLiterals(varRef, conflict, unsat, intLiterals)
            varRef != null && unsat != null -> fallback.onConflict(varRef, unsat)
            else -> fallback.onConflict(varRef, conflict)
        }
    }
    override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
        fallbackLiterals?.onCommitIntLiteral(varId, isEq, threshold, preferFirst)
    }
    override fun onCommit(varRef: VarRef) = fallback.onCommit(varRef)
    override fun onPropagation(implied: PropagationResult.Implied) = fallback.onPropagation(implied)
    override fun onRestart() = fallback.onRestart()
    override fun onSolution(snapshot: Sample) = fallback.onSolution(snapshot)
    override val tracksUnassign: Boolean get() = fallback.tracksUnassign
    override fun onUnassign(varRef: VarRef) = fallback.onUnassign(varRef)
}

/**
 * Per-tier value ordering companion to [TieredVariableSelector]: variables owned by a
 * tier use that tier's [SearchTier.valueSelector]; everything else uses [fallback].
 * Conflict and commit hooks go to the owning selector; restart and solution hooks broadcast to
 * every tier heuristic plus the fallback so stateful wrappers (solution-guided, impact) stay coherent.
 */
class TieredValueSelector(
    /** The search phases, in ownership-priority order. */
    val tiers: List<SearchTier>,
    /** Orders values for the variables no tier owns. */
    val fallback: ValueSelector,
    numBoolVars: Int,
    numIntVars: Int,
) : ValueSelector,
    IntConflictLiteralValuePolicy {
    override fun allowsIntConflictLiteralBranching(): Boolean = fallback.allowsIntConflictLiteralBranching()
    override fun guidedIntValue(varId: Int): Long? = fallback.guidedIntValueOrNull(varId)

    // Built per problem (its ownership arrays are sized to the model) and used for one search; not reused.
    override fun fresh() = this

    // Owning tier index + 1, 0 for unowned; the first-listed tier wins when arrays overlap.
    private val boolOwner = IntArray(numBoolVars)
    private val intOwner = IntArray(numIntVars)

    init {
        for ((idx, tier) in tiers.withIndex()) {
            for (v in tier.boolVars) if (v < numBoolVars && boolOwner[v] == 0) boolOwner[v] = idx + 1
            for (v in tier.intVars) if (v < numIntVars && intOwner[v] == 0) intOwner[v] = idx + 1
        }
    }

    private fun selectorFor(varRef: VarRef): ValueSelector {
        val owner = when (varRef) {
            is VarRef.Bool -> if (varRef.varId < boolOwner.size) boolOwner[varRef.varId] else 0
            is VarRef.IntVar -> if (varRef.varId < intOwner.size) intOwner[varRef.varId] else 0
        }
        return if (owner == 0) fallback else tiers[owner - 1].valueSelector
    }

    override fun values(session: PropagationSession, varRef: VarRef, rng: Random): Sequence<Long> =
        selectorFor(varRef).values(session, varRef, rng)

    override fun onConflict(varRef: VarRef, value: Long) = selectorFor(varRef).onConflict(varRef, value)
    override fun onCommit(varRef: VarRef, value: Long) = selectorFor(varRef).onCommit(varRef, value)

    override fun onRestart() {
        for (tier in tiers) tier.valueSelector.onRestart()
        fallback.onRestart()
    }

    override fun onSolution(snapshot: Sample) {
        for (tier in tiers) tier.valueSelector.onSolution(snapshot)
        fallback.onSolution(snapshot)
    }
}
