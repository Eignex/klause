package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IntConflictLiteralSelector
import com.eignex.klause.backtrack.selector.IntConflictLiteralValuePolicy
import com.eignex.klause.backtrack.selector.PrimitiveUnassignSelector
import com.eignex.klause.backtrack.selector.SelectorNeeds
import com.eignex.klause.backtrack.selector.ValueSelector
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.backtrack.selector.allowsIntConflictLiteralBranching
import com.eignex.klause.backtrack.selector.asIntConflictLiteralSelector
import com.eignex.klause.backtrack.selector.guidedIntValueOrNull
import com.eignex.klause.backtrack.selector.needsConflictFactors
import com.eignex.klause.backtrack.selector.needsPropagationImplied
import com.eignex.klause.backtrack.selector.primitiveUnassign
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.BranchingConflict
import com.eignex.klause.solver.search.IntBranchChoice
import com.eignex.klause.solver.search.IntConflictLiteralBuffer
import com.eignex.klause.solver.search.IntLiteralOpenPredicate
import com.eignex.klause.solver.search.VarRef
import com.eignex.kumulant.bandit.univariate.MultiArmedBandit
import com.eignex.kumulant.bandit.univariate.UCB1
import kotlin.random.Random

// Restart-level heuristic portfolio: a bandit picks one (variable, value) selector arm at construction and, at each
// restart, rewards the previous arm and picks the next (UCB1: Auer, Cesa-Bianchi and Fischer, "Finite-time Analysis
// of the Multiarmed Bandit Problem", Machine Learning 47, 2002, https://doi.org/10.1023/A:1013689704352).
//
// Both variableSelector and valueSelector must come from the same instance to share state. At restart the variable
// delegate, fired first by the engine, updates the bandit and switches arms; the value delegate only forwards.
// The default reward is 1.0 when the run found a solution, else 0.0.
internal class SelectorPortfolio(
    val arms: List<Arm>,
    private val bandit: MultiArmedBandit<*>,
    private val rewardFn: (RunStats) -> Double = { stats -> if (stats.solutionsFound > 0) 1.0 else 0.0 },
) {
    init {
        require(arms.isNotEmpty()) { "portfolio must have at least one arm" }
        require(bandit.nbrArms == arms.size) {
            "bandit arm count (${bandit.nbrArms}) must equal arms.size (${arms.size})"
        }
    }

    data class Arm(val label: String, val variableSelector: VariableSelector, val valueSelector: ValueSelector)

    data class RunStats(
        val conflicts: Int,
        val solutionsFound: Int,
    )

    private var currentArm: Int = bandit.choose()
    private var conflicts: Int = 0
    private var solutionsFound: Int = 0

    val current: Arm get() = arms[currentArm]

    val variableSelector: VariableSelector = object :
        VariableSelector,
        SelectorNeeds,
        PrimitiveUnassignSelector,
        IntConflictLiteralSelector {
        private val trackingArms: Array<VariableSelector> =
            arms.mapNotNull { it.variableSelector.takeIf(VariableSelector::tracksUnassign) }.toTypedArray()
        private val trackingPrimitives: Array<PrimitiveUnassignSelector> =
            Array(trackingArms.size) { trackingArms[it].primitiveUnassign() }

        private val literalArms: Array<IntConflictLiteralSelector?> =
            Array(arms.size) { arms[it].variableSelector.asIntConflictLiteralSelector() }

        override val supportsIntConflictLiterals: Boolean
            get() = literalArms[currentArm]?.supportsIntConflictLiterals == true

        override val needsConflictFactors: Boolean = arms.any { it.variableSelector.needsConflictFactors() }
        override val needsPropagationImplied: Boolean = arms.any { it.variableSelector.needsPropagationImplied() }
        override val tracksUnassign: Boolean = trackingArms.isNotEmpty()

        // The portfolio drives arm switching across a single search; not reused across solves.
        override fun fresh() = this

        override fun onSessionCreated(session: PropagationSession) {
            for (arm in arms) arm.variableSelector.onSessionCreated(session)
        }

        override fun onSessionAttached(session: PropagationSession) {
            for (lit in literalArms) lit?.onSessionAttached(session)
        }

        override fun pick(session: PropagationSession, rng: Random) = current.variableSelector.pick(session, rng)

        override fun pickBranch(
            session: PropagationSession,
            rng: Random,
            allowIntLiterals: Boolean,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): IntBranchChoice? {
            val litSelector = literalArms[currentArm]
            return if (litSelector != null) {
                litSelector.pickBranch(session, rng, allowIntLiterals, out, openPredicate)
            } else {
                current.variableSelector.pick(session, rng)?.let(out::setVariable)
            }
        }

        override fun pickOpenIntLiteralForVar(
            session: PropagationSession,
            varId: Int,
            out: IntBranchChoice,
            openPredicate: IntLiteralOpenPredicate,
        ): Boolean = literalArms[currentArm]?.pickOpenIntLiteralForVar(session, varId, out, openPredicate) == true

        override fun onConflict(varRef: VarRef) {
            conflicts++
            current.variableSelector.onConflict(varRef)
        }
        override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
            conflicts++
            current.variableSelector.onConflict(varRef, conflict)
        }
        override fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
            conflicts++
            current.variableSelector.onConflict(varRef, unsat)
        }
        override fun onConflictWithLiterals(
            varRef: VarRef?,
            conflict: BranchingConflict,
            unsat: PropagationResult.Unsat?,
            intLiterals: IntConflictLiteralBuffer?,
        ) {
            conflicts++
            val litSelector = literalArms[currentArm]
            when {
                litSelector != null -> litSelector.onConflictWithLiterals(varRef, conflict, unsat, intLiterals)
                varRef != null && unsat != null -> current.variableSelector.onConflict(varRef, unsat)
                else -> current.variableSelector.onConflict(varRef, conflict)
            }
        }
        override fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
            literalArms[currentArm]?.onCommitIntLiteral(varId, isEq, threshold, preferFirst)
        }
        override fun onCommit(varRef: VarRef) = current.variableSelector.onCommit(varRef)
        override fun onPropagation(implied: PropagationResult.Implied) = current.variableSelector.onPropagation(implied)
        override fun onSolution(snapshot: Sample) {
            solutionsFound++
            current.variableSelector.onSolution(snapshot)
        }
        override fun onRestart() {
            updateAndSwitch()
            current.variableSelector.onRestart()
        }
        override fun onUnassign(varRef: VarRef) {
            for (selector in trackingArms) selector.onUnassign(varRef)
        }
        override fun onUnassignBool(varId: Int) {
            for (primitive in trackingPrimitives) primitive.onUnassignBool(varId)
        }
        override fun onUnassignInt(varId: Int) {
            for (primitive in trackingPrimitives) primitive.onUnassignInt(varId)
        }
    }

    val valueSelector: ValueSelector = object : ValueSelector, IntConflictLiteralValuePolicy {
        override fun allowsIntConflictLiteralBranching(): Boolean =
            current.valueSelector.allowsIntConflictLiteralBranching()
        override fun guidedIntValue(varId: Int): Long? = current.valueSelector.guidedIntValueOrNull(varId)
        override fun fresh() = this
        override fun values(session: PropagationSession, varRef: VarRef, rng: Random) =
            current.valueSelector.values(session, varRef, rng)
        override fun onConflict(varRef: VarRef, value: Long) = current.valueSelector.onConflict(varRef, value)
        override fun onCommit(varRef: VarRef, value: Long) = current.valueSelector.onCommit(varRef, value)
        override fun onSolution(snapshot: Sample) = current.valueSelector.onSolution(snapshot)
        override fun onRestart() {
            // The variable-heuristic delegate, fired first, already switched arms.
            current.valueSelector.onRestart()
        }
    }

    private fun updateAndSwitch() {
        val reward = rewardFn(RunStats(conflicts, solutionsFound))
        bandit.update(currentArm, reward)
        currentArm = bandit.choose()
        conflicts = 0
        solutionsFound = 0
    }

    companion object {
        // exploration is UCB1's alpha.
        fun ucb1(arms: List<Arm>, exploration: Double = 1.0): SelectorPortfolio = SelectorPortfolio(
            arms = arms,
            bandit = MultiArmedBandit(nbrArms = arms.size, policy = UCB1(alpha = exploration)),
        )
    }
}
