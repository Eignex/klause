package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.stats.ProblemClass

// What an arm covers in a roster. PortfolioRoster seats the best eligible arm of each needed role before it
// fills by rank. Roles decide who is in the roster; ArmFamily decides who runs next.
@InternalKlauseApi
enum class ArmRole(
    val label: String,
) {
    FirstSolution("first-solution"),

    // Complete search whose learned clauses carry the proof.
    LearningProof("learning-proof"),

    // Complete search bounded by the LP relaxation.
    LpBounding("lp-bounding"),

    // Raises the objective floor from unsatisfiable cores.
    ObjectiveCores("objective-cores"),

    // Complete search under a different variable or value order.
    SelectorDiversity("selector-diversity"),

    NeighbourhoodImprovement("neighbourhood-improvement"),
    ;

    @InternalKlauseApi
    companion object {
        // In seating order. A role named twice seats its two best arms, and a role no eligible arm covers
        // seats none.
        //
        // An optimization seats its complete proof and LP bounding arms before local search so easy optima close
        // without waiting on heuristic walks, and so the relaxation can publish a root point and dual bound before
        // local search starts. Model-provided search annotations, second LP emphases, objective cores and finite
        // selector diversity precede neighbourhood improvement, which only acts around an incumbent. A satisfaction
        // model seats local search first, whose first solution ends the run. Pure integer rows (without a continuous
        // objective) and mixed-integer linear models pay for a second LP emphasis only across multiple cores, where
        // parallel LP workers share the tree rather than alternating slices with separate LP state on one core, and
        // only when a linear objective gives the relaxation something to bound. Finite optimization models, and finite
        // satisfaction models over 0/1 integers or without a relaxation, get diversity from the branching order.
        fun needed(
            kind: Kind,
            facts: ProblemFacts,
            annotated: Boolean,
            relaxation: Boolean,
            cores: Int,
        ): List<ArmRole> = buildList {
            val clausalCop = kind == Kind.COP && facts.profile.problemClass == ProblemClass.Sat
            val linearMip = kind == Kind.COP && relaxation &&
                facts.profile.problemClass != ProblemClass.Sat &&
                (facts.integerLinear || facts.mixedIntegerLinear || facts.pseudoBooleanLinear)
            if (kind == Kind.COP) {
                when {
                    clausalCop -> {
                        add(ObjectiveCores)
                        add(LearningProof)
                        add(FirstSolution)
                    }
                    linearMip -> {
                        add(LpBounding)
                        add(LearningProof)
                        add(FirstSolution)
                    }
                    else -> {
                        add(LearningProof)
                        add(LpBounding)
                        add(FirstSolution)
                    }
                }
            } else {
                add(FirstSolution)
                add(LearningProof)
                add(LpBounding)
            }
            if (annotated) add(SelectorDiversity)
            if (needsSecondLp(kind, facts, cores)) add(LpBounding)
            if (kind == Kind.COP && !clausalCop) add(ObjectiveCores)
            if (facts.profile.problemClass == ProblemClass.FiniteCp &&
                !(facts.integerLinear && relaxation) &&
                (kind == Kind.COP || facts.binaryIntegers || !relaxation)
            ) {
                add(SelectorDiversity)
            }
            if (kind == Kind.COP) add(NeighbourhoodImprovement)
        }

        private fun needsSecondLp(kind: Kind, facts: ProblemFacts, cores: Int): Boolean {
            if (cores <= 1 || kind != Kind.COP || !facts.linearObjective) return false
            val integerRows = !facts.continuousObjective && (facts.integerLinear || facts.binaryEqualityObjective)
            return integerRows || facts.mixedIntegerLinear
        }
    }
}
