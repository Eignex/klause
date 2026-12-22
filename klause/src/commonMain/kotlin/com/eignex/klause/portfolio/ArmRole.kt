package com.eignex.klause.portfolio

import com.eignex.klause.solver.ProblemClass

// What an arm covers in a roster. PortfolioRoster seats the best eligible arm of each needed role before it
// fills by rank. Roles decide who is in the roster; ArmFamily decides who runs next.
internal enum class ArmRole(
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

    companion object {
        // In seating order. A role named twice seats its two best arms, and a role no eligible arm covers
        // seats none.
        //
        // An optimization seats its complete arm first: a sequential pool warms arms in order, and local search
        // cannot close a trivial optimum. A satisfaction model seats local search first, whose first solution
        // ends the run. Pure integer rows pay for a second LP emphasis, unless a caller's score leaves the relaxation
        // nothing to bound. Finite optimization models, and finite satisfaction models over 0/1 integers or without a
        // relaxation, get diversity from the branching order.
        fun needed(kind: Kind, facts: ProblemFacts, annotated: Boolean, relaxation: Boolean): List<ArmRole> =
            buildList {
                if (kind == Kind.COP) {
                    add(LearningProof)
                    add(FirstSolution)
                } else {
                    add(FirstSolution)
                    add(LearningProof)
                }
                add(LpBounding)
                if (kind == Kind.COP) {
                    add(NeighbourhoodImprovement)
                    add(ObjectiveCores)
                }
                if (annotated) add(SelectorDiversity)
                if (kind == Kind.COP && facts.linearObjective && !facts.continuousObjective &&
                    (facts.integerLinear || facts.binaryEqualityObjective)
                ) {
                    add(LpBounding)
                }
                if (facts.profile.problemClass == ProblemClass.FiniteCp &&
                    (kind == Kind.COP || facts.binaryIntegers || !relaxation)
                ) {
                    add(SelectorDiversity)
                }
            }
    }
}
