package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackRecipeOrigin

@InternalKlauseApi
val BacktrackRecipe.arm: BacktrackArm? get() = origin as? BacktrackArm

@InternalKlauseApi
enum class BacktrackArm(val label: String, val role: ArmRole, val needs: Set<ArmNeed> = emptySet()) :
    BacktrackRecipeOrigin {
    SatOptimized("satOptimized", ArmRole.LearningProof),
    ClausalBalanced("clausal-balanced", ArmRole.LearningProof, setOf(ArmNeed.PureBoolean)),
    ConflictDriven("conflictDriven", ArmRole.LearningProof),
    SupportAware("support-aware", ArmRole.SelectorDiversity, setOf(ArmNeed.ExtensionalSupports)),
    PropagationGuided("propagation-guided", ArmRole.SelectorDiversity, setOf(ArmNeed.ExtensionalSupports)),
    CoreGuided("core-guided", ArmRole.ObjectiveCores, setOf(ArmNeed.BooleanObjective)),
    LpAggressive("lp-aggressive", ArmRole.LpBounding, setOf(ArmNeed.Relaxation(RelaxationTier.AGGRESSIVE))),
    LpDefault("lp-default", ArmRole.LpBounding, setOf(ArmNeed.Relaxation(RelaxationTier.DEFAULT))),
    LpConservative("lp-conservative", ArmRole.LpBounding, setOf(ArmNeed.Relaxation(RelaxationTier.CONSERVATIVE))),
    Free("free", ArmRole.SelectorDiversity),
    DomWdeg("domwdeg", ArmRole.SelectorDiversity),
    FirstFail("first-fail", ArmRole.SelectorDiversity),
    Activity("activity", ArmRole.SelectorDiversity),
    ObjectiveGuided(
        "objective-guided",
        ArmRole.SelectorDiversity,
        setOf(ArmNeed.Objective, ArmNeed.LinearObjective),
    ),
    ;

    val relaxationTier: RelaxationTier?
        get() = when (this) {
            LpAggressive -> RelaxationTier.AGGRESSIVE
            LpDefault -> RelaxationTier.DEFAULT
            LpConservative -> RelaxationTier.CONSERVATIVE
            else -> null
        }
}
