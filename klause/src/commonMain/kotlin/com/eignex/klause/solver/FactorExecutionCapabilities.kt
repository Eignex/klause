package com.eignex.klause.solver

import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.difference.DifferenceSystem

/** Deductive participation declared by a selected propagation projection. */
enum class PropagationCapability {
    /** No finite deduction implementation is available. */
    UNSUPPORTED,

    /** Deduction is deliberately absent; another source check must enforce the factor. */
    INERT,

    /** Deductions preserve every source solution. */
    SOUND_FILTERING,

    /** Deductions filter finite interval bounds. */
    BOUNDS_FILTERING,

    /** Deductions can remove interior finite-domain values. */
    DOMAIN_FILTERING,
}

/** Authority of an assignment check supplied by a projection. */
enum class AssignmentCheckCapability {
    /** No assignment check is supplied by this role. */
    UNSUPPORTED,

    /** The role checks the exact source relation at a pinned assignment. */
    EXACT,

    /** A separate exact source completion must certify the assignment. */
    SOURCE_CERTIFICATION,

    /** Other installed source rows enforce this redundant role. */
    REDUNDANT,
}

/** Local-search participation declared by a selected scoring projection. */
enum class ScoringCapability {
    /** No scoring implementation is available. */
    UNSUPPORTED,

    /** This role contributes no score and requires another source check. */
    INERT,

    /** Scores and move deltas agree on discrete violation degree. */
    GRADED,

    /** Scores guide search but require exact source certification. */
    HEURISTIC,
}

/** Linear relaxation authority declared by a selected provider. */
enum class RelaxationCapability {
    /** This role emits no relaxation rows. */
    NONE,

    /** Emitted rows contain every source solution under their stated premises. */
    SOUND,
}

/** Selected factor roles; enforcement still requires the prepared component's complete checks. */
@ConsistentCopyVisibility
data class FactorExecutionCapabilities internal constructor(
    /** Finite deduction participation. */
    val propagation: PropagationCapability,
    /** Authority of the propagation projection's complete-point check. */
    val propagationCheck: AssignmentCheckCapability,
    /** Authority of the scoring projection's complete-point check. */
    val assignmentCheck: AssignmentCheckCapability,
    /** Local-search participation, independent of witness authority. */
    val scoring: ScoringCapability,
    /** Outer linear relaxation participation, never enforcement. */
    val relaxation: RelaxationCapability,
    /** Explanation for a deliberately inert role. */
    val inertReason: String? = null,
)

private val finiteFiltering = FactorExecutionCapabilities(
    PropagationCapability.SOUND_FILTERING,
    AssignmentCheckCapability.EXACT,
    AssignmentCheckCapability.EXACT,
    ScoringCapability.GRADED,
    RelaxationCapability.NONE,
)
private val finiteBounds = finiteFiltering.copy(propagation = PropagationCapability.BOUNDS_FILTERING)
private val finiteDomains = finiteFiltering.copy(propagation = PropagationCapability.DOMAIN_FILTERING)
private val realArithmetic = FactorExecutionCapabilities(
    PropagationCapability.INERT,
    AssignmentCheckCapability.SOURCE_CERTIFICATION,
    AssignmentCheckCapability.SOURCE_CERTIFICATION,
    ScoringCapability.HEURISTIC,
    RelaxationCapability.SOUND,
    "Continuous arithmetic is enforced by exact source certification, outside finite CP.",
)

private val domainRelaxation = finiteDomains.copy(relaxation = RelaxationCapability.SOUND)
private val boundRelaxation = finiteBounds.copy(relaxation = RelaxationCapability.SOUND)
private val filteringRelaxation = finiteFiltering.copy(relaxation = RelaxationCapability.SOUND)
private val objectiveOverlay = finiteFiltering.copy(
    propagation = PropagationCapability.INERT,
    propagationCheck = AssignmentCheckCapability.UNSUPPORTED,
    assignmentCheck = AssignmentCheckCapability.SOURCE_CERTIFICATION,
    scoring = ScoringCapability.HEURISTIC,
    inertReason = "Objective cuts are enforced by the search objective, outside factor propagation.",
)
private val redundantRows = finiteFiltering.copy(
    assignmentCheck = AssignmentCheckCapability.REDUNDANT,
    scoring = ScoringCapability.INERT,
    inertReason = "Posted with the source rows that enforce the same assignments in local search.",
)
private val symmetryRestriction = redundantRows.copy(
    inertReason = "Symmetry restrictions select CP representatives without restricting source witnesses.",
)

// Filtering describes the implemented kind of deductions, not a promise of consistency at every size.
// SOUND declares a relaxation family; its engine still applies domain, resource and feature gates.
internal fun Factor.builtInExecutionCapabilities(): FactorExecutionCapabilities? {
    if (this is Clause || this is Cardinality || this is PseudoBoolean ||
        this is ReifiedCardinality || this is ReifiedPseudoBoolean
    ) return filteringRelaxation
    return generalExecutionCapabilities()
}

private fun Factor.generalExecutionCapabilities(): FactorExecutionCapabilities? = when (this) {
    is Table -> if (hi == null) domainRelaxation else finiteDomains
    is RootedTree -> domainRelaxation
    is Element -> if (isReal) {
        realArithmetic.copy(propagation = PropagationCapability.BOUNDS_FILTERING, inertReason = null)
    } else domainRelaxation
    is Mdd, is Regular, is GlobalCardinality, is NValue, is SymmetricAllDifferent -> domainRelaxation
    is AllDifferent -> when {
        isAffine -> if (variables.reals.isEmpty()) finiteFiltering else
            realArithmetic.copy(relaxation = RelaxationCapability.NONE)
        boundsConsistent && presents.isEmpty() && exceptSet.isEmpty() -> boundRelaxation
        else -> domainRelaxation
    }
    is Abs -> when {
        isReal -> realArithmetic
        isAffine -> boundRelaxation
        else -> domainRelaxation
    }
    is DivMod -> if (isWide) finiteBounds else finiteDomains
    is Inverse, is ValuePrecede -> finiteDomains
    is Power -> if (base is Power.Coordinate.Integer) finiteDomains else
        realArithmetic.copy(relaxation = if (exponent <= 1) RelaxationCapability.SOUND else RelaxationCapability.NONE)
    is ArrayMinMax -> if (isReal) {
        if (leafEnforced) realArithmetic.copy(scoring = ScoringCapability.INERT)
        else realArithmetic.copy(propagation = PropagationCapability.UNSUPPORTED, inertReason = null)
    } else boundRelaxation
    is Product -> when (kind) {
        Product.Kind.INTEGER -> boundRelaxation
        Product.Kind.MIXED -> realArithmetic
        Product.Kind.REAL -> if (finiteChoices?.hasGuards == true || finiteChoices?.size == 1) realArithmetic else
            realArithmetic.copy(relaxation = RelaxationCapability.NONE)
    }
    is Increasing, is ReifiedLinear -> boundRelaxation
    is ExactLinear, is ExactLinearInterval -> if (variables.reals.isNotEmpty()) realArithmetic else boundRelaxation
    is LinearIndicator, is LinearIntervalIndicator ->
        if (variables.reals.isNotEmpty()) realArithmetic else filteringRelaxation
    is Linear -> when {
        hasRealStorage || realVars.isNotEmpty() -> realArithmetic
        isImplied || boolLits.isNotEmpty() -> filteringRelaxation
        else -> boundRelaxation
    }
    is Circuit, is Cumulative, is Diffn -> filteringRelaxation
    is ComparisonClause, is Xor, is LexLess, is Sort, is AllDifferentTuples -> finiteFiltering
    is ReifiedRealLinear, is RealLinearInterval -> realArithmetic
    is RealFiniteDomain -> if (size == 0) realArithmetic.copy(
        propagation = PropagationCapability.SOUND_FILTERING,
        propagationCheck = AssignmentCheckCapability.EXACT,
        scoring = ScoringCapability.INERT, relaxation = RelaxationCapability.NONE,
        inertReason = "Empty real membership is enforced by finite propagation and exact source certification.",
    ) else realArithmetic.copy(scoring = ScoringCapability.INERT, relaxation = RelaxationCapability.NONE)
    is ObjectiveBoundFactor -> objectiveOverlay
    is GaussianXor, is DifferenceSystem -> redundantRows
    is SymmetryHandling -> symmetryRestriction
    else -> null
}

internal fun Factor.defaultExecutionCapabilities(): FactorExecutionCapabilities = builtInExecutionCapabilities()
    ?: FactorExecutionCapabilities(
        propagation = if (this is Propagator) {
            PropagationCapability.SOUND_FILTERING
        } else {
            PropagationCapability.UNSUPPORTED
        },
        propagationCheck = AssignmentCheckCapability.UNSUPPORTED,
        assignmentCheck = if (this is Invariant) {
            AssignmentCheckCapability.EXACT
        } else {
            AssignmentCheckCapability.UNSUPPORTED
        },
        scoring = when (this) {
            is Invariant -> ScoringCapability.GRADED
            is Propagator -> ScoringCapability.INERT
            else -> ScoringCapability.UNSUPPORTED
        },
        relaxation = if (impliedLinearRows.isNotEmpty()) RelaxationCapability.SOUND else RelaxationCapability.NONE,
        inertReason = if (this is Propagator && this !is Invariant) "Custom propagation-only factor." else null,
    )

internal fun Factor.executionCapabilities(
    providers: FactorProjectionProviders = FactorProjectionProviders.Default,
): FactorExecutionCapabilities = providers.capabilities(this)
