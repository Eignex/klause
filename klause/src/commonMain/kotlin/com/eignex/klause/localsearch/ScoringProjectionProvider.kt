package com.eignex.klause.localsearch

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.*
import com.eignex.klause.factor.bool.*
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.*
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.*
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.*
import com.eignex.klause.factor.tree.RootedTree
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.CONTINUOUS_ENFORCEMENT
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.propagation.Propagator

/** Selects local-search semantics from immutable factor data; null refuses scoring. */
fun interface ScoringProjectionProvider {
    /** Select during preparation, before a worker owns an assignment or invariant payload. */
    fun select(factor: Factor): ScoringProjection?
}

/** A scoring role coupled to its domain-sensitive implementation factory. */
class ScoringProjection internal constructor(
    /** Scoring participation offered by this implementation. */
    val capability: ScoringCapability,
    /** Authority of the score's zero-violation test; heuristic scores require source certification. */
    val assignmentCheck: AssignmentCheckCapability,
    /** Explanation when scoring is deliberately inert. */
    val inertReason: String?,
    private val factory: (Factor, Array<IntDomain>?) -> Invariant,
    internal val builtIn: Boolean,
) {
    /** Build from the supplied engine-view factor and actual move domains, with private mutable payloads. */
    constructor(
        capability: ScoringCapability,
        assignmentCheck: AssignmentCheckCapability,
        inertReason: String? = null,
        factory: (Factor, Array<IntDomain>?) -> Invariant,
    ) : this(capability, assignmentCheck, inertReason, factory, false)

    init {
        require(capability != ScoringCapability.INERT ||
            (assignmentCheck != AssignmentCheckCapability.EXACT && !inertReason.isNullOrBlank())) {
            "inert scoring requires an enforcing peer or source certification, with an explicit reason"
        }
    }

    internal fun create(factor: Factor, domains: Array<IntDomain>?): Invariant {
        check(capability != ScoringCapability.UNSUPPORTED) { "unsupported local-search route" }
        return factory(factor, domains).also {
            check((it === NoInvariant) == (capability == ScoringCapability.INERT)) {
                "local-search capability disagrees with projection"
            }
        }
    }
}

/** Built-in scoring, retaining exact wide-linear sums over the actual move domains. */
object BuiltInScoringProjectionProvider : ScoringProjectionProvider {
    private val graded = ScoringProjection(
        ScoringCapability.GRADED, AssignmentCheckCapability.EXACT, null,
        { view, domains -> view.buildInvariantProjection(domains) }, true,
    )
    private val heuristic = ScoringProjection(
        ScoringCapability.HEURISTIC, AssignmentCheckCapability.SOURCE_CERTIFICATION, null,
        { view, domains -> view.buildInvariantProjection(domains) }, true,
    )
    private val heuristicUnchecked = ScoringProjection(
        ScoringCapability.HEURISTIC, AssignmentCheckCapability.UNSUPPORTED, null,
        { view, domains -> view.buildInvariantProjection(domains) }, true,
    )
    private val continuous = inert(AssignmentCheckCapability.SOURCE_CERTIFICATION, CONTINUOUS_ENFORCEMENT)
    private val emptyDomain = inert(AssignmentCheckCapability.SOURCE_CERTIFICATION,
        "Empty real membership is enforced by finite propagation and exact source certification.")
    private val redundant = inert(AssignmentCheckCapability.REDUNDANT,
        "Posted with the source rows that enforce the same assignments in local search.")
    private val symmetry = inert(AssignmentCheckCapability.REDUNDANT,
        "Symmetry restrictions select CP representatives without restricting source witnesses.")
    private val propagationOnly = inert(AssignmentCheckCapability.UNSUPPORTED, "Custom propagation-only factor.")
    private val custom = ScoringProjection(
        ScoringCapability.GRADED, AssignmentCheckCapability.EXACT, null,
        { view, _ -> view as Invariant }, true,
    )

    private fun inert(check: AssignmentCheckCapability, reason: String) =
        ScoringProjection(ScoringCapability.INERT, check, reason, { _, _ -> NoInvariant }, true)

    override fun select(factor: Factor): ScoringProjection? = when (factor) {
        is Clause, is Cardinality, is PseudoBoolean, is ReifiedCardinality, is ReifiedPseudoBoolean -> graded
        is ArrayMinMax -> when {
            !factor.isReal -> graded
            factor.leafEnforced -> continuous
            else -> heuristic
        }
        is Element -> if (factor.isReal) heuristic else graded
        is AllDifferent -> if (factor.isAffine && factor.variables.reals.isNotEmpty()) heuristic else graded
        is Abs -> if (factor.isReal) heuristic else graded
        is Linear -> if (factor.hasRealStorage || factor.realVars.isNotEmpty()) heuristic else graded
        is Product -> if (factor.isInteger) graded else heuristic
        is Power -> if (factor.base is Power.Coordinate.Integer) graded else heuristic
        is ObjectiveBoundFactor -> heuristic
        is RealFiniteDomain -> if (factor.size == 0) emptyDomain else continuous
        is RealFunction -> continuous
        is GaussianXor -> redundant
        is SymmetryHandling -> symmetry
        is Mdd -> if (factor.cost < 0 || factor.isDeterministic) graded else heuristicUnchecked
        is Table, is ConflictTable, is RootedTree, is Regular, is SparseRegular, is GlobalCardinality,
        is NValue, is SymmetricAllDifferent, is Inverse, is ValuePrecede, is DivMod, is Increasing,
        is Circuit, is Cumulative, is Reified, is BinPacking, is Diffn,
        is ComparisonClause, is Xor, is LexLess, is Sort, is AllDifferentTuples -> graded
        is Invariant -> custom
        is Propagator -> propagationOnly
        else -> null
    }
}
