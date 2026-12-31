package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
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
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.propagation.factor.table.RealElementPropagator

/** Selects a deductive implementation from immutable source data; null refuses the finite route. */
fun interface PropagationProjectionProvider {
    /** Select during preparation, without allocating mutable propagation state. */
    fun select(factor: Factor): PropagationProjection?
}

/** A declared deductive role coupled to the factory that implements it. */
class PropagationProjection internal constructor(
    /** Sound filtering offered by this implementation. */
    val capability: PropagationCapability,
    /** Authority of this implementation at a fully pinned assignment. */
    val assignmentCheck: AssignmentCheckCapability,
    /** Explanation when deduction is deliberately inert. */
    val inertReason: String?,
    private val factory: (Factor, FactorProjectionPreparation?) -> Propagator,
    internal val builtIn: Boolean,
) {
    init {
        require(capability != PropagationCapability.INERT ||
            (assignmentCheck != AssignmentCheckCapability.EXACT && !inertReason.isNullOrBlank())) {
            "inert deduction requires an enforcing peer or source certification, with an explicit reason"
        }
    }

    /** Build from the supplied engine-view factor; variable ids may differ from the selecting source. */
    constructor(
        capability: PropagationCapability,
        assignmentCheck: AssignmentCheckCapability,
        inertReason: String? = null,
        factory: (Factor) -> Propagator,
    ) : this(capability, assignmentCheck, inertReason, { factor, _ -> factory(factor) }, false)

    @InternalKlauseApi
    fun create(factor: Factor, preparation: FactorProjectionPreparation?): Propagator {
        check(capability != PropagationCapability.UNSUPPORTED) { "unsupported propagation route" }
        return factory(factor, preparation).also {
            check((it === NoPropagator) == (capability == PropagationCapability.INERT)) {
                "propagation capability disagrees with projection"
            }
        }
    }
}

/** Default finite deduction, including compatibility with custom factors implementing [Propagator]. */
object BuiltInPropagationProjectionProvider : PropagationProjectionProvider {
    private val filtering = finite(PropagationCapability.SOUND_FILTERING)
    private val bounds = finite(PropagationCapability.BOUNDS_FILTERING)
    private val domain = finite(PropagationCapability.DOMAIN_FILTERING)
    private val realIndex = PropagationProjection(
        PropagationCapability.BOUNDS_FILTERING, AssignmentCheckCapability.SOURCE_CERTIFICATION, null,
        { view, _ -> RealElementPropagator(view as Element) }, true,
    )
    private val continuous = PropagationProjection(
        PropagationCapability.INERT, AssignmentCheckCapability.SOURCE_CERTIFICATION, CONTINUOUS_ENFORCEMENT,
        { _, _ -> NoPropagator }, true,
    )
    private val objective = PropagationProjection(
        PropagationCapability.INERT, AssignmentCheckCapability.UNSUPPORTED,
        "Objective cuts are enforced by the search objective, outside factor propagation.",
        { _, _ -> NoPropagator }, true,
    )
    private val custom = PropagationProjection(
        PropagationCapability.SOUND_FILTERING, AssignmentCheckCapability.UNSUPPORTED, null,
        { view, _ -> view as Propagator }, true,
    )

    private fun finite(capability: PropagationCapability) = PropagationProjection(
        capability, AssignmentCheckCapability.EXACT, null,
        { view, preparation -> view.buildPropagatorProjection(preparation) }, true,
    )

    override fun select(factor: Factor): PropagationProjection? = when (factor) {
        is Clause, is Cardinality, is PseudoBoolean, is ReifiedCardinality, is ReifiedPseudoBoolean -> filtering
        is ArrayMinMax -> when {
            !factor.isReal -> bounds
            factor.leafEnforced -> continuous
            else -> null
        }
        is Element -> if (factor.isReal) realIndex else domain
        is AllDifferent -> when {
            factor.isAffine -> if (factor.variables.reals.isEmpty()) filtering else continuous
            factor.boundsConsistent && factor.presents.isEmpty() && factor.exceptSet.isEmpty() -> bounds
            else -> domain
        }
        is Abs -> when {
            factor.isReal -> continuous
            factor.isAffine -> bounds
            else -> domain
        }
        is DivMod -> if (factor.isWide) bounds else domain
        is Power -> if (factor.base is Power.Coordinate.Integer) domain else continuous
        is Product -> if (factor.isInteger) bounds else continuous
        is Linear -> when {
            factor.hasRealStorage || factor.realVars.isNotEmpty() -> continuous
            factor.boolLits.isNotEmpty() || (factor.isImplied && factor.isRange) -> filtering
            else -> bounds
        }
        is RealFiniteDomain -> if (factor.size == 0) filtering else continuous
        is RealFunction -> continuous
        is ObjectiveBoundFactor -> objective
        is Increasing -> bounds
        is Table, is RootedTree, is Mdd, is GlobalCardinality, is NValue,
        is Inverse, is ValuePrecedeChain -> domain
        is Circuit, is Cumulative, is Reified, is BinPacking, is ConflictTable,
        is Diffn, is BoxPacking, is ComparisonClause, is Xor,
        is LexLess, is Sort, is AllDifferentTuples, is GaussianXor, is SymmetryHandling -> filtering
        is Propagator -> custom
        else -> null
    }
}
