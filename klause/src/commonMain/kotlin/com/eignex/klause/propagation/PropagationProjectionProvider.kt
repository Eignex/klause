package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.FactorExecutionCapabilities
import com.eignex.klause.solver.PropagationCapability
import com.eignex.klause.solver.defaultExecutionCapabilities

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

    internal fun create(factor: Factor, preparation: FactorProjectionPreparation?): Propagator {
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
    internal fun create(factor: Factor, preparation: FactorProjectionPreparation?): Propagator {
        val capabilities = factor.defaultExecutionCapabilities()
        check(capabilities.propagation != PropagationCapability.UNSUPPORTED) {
            "unsupported propagation route for ${factor::class.simpleName}"
        }
        return factor.buildPropagatorProjection(preparation).also {
            check((it === NoPropagator) == (capabilities.propagation == PropagationCapability.INERT)) {
                "propagation capability disagrees with projection"
            }
        }
    }

    override fun select(factor: Factor): PropagationProjection? = select(factor.defaultExecutionCapabilities())

    internal fun select(capabilities: FactorExecutionCapabilities): PropagationProjection? {
        if (capabilities.propagation == PropagationCapability.UNSUPPORTED) return null
        return PropagationProjection(
            capabilities.propagation, capabilities.propagationCheck, capabilities.inertReason,
            { view, preparation -> view.buildPropagatorProjection(preparation) }, true,
        )
    }
}
