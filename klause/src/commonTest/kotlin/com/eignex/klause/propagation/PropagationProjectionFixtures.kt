package com.eignex.klause.propagation

import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.PropagationCapability

// Deduces nothing and leaves the constraint to the check of the original source, for the stated `reason`.
internal fun inertPropagation(reason: String, onOpen: () -> Unit = {}): PropagationProjection = PropagationProjection(
    PropagationCapability.INERT,
    AssignmentCheckCapability.SOURCE_CERTIFICATION,
    reason,
) {
    onOpen()
    NoPropagator
}
