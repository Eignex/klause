package com.eignex.klause.propagation

import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.PropagationCapability

internal fun inertPropagation(reason: String, onOpen: () -> Unit = {}): PropagationProjection = PropagationProjection(
    PropagationCapability.INERT,
    AssignmentCheckCapability.SOURCE_CERTIFICATION,
    reason,
) {
    onOpen()
    NoPropagator
}
