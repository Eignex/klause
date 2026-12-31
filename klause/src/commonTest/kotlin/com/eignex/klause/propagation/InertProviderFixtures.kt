package com.eignex.klause.propagation

import com.eignex.klause.ir.Factor
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.solver.plan.FactorProjectionProviders

// Leaves the factors `selects` holds for to the check of the original source, for the stated `reason`.
internal fun inertProviders(reason: String, selects: (Factor) -> Boolean = { true }): FactorProjectionProviders =
    FactorProjectionProviders(
        propagation = PropagationProjectionProvider { factor ->
            if (selects(factor)) inertPropagation(reason) else BuiltInPropagationProjectionProvider.select(factor)
        },
    )
