package com.eignex.klause.factor

import com.eignex.klause.ir.Factor

/** Reification contract `auxBoolVar ↔ (body predicate)`. */
interface ReifiedFactor : Factor {

    /** The reifying Boolean variable, true iff the body predicate holds. */
    val auxBoolVar: Int
}
