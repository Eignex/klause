package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp

@InternalKlauseApi
val Linear.hasLiveLpCoefficients: Boolean get() = !isUnconditional

@InternalKlauseApi
val Linear.estimatedLpRows: Long
    get() = when {
        isEquivalent -> 2L
        isRange -> 2L
        isImplied && op == LinearOp.EQ -> 2L
        else -> 1L
    }
