package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.LinearOp

internal val Linear.hasLiveLpCoefficients: Boolean get() = !isUnconditional

internal val Linear.estimatedLpRows: Long
    get() = when {
        isEquivalent -> 2L
        isRange -> 2L
        isImplied && op == LinearOp.EQ -> 2L
        else -> 1L
    }
