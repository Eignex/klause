package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem

@InternalKlauseApi
interface FiniteFactorEnforcer {
    fun enforcingFiniteFactors(problem: Problem): Set<Int>
}
