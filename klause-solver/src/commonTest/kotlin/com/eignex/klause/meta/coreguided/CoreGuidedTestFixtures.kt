package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake

// Branches in input order from the lowest value.
internal fun inputOrderParams(variableSelector: VariableSelector = InputOrder) = BacktrackParams(
    randomSeed = 0L,
    variableSelector = variableSelector, valueSelector = IndomainMin, pbLearning = false,
)

internal fun repeatedQueryProblem(conditional: Boolean = false) =
    Problem(8, 0, emptyArray(), buildList<Factor> {
        val guard = if (conditional) intArrayOf(Lit.make(0, true), Lit.make(3, true))
        else intArrayOf(Lit.make(0, true))
        for (signs in 0..3) {
            add(Clause(guard + intArrayOf(Lit.make(1, signs and 1 == 0), Lit.make(2, signs and 2 == 0))))
            add(Clause(intArrayOf(Lit.make(3, true), Lit.make(4, true),
                Lit.make(5, signs and 1 == 0), Lit.make(6, signs and 2 == 0))))
        }
        if (conditional) add(Clause(intArrayOf(Lit.make(3, false), Lit.make(0, false))))
    }).bake()
