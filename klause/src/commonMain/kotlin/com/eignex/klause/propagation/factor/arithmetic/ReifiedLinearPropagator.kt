package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.ir.Lit

internal class ReifiedLinearPropagator(
    val auxBoolVar: Int,
    boolVars: IntArray,
    intVars: IntArray,
    body: LinearRowBody,
) : IndicatedLinearPropagator(Lit.make(auxBoolVar, true), equivalent = true, boolVars, intVars, body)
