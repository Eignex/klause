package com.eignex.klause.factor.arithmetic

internal class ImpliedLinearPropagator(
    val activatorLit: Int,
    boolVars: IntArray,
    intVars: IntArray,
    body: LinearRowBody,
) : IndicatedLinearPropagator(activatorLit, equivalent = false, boolVars, intVars, body)
