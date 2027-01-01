package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class ImpliedLinearPropagator(
    val activatorLit: Int,
    boolVars: IntArray,
    intVars: IntArray,
    body: LinearRowBody,
) : IndicatedLinearPropagator(activatorLit, equivalent = false, boolVars, intVars, body)
