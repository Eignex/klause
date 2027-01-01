package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.WideConstants
import com.eignex.util.numbers.BigInt

@InternalKlauseApi
val LinearRow.intVars: IntArray
    get() = (0 until size).filter { Term.isInt(ref(it)) }.map { Term.intVar(ref(it)) }.toIntArray()

@InternalKlauseApi
val LinearRow.integerCoeffs: LongArray? get() = (constants as? IntegerConstants)?.coeffs

@InternalKlauseApi
val LinearRow.wideCoefficients: Array<BigInt>
    get() = (constants as WideConstants).coefficients.toTypedArray()

@InternalKlauseApi
val LinearRow.wideBound: BigInt get() = (constants as WideConstants).bound
