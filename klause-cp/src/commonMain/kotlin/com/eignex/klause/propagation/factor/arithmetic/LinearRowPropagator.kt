package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.arithmetic.internals.explainLinearBound
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf

// `Σ coeffs(i)·vars(i) ⟨op⟩ bound`, in `Long` constants when propagation cannot overflow on them and exact ones
// otherwise.
@InternalKlauseApi
class LinearRowBody private constructor(
    val vars: IntArray,
    val op: LinearOp,
    val compactCoeffs: LongArray?,
    val compactBound: Long,
    val wideCoeffs: Array<BigInt>?,
    val wideBound: BigInt?,
) {
    constructor(coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long) :
        this(vars, op, coeffs, bound, null, null)

    constructor(coeffs: Array<BigInt>, vars: IntArray, op: LinearOp, bound: BigInt) :
        this(vars, op, null, 0L, coeffs, bound)
}

@InternalKlauseApi
abstract class LinearRowPropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    body: LinearRowBody,
) : Propagator {
    val vars: IntArray = body.vars
    val op: LinearOp = body.op
    protected val compactCoeffs: LongArray? = body.compactCoeffs
    protected val compactBound: Long = body.compactBound
    val wideCoeffsOrNull: Array<BigInt>? = body.wideCoeffs
    protected val wideBound: BigInt? = body.wideBound

    val isWide: Boolean get() = compactCoeffs == null

    val coeffs: LongArray get() = checkNotNull(compactCoeffs) { "wide linear propagator has no Long coeffs" }

    val bound: Long
        get() {
            check(!isWide) { "wide linear propagator has no Long bound" }
            return compactBound
        }

    val exactBound: BigInt get() = wideBound ?: bigIntOf(compactBound)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainLinearBound(state, coeffs, vars, payload, atTrail, atLevel)
}
