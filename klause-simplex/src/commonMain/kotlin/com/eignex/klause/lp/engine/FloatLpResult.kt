package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

// Double-precision guides only; the authoritative bound comes from exact certification of `basis`.
@InternalKlauseApi
class FloatLpResult(
    val basis: Basis,
    val objective: Double,
    val duals: DoubleArray,
    // Unshifted, length n.
    val primal: DoubleArray,
    val pivots: Int = 0,
    // Max (nnz factors) / nnz(B) across this solve's factorizations.
    val luMaxFill: Double = 0.0,
    // Max (nnz factors) / m².
    val luMaxDensity: Double = 0.0,
    // Density alone hides whether the dense basis was tiny or large.
    val luMaxDim: Int = 0,
    // 1 for a monolithic solve.
    val blocks: Int = 1,
    val warmStarted: Boolean = false,
    // 0 when the solve continued on kept factors.
    val refactorizations: Int = 0,
    // False for an iterate stopped short: dual feasibility still makes it a valid bound and its coordinates can guide
    // a checked candidate, but no reduced-cost fixing, tableau cut or infeasibility claim rests on it.
    val optimal: Boolean = true,
    val exactState: LpExactState? = null,
)
