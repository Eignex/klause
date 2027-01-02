package com.eignex.klause.solver.theory

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Invocation limits and shared strategy controls; limits preserve the original exact source semantics. */
data class TranscendentalTheoryParams(
    /** Cumulative native arithmetic cap across every query and strategy; null leaves it to the caller's budget. */
    val maximumWork: Long? = null,
    /** Conservative rational intermediate bit cap, checked before cross products; null leaves it to caller work. */
    val maximumBits: Int? = null,
    /** Maximum real/integer split depth; null deepens the splits until the caller's budget ends. */
    val maximumDepth: Int? = null,
    /** Dense polynomial relaxation coefficient cap; null leaves it to caller work. */
    val maximumDenseCoefficients: Int? = null,
    /** Polynomial matrix cell ceiling. Minus one uses automatic admission, and null disables both ceilings. */
    val maximumMatrixCells: Long? = PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
    /** Whole-invocation wall-time token. */
    val timeout: ExecutionControl = ExecutionControl.Never,
    /** External cooperative token, forwarding observed native charges once. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Shared backtracking, local-search, ALNS and finite pin controls. */
    val strategy: PolynomialStrategyParams = PolynomialStrategyParams(),
    /** Solve-wide node and heuristic instruction allowance. */
    val nodeBudget: NodeBudget? = null,
    /** Invocation-only rational lower bounds on original real output IDs. */
    val realLower: Map<Int, BigFraction> = emptyMap(),
    /** Invocation-only rational upper bounds on original real output IDs. */
    val realUpper: Map<Int, BigFraction> = emptyMap(),
    /** Real lower bounds whose endpoint is excluded. */
    val strictRealLower: Set<Int> = emptySet(),
    /** Real upper bounds whose endpoint is excluded. */
    val strictRealUpper: Set<Int> = emptySet(),
) {
    init {
        require(maximumWork == null || maximumWork >= 0)
        require((maximumBits == null || maximumBits > 0) && (maximumDepth == null || maximumDepth >= 0))
        require(maximumDenseCoefficients == null || maximumDenseCoefficients > 0)
        require(
            maximumMatrixCells == null || maximumMatrixCells >= 0 ||
                maximumMatrixCells == PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
        )
        require(strictRealLower.all { it in realLower } && strictRealUpper.all { it in realUpper })
    }

    internal val polynomialLimits: PolynomialLimits
        get() = PolynomialLimits(maximumDenseCoefficients, maximumMatrixCells)
}
