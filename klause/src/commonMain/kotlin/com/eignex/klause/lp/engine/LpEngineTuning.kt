package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.shl

// Every tuning constant of the LP engine that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `FloatLpMargins.kt`.

// Simplex control: the loop steps between two cancellation polls, and the restarts one solve may take; exceeding
// restarts stops the float simplex with LpFloatTermination.NUMERICAL.
internal const val SIMPLEX_CANCEL_POLL: Int = 32
internal const val MAX_SIMPLEX_RESTARTS: Int = 4

// Updates folded into the basis before it is rebuilt; bounds fill and rounding drift.
internal const val DEFAULT_REFACTOR_UPDATE_LIMIT: Int = 64

// Primal phases: BLAND_STALL_BASE activates Bland anti-cycling pivot order on stalls; refresh intervals clear
// carried basic values or duals and recompute from basis factors.
internal const val BLAND_STALL_BASE: Int = 50
internal const val PRIMAL_VALUE_REFRESH_INTERVAL: Int = 8
internal const val PRIMAL_DUAL_REFRESH_INTERVAL: Int = 8

// Dual phase: stall threshold triggers cost perturbation (relieved on non-degenerate steps); THEORY_SAMPLE_LIMIT
// caps zero-objective entering candidates probed for minimum bound support.
internal const val DUAL_STALL_THRESHOLD: Int = 48
internal const val DUAL_STALL_RELIEF: Int = 4
internal const val THEORY_SAMPLE_LIMIT: Int = 8

// Dual pricing. A Devex weight below the first fraction of the computed pivotal-row norm is corrected. The
// steepest-edge constants decide when dense weight solves switch the pricing to Devex. Models with fewer rows than
// MIN_INDEXED_LEAVING_ROWS use a dense scan instead of the indexed leaving heap.
internal const val DEVEX_WEIGHT_THRESHOLD: Double = 0.25
internal const val DSE_MIN_ADAPTIVE_ROWS: Int = 32
internal const val DSE_MAX_DENSITY: Double = 0.08
internal const val DSE_DENSE_SWITCH_COUNT: Int = 6
internal const val MIN_INDEXED_LEAVING_ROWS: Int = 64

// Artificial bounds of the dual phase: clamp initial box to [FLOOR, CEILING] and multiply seated bounds by
// ARTIFICIAL_BOUND_WIDENING on each widening pass.
internal const val ARTIFICIAL_BOUND_FACTOR: Double = 1e3
internal const val ARTIFICIAL_BOUND_FLOOR: Double = 1e6
internal const val ARTIFICIAL_BOUND_CEILING: Double = 1e9
internal const val ARTIFICIAL_BOUND_WIDENING: Double = 1e3

// Widening rounds before the basis goes to the primal: past 1e15 a seat swamps double precision.
internal const val MAX_ARTIFICIAL_WIDENINGS: Int = 2

// Maximum cost-perturbation rounds installed during one dual solve; further requests keep current perturbed costs.
internal const val PERTURBATION_MAX_ROUNDS: Int = 3

// Upper bound on equilibration scaling passes validated by LpScalingOptions and reserved in scaling work.
internal const val MAX_EQUILIBRATION_PASSES: Int = 8

// Certification of a float optimum: the share of the remaining budget the exact duals may take, and the pivots
// of the cleanup solve that follows when they do not settle it; exceeding either falls through to certifyLpResult.
internal const val EXACT_DUAL_BUDGET_FRACTION: Double = 0.5
internal const val CLEANUP_PIVOTS: Int = 100

// Exact duals. Reconstruction first tries at this precision and then at each quarter more; the margin keeps the
// precision estimate below the bits the residual actually vouches for.
internal const val EXACT_DUAL_FIRST_ATTEMPT_BITS: Int = 128
internal const val EXACT_DUAL_PRECISION_MARGIN: Int = 40

// A refinement whose precision gains fewer bits than this over this many steps aborts exactBasisDuals with STALLED
// and falls through to cleanup and exact certification.
internal const val EXACT_DUAL_MIN_GAIN_BITS: Int = 4
internal const val EXACT_DUAL_STALL_STEPS: Int = 3

// Rational reconstruction. Denominators above the first are not plausibly what a float was rounded from: well above
// the small determinants of a sparse simplex basis, far below where the common denominator would overflow. Exceeding
// returns null and callers fall back to exact reconstruction, refinement, basis verification, or continuation.
internal const val RECONSTRUCTION_MAX_DENOMINATOR: Long = 1L shl 40

// Convergent denominators grow at least as fast as the Fibonacci numbers, which pass 2⁴⁰ by the sixtieth; exceeding
// returns null and triggers the same fallback.
internal const val RECONSTRUCTION_MAX_TERMS: Int = 64

// Smallest denominator bound a reconstruction round is given.
internal val RECONSTRUCTION_FLOOR: BigInt = BIG_ONE shl 24

// Maximum projected matrix cells admitted by open-pivot dual reconstruction; larger blocks return null and fall
// back to rational vector reconstruction.
internal const val OPEN_PIVOT_MAX_CELLS: Int = 16384

// Allocation allowance per unit of funded certification work when the caller passes only a work limit: matches the
// meter's per-entry and per-coordinate accounting so allocation scales with funded work rather than clipping first.
// Exceeding it declines certification with ALLOCATION and leaves the LP result unknown.
internal const val RECONSTRUCTION_BYTES_PER_WORK: Long = 64L

// Exact points reconstructed from a float primal, and their repair; exceeding declines with CANDIDATE and falls
// through to refinement, exact basis verification, and exact continuation.
internal const val MAX_POINT_DENOMINATOR: Long = 1L shl 40
internal const val MAX_POINT_REPAIRS: Int = 4
internal const val MAX_POINT_REPAIR_CANDIDATES: Int = 32

// Row count above which requested sparse exact-point recovery runs before exact basis factorization in refinement.
// Below it, direct basis verification is cheap enough that scanning for a point first adds overhead; exceeding it
// only changes certification order and falls back to refinement when point recovery declines.
internal const val SPARSE_POINT_RECOVERY_MIN_ROWS: Int = 128

// Integer dual bounds: the power of two that scales the multipliers. The default is fine enough to keep rounding
// loss negligible; `chooseScale` caps it. If rounding fails or 128-bit arithmetic overflows, callers fall back to
// exact rational Lagrangian bounds or refinement.
internal const val DEFAULT_DUAL_SCALE_BITS: Int = 40

// Must satisfy `Int128.ceilDivPow2`'s 0..62 and `1L shl k`.
internal const val MAX_DUAL_SCALE_BITS: Int = 40

// Exact folds one Farkas ray may take before its check; exceeding returns null and falls back to an uncited
// refutation ray or parent route.
internal const val MAX_EXACT_FARKAS_FOLDS: Int = 8

// Global equality rows inspected on the continuous objective column for integral rounding; rows past this cap are
// skipped (FloatEvidence) or abort the check (MixedDualBound), losing integral objective rounding.
internal const val MAX_INTEGRAL_OBJECTIVE_ROWS: Int = 8

// Mixed dual-bound deduction meter and repair caps: exceeding work, allocation, or scalar bits aborts mixed dual
// deduction with LpProjectionStop; exceeding repair attempts returns null from endpoint repair.
internal const val MIXED_CERTIFICATE_MAX_WORK: Long = 250_000L
internal const val MIXED_CERTIFICATE_MAX_ALLOCATION: Long = 16L * 1024L * 1024L
internal const val MIXED_CERTIFICATE_MAX_SCALAR_BITS: Int = 128
internal const val MIXED_ENDPOINT_MAX_REPAIRS: Int = 8

// Largest candidate divisors evaluated per tableau row for optional GMI/MIR cut generation; smaller divisors are
// skipped.
internal const val MAX_TABLEAU_CUT_DIVISORS: Int = 32

// Pivots run per checkpoint quantum in exact optimization; yields to checkpoint() and resumes up to pivotLimit.
internal const val EXACT_OPTIMIZATION_PIVOT_QUANTUM: Int = 20

// Retained state and component decomposition: exceeding MAX_EXACT_STATE_KEY_VALUES skips LpCounterResults caching
// (and throws RESUME_KEY in LpExactContinuation when a prior continuation was cached without exactState); values
// outside COMPACT_AUTHORITY_SCALAR_RADIUS allocate fresh scalars; exceeding cache bytes skips caching and recomputes
// on miss; excess unadmitted blocks are packed into block-diagonal groups.
internal const val MAX_EXACT_STATE_KEY_VALUES: Long = 4096L
internal const val COMPACT_AUTHORITY_SCALAR_RADIUS: Int = 8
internal const val MAX_COMPONENT_DEDUCTION_CACHE_BYTES: Long = 8L * 1024L * 1024L
internal const val MAX_UNADMITTED_COMPONENT_OWNERS: Int = 128
