package com.eignex.klause.simplex.basis

// Tuning constants for sparse LU factorization and pivot-order reuse in `simplex.basis`.

// Minimum basis dimension eligible for the dense Schur complement switch inside `BasisFactors`.
// Below 32 rows, sparse Markowitz is already fast and preserves symbolic pivot-order reuse.
internal const val DENSE_SCHUR_MIN_BASIS_DIM: Int = 32

// Remaining active-kernel dimension bounds for switching from sparse Markowitz to dense partial-pivoting
// Schur completion. Staying at most 1024 keeps the dense scratch slab bounded at 8 MiB; larger kernels
// remain on sparse Markowitz.
internal const val DENSE_SCHUR_MIN_REMAINING: Int = 16
internal const val DENSE_SCHUR_MAX_REMAINING: Int = 1024

// Active-kernel density above which dense partial-pivoting Schur completion replaces sparse Markowitz.
internal const val DENSE_SCHUR_DENSITY: Double = 0.35

// Minimum basis dimension above which `KotlinBasisSolver` checks how many basis columns changed before
// replaying `retainedOrder`. Below 16 rows, replay is cheap enough to attempt unconditionally.
internal const val REUSED_ORDER_MIN_BASIS_DIM: Int = 16

// Maximum basis column swaps on bases of dimension >= REUSED_ORDER_MIN_BASIS_DIM for which a retained
// symbolic pivot order is replayed. Exceeding skips directly to fresh Markowitz to avoid a wasted
// fallback factorization.
internal const val MAX_REUSED_ORDER_COLUMN_CHANGES: Int = 4

// Minimum loaded column length at which column singletons are peeled in O(nnz) waves instead of one-by-one.
// Prevents quadratic O(L^2) linear scans in `PackedLuIncidence.removeRowFromColumn` when dense columns
// intersect thousands of unit/singleton rows, while preserving LIFO singleton bucket order on sparse bases.
internal const val BATCH_COLUMN_SINGLETON_MIN_COL_LEN: Int = 64

// One directory slot per 64 columns bounds the directory at 1/64 of a dense table while an
// isolated edit needs only 64 slice references.
internal const val BASIS_OVERRIDE_PAGE_SHIFT = 6

// Doubling amortizes growth across single-entry edits and allows one spare slot per live entry.
// A replacement below that occupancy releases the buffer until its next read.
internal const val BASIS_READ_BUFFER_GROWTH_FACTOR = 2
