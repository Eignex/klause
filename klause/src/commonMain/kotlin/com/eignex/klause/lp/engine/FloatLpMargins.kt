package com.eignex.klause.lp.engine

// Every float margin of the LP engine, in one place so that each can be read against the others. A margin
// below the simplex tolerances trusts the engine further than the engine promises; one above them discards
// evidence the engine did establish.

// Simplex tolerances: what the float simplex calls zero when it prices, tests feasibility and reads a row.
internal const val SIMPLEX_TOLERANCE: Double = 1e-7
internal const val SIMPLEX_FEASIBILITY_TOLERANCE: Double = 1e-7
internal const val THEORY_SUPPORT_TOLERANCE: Double = 1e-7

// Theory pricing samples only pivots large enough to be meaningful at simplex tolerance.
internal const val THEORY_PIVOT_MAGNITUDE_FLOOR: Double = 1e-6

// Pivot acceptance, shared by the primal phases, the dual phase and dual reduced-cost pricing: the error of
// a pivot element relative to its size, and the relative rounding one update leaves on a value.
internal const val PIVOT_RELATIVE_ERROR: Double = 1e-7
internal const val ROUNDING_MARGIN: Double = 1.0e-14

internal const val MIN_CRASH_PIVOT_RATIO: Double = 1e-7

// Smallest steepest-edge weight; an update below it, or not finite, takes this value.
internal const val DSE_MIN_WEIGHT: Double = 1e-4

// Cost perturbation: its base size relative to a cost, its smallest size, and the share of a perturbed
// objective a heal may move.
internal const val PERTURBATION_BASE_SCALE: Double = 1e-5
internal const val PERTURBATION_MIN_FLOOR: Double = 2e-6
internal const val PERTURBATION_MAX_HEAL_RATIO: Double = 1e-3

// Float evidence: the tolerance a numerical deduction is read under. A reduced cost summed from k terms, each a
// double standing in for an exact cost or coefficient, carries at most about `(k + 4)·u·Σ|terms|` error, with
// `u` the unit roundoff.
internal const val FLOAT_EVIDENCE_TOLERANCE: Double = 1e-7

// Duals from a float basis solve carry error relative to the terms they price, beyond the summation's own rounding.
// Purely relative, so a column priced only by tiny terms keeps a tiny margin; capped by the float tolerance itself.
// It is sound only multiplied by a finite range: a column whose step only rows limit gets that range implied first.
internal const val DUAL_NOISE: Double = 1e-12

// Multipliers of a ray with largest magnitude one that count as zero beside the rest.
internal const val RAY_NOISE: Double = 1e-12
internal const val WHOLE_MULTIPLE_TOLERANCE: Double = 1e-9

// Slack below a numerical bound before any integral rounding: float noise of this size is not an objective step.
internal const val INTEGRAL_SLACK: Double = 1e-6
internal const val INTEGRAL_SLACK_RELATIVE: Double = 1e-9

// Duals this far below the largest carry no information a binary64 basis solve can resolve.
internal const val NEGLIGIBLE_DUAL: Double = 1e-15

// Multiplier support. The first is relative to the largest entry; a sparse solve leaves residue near unit
// roundoff times the basis conditioning. The second is relative to the summed magnitude of a column's
// contributions.
internal const val MULTIPLIER_SUPPORT_TOLERANCE: Double = 1e-9
internal const val MULTIPLIER_CANCELLATION_TOLERANCE: Double = 1e-7

// Exact certification. A float carries about sixteen digits; the reconstruction tolerance leaves margin for
// the arithmetic that produced it.
internal const val RECONSTRUCTION_TOLERANCE: Double = 1e-9

// Decides only whether the exact solve is worth trying; the certified value decides the claim.
internal const val BOUND_TARGET_TOLERANCE: Double = 1e-6
internal const val CLEANUP_PRICING_TOLERANCE: Double = 1e-12

// Exact duals: the floor of a basic equation's terms relative to the largest row, below which the row reads against
// the largest instead.
internal const val EXACT_DUAL_TERMS_FLOOR: Double = 5.421010862427522e-20

// Error-free transformations: below this magnitude the error terms of a product may underflow, so it counts as
// rounded.
internal const val ERROR_FREE_PRODUCT_FLOOR: Double = 1e-250

// Tableau cuts. A basic LP value within the first of an integer carries no Gomory cut.
internal const val TABLEAU_FRAC_TOL: Double = 1e-6
internal const val TABLEAU_MIN_VIOLATION: Double = 1e-4
