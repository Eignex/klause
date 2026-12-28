package com.eignex.klause.solver.pipeline.integer

// Every tuning constant of the nonlinear integer route, in one place so that each can be read against the others.

// Match the complete arm's 3:1 scheduling advantage. The two neighborhoods retire
// together at their shared limit, leaving unused decisions available to the exact tree.
internal const val NEIGHBORHOOD_BUDGET_DIVISOR: Long = 4L
internal const val INTEGER_COMPLETE_SHARE: Double = 1.0 - 1.0 / NEIGHBORHOOD_BUDGET_DIVISOR

// Nonlinear completion of finite leaves: exceeding the pass limit truncates that leaf and deepens by multiplying
// the limit by LEAF_CANDIDATE_GROWTH on the next complete pass.
internal const val INITIAL_LEAF_CANDIDATES: Long = 64L
internal const val LEAF_CANDIDATE_GROWTH: Long = 4L

// Bounds one neighborhood completion, so an undecidable one yields to the next move.
internal const val NONLINEAR_NEIGHBORHOOD_CANDIDATES: Long = 16L

// Bounds one neighborhood traversal, so an undecidable one yields to the next move.
internal const val QUADRATIC_NEIGHBORHOOD_DECISIONS: Long = 1024L

// CAD work granted at a node once a verified fractional real witness is already known (matching the witness probe
// budget); exceeding returns that fractional witness so branch-and-bound splits it instead of stalling in one cell.
internal const val NONLINEAR_NODE_CAD_FRACTIONAL_WORK: Long = 65_536L

// Initial per-node total query work cutoff before falling back to an exact integer or Boolean partition split;
// keeps non-CAD exact LP and Boolean region refutation unperturbed while capping stalled nodes. Exceeding closes
// the node's query and grows the child cutoff so no deduction is lost for good given enough solve work.
internal const val NONLINEAR_NODE_CAD_INITIAL_WORK: Long = 262_144L

// Initial per-node CAD projection-polynomial cutoff before falling back to an exact partition split; trips early
// when high-degree exact CAD projection churns without interrupting zero- or low-projection LP/region refutations.
// Exceeding closes the node's query and grows the child allowance so no CAD deduction is lost for good.
internal const val NONLINEAR_NODE_CAD_INITIAL_PROJECTIONS: Long = 64L

// Bit shift for gentle cutoff growth (`budget + (budget ushr shift)`, i.e. 1.25x) on children created by a
// simplifying finite-domain or Boolean cutoff split; prevents exponential blowup across shallow finite/Boolean splits
// while remaining unboundedly increasing with depth so no deduction is lost for good.
internal const val NONLINEAR_NODE_CAD_FINITE_GROWTH_SHIFT: Int = 2

// Multiplicative cutoff growth on children created by an open-variable (sign or half-bounded) cutoff split,
// funding deeper CAD progressively from the solve's work while letting easy branches prune cheaply.
internal const val NONLINEAR_NODE_CAD_WORK_GROWTH: Long = 2L

// Maximum integer span (`hi - lo`) for a nonlinear integer variable to be enumerated directly into fixed-value
// children before branching on Boolean disjunctions at a CAD cutoff; covers binary `{0, 1}` and ternary `{-1, 0, 1}`
// template coefficients whose fixing linearizes bilinear products across every child.
internal const val NONLINEAR_NODE_CAD_SMALL_SPAN: Long = 2L
