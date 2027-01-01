package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the nonlinear real theory, in one place so that each can be read against the others.

// Widest scalar an exact spatial LP admits; wider scalars return Unavailable and fall back to exact CAD.
internal const val MAX_EXACT_SPATIAL_LP_BITS: Int = 4096

// Work of the optional bound discovery that precedes exact completion; exceeding returns empty envelope bounds and
// exact completion proceeds without them.
internal const val INITIAL_POLYNOMIAL_BOUND_WORK: Long = 65_536L

// Witness probe and fast refuters: formulas or runs exceeding any cap skip fast refutation/probing and fall through
// to complete Boolean-region enumeration and Collins CAD.
@InternalKlauseApi
const val MAX_WITNESS_WORK: Long = 65_536L
internal const val MAX_WITNESS_ATOMS: Int = 128
internal const val MAX_WITNESS_TERMS: Int = 2048
internal const val MAX_WITNESS_DEGREE: Int = 8
internal const val MAX_WITNESS_BITS: Int = 4096
internal const val MAX_WITNESS_AXES: Int = 32
internal const val MAX_WITNESS_PROPOSALS: Int = 64
internal const val MAX_WITNESS_PASSES: Int = 4

// Coalesced internal yields and work per QfNraQuery.next() step; exceeding returns null and resumes on next().
internal const val QFNRA_STEP_MAX_PAUSES: Int = 8192
internal const val QFNRA_STEP_MAX_WORK: Long = 32768L

// Single-row active-set guesses tried in convex quadratic optimum and recession shortcuts; later rows fall back to
// exact objective image or continued enumeration.
internal const val QUADRATIC_ACTIVE_ROW_GUESSES: Int = 64

// Learned clauses with LBD at most this are glue clauses retained across reductions, matching SearchLearnedDbParams.
internal const val QFNRA_CDCL_GLUE_LBD: Int = 2

// Retained learned-clause cap passed to the shared SearchLearning database; exceeding evicts the lowest-tier
// non-glue, non-permanent, non-reason clauses at restart boundaries so progress is never blocked.
internal const val QFNRA_CDCL_LEARNED_LIMIT: Int = 2000

// Maximum entries retained in a ProjectionSubresultantCache shared across B&B nodes; once full, existing root
// entries stay cached and further results are computed without inserting.
@InternalKlauseApi
const val MAX_SHARED_SUBRESULTANT_ENTRIES: Int = 16_384

// Cooperative yield interval (in polynomial work units) inside single-cell CAD search; exceeding yields control to
// QfNraQuery.next() and resumes cleanly on the next step without losing search state.
internal const val QFNRA_CELL_SEARCH_YIELD_WORK: Long = 4_096L

// Maximum integer span inside an isolated root interval scanned for an exact integer root before keeping the
// algebraic interval; exceeding retains the exact algebraic representation without loss of soundness.
internal const val QFNRA_ROOT_SNAP_INTEGER_SPAN: Long = 8L

// Maximum integer-gap cell exclusions learned per single-cell CAD region before relaxing that region back to real
// sampling so the caller's branch-and-bound can split unbounded strips without stalling on a single region.
internal const val QFNRA_INTEGER_GAP_CONFLICTS_PER_REGION: Int = 64

// Maximum solved connected-component outcomes cached across Boolean regions within one QfNraQuery. Sized to one
// quarter of MAX_SHARED_SUBRESULTANT_ENTRIES so per-node query caches stay bounded well below the shared cross-node
// subresultant cache while covering the distinct small components enumerated across multi-Boolean QF_NIA regions;
// once full, existing entries stay cached and further components are solved without inserting.
internal const val QFNRA_REGION_COMPONENT_CACHE_LIMIT: Int = MAX_SHARED_SUBRESULTANT_ENTRIES / 4

// Maximum unconditionally unsatisfiable exact theory conflict clauses retained across branch-and-bound nodes, matching
// the per-query CDCL learned clause database limit; once full, existing clauses stay retained and new ones are skipped
// without affecting soundness or completeness.
internal const val MAX_SHARED_THEORY_CLAUSES: Int = QFNRA_CDCL_LEARNED_LIMIT

// Maximum literal count for a theory conflict core promoted to cross-node sharing so compact and medium-sized
// component cores prune across the tree without bloating per-node clause import; wider cores stay local to their
// node's Boolean region search.
internal const val MAX_SHARED_THEORY_CLAUSE_WIDTH: Int = 64

// Initial work allowance for per-region exact FBBT and LP refutation inside QfNraQuery, sized to one quarter of
// INITIAL_POLYNOMIAL_BOUND_WORK so forced-atom envelope pruning cannot starve the first region's exact LP check to
// zero; further region LP work is funded 1:1 from non-LP query work, and exceeding falls through to exact CAD.
internal const val QFNRA_REGION_LP_INITIAL_WORK: Long = INITIAL_POLYNOMIAL_BOUND_WORK / 4
