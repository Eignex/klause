package com.eignex.klause.theory.smt

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
object SmtTuning {
    // Bit-vector slice materialization: chunk size for cancellation polling while copying one backing
    // leaf array into an incrementally grown literal buffer, matching `QUOTED_SYMBOL_SCAN_POLL_CADENCE`
    // so wide leaves respond promptly to cancellation without paying per-bit callback overhead.
    internal const val INT_BIT_SLICE_COPY_POLL_CADENCE: Int = 64

    /**
     * Maximum number of cross-terms (`leftTerms * rightTerms`) expanded directly into shared
     * binary products when lowering affine multiplications. Covers up to a binary sum times a
     * binary sum (`2 * 2`) so shifted products such as `(x + 1) * (y + 2)` reuse `x * y` without
     * causing quadratic product blowup on wide sums.
     */
    const val MAX_AFFINE_PRODUCT_EXPANSION_TERMS: Int = 4

    /**
     * Bit-length threshold on exact rational coordinates for emitting an unbranched unconditional
     * lower tangent on a `Real` square `p = x * x`. Beyond 64 bits (for example rational
     * approximations converging toward an irrational root), the component also requests a binary
     * coordinate split so decision budgets advance cleanly rather than expanding rational bit
     * lengths without branching.
     */
    const val MAX_UNCONDITIONAL_REAL_SQUARE_BIT_LENGTH: Int = 64

    /**
     * Maximum nonlinear linear-abstraction refinement rounds emitted during one incremental SMT
     * query before handing off to the snapshot solver (`open-theory` / `nonlinear-integer-theory`
     * / `polynomial-theory`). Measured on combined `QF_UFNIA` / `QF_UFNIRA` / `QF_UFNRA`
     * benchmarks where incremental linearization solves within ~100 refinement rounds while
     * stalling integer nonlinear instances spin past 160 refinements. Exceeding this limit delegates
     * the query to the snapshot pipeline on the remaining solve budget rather than ending the solve.
     *
     * This limit and the two below also end the opening turn of a session on a single-query script, which then
     * pauses and goes on as a worker of the portfolio, so no deduction is lost.
     */
    const val HANDOFF_REFINEMENT_LIMIT: Int = 160

    /**
     * Maximum search decisions spent in an incremental SMT probe of a nonlinear query before handing
     * off to the snapshot solver. Incremental nonlinear wins complete within ~6,000 decisions, while
     * stalling `QF_UFNIA` instances churn 25,000+ decisions without refuting. Exceeding this limit
     * hands off to the snapshot solver rather than terminating the solve.
     */
    const val HANDOFF_DECISION_LIMIT: Long = 10_000L

    /**
     * Maximum logical work units (LP solves, array checks, congruence closure, and search work)
     * spent in an incremental SMT probe of a nonlinear query before handing off to the snapshot
     * solver. Catches low-decision-rate LP/array stalls (~400-1,500 decisions in 10 s on
     * `QF_ANIA` and `QF_AUFNIA`) while letting sub-second incremental wins finish without fallback.
     * Exceeding this limit hands off to the snapshot solver rather than terminating the solve.
     */
    const val HANDOFF_WORK_LIMIT: Long = 50_000_000L

    /**
     * Maximum product of non-zero input bit counts (`nonZero(lhs) * nonZero(rhs)`) for eagerly
     * bit-blasting nonlinear bitvector operations (`bvmul`, `bvudiv`, `bvurem`, `bvsdiv`,
     * `bvsrem`, `bvsmod`, overflow predicates at 4x weight) and variable-distance barrel shifts
     * (`bvshl`, `bvlshr`, `bvashr`, where the product is `activeBits * shiftStages`) during
     * incremental lowering. Covers widths up to 16x16, sparse constant multipliers, and narrow
     * variable shifts eagerly for unit propagation, while deferring quadratic wide circuits and
     * wide variable shifts (64-bit MBA, 256-bit arithmetic) to [IncrementalBitVectorOpComponent].
     * Exceeding this threshold defers bit-blasting to on-demand exact checking without losing
     * soundness or completeness.
     */
    const val EAGER_BV_NONLINEAR_BIT_PRODUCT_LIMIT: Int = 256

    /**
     * Maximum cumulative permanent clauses eagerly bit-blasted for bitvector word operations during
     * incremental lowering in one [SmtTermSession]. Measured across `QF_UFBV` / `QF_AUFBV` /
     * `QF_UFDTBV` benchmarks so typical circuits (150k-170k clauses) stay fully eagerly bit-blasted
     * while large circuits (586k-906k+ clauses and multi-million-clause MBA expressions that would
     * exhaust heap inside `FlatLearnedClauseStore`) stay around ~60 MiB of permanent clause storage.
     * Exceeding this threshold does not terminate the solve or lose deductions: zero-clause wire
     * operations and constant folds continue eagerly, while remaining gate-emitting bitvector word
     * operations route to [IncrementalBitVectorOpComponent] for exact on-demand checking and
     * conflict-funded bit-blasting ([LAZY_BV_BLAST_CLAUSES_PER_CONFLICT]).
     */
    const val EAGER_BV_CLAUSE_BUDGET: Long = 262_144L

    /**
     * Retained non-permanent learned-clause cap passed to [SmtTermSession]'s shared search
     * session. Permanent assertions, Tseitin definitions, unit clauses, and glue clauses remain
     * retained regardless of the cap; exceeding it retires the highest-LBD idle learned clauses at
     * restart boundaries within one reclamation window (`reclamationWork / LEARNED_RETIRE_WORK =
     * 65,536 / 16 = 4,096`), preventing unbounded watch-list growth across hundreds of restarts
     * without losing soundness or completeness.
     */
    const val LEARNED_CLAUSE_LIMIT: Int = 4_096

    /**
     * Luby decision-count base for low-conflict restarts in [SmtTermSession]. When lazy theory
     * leaf checks emit clauses with few CDCL conflicts, conflict-driven EMA restarts rarely fire;
     * matching [LEARNED_CLAUSE_LIMIT] bounds long conflict-free stretches while Luby growth
     * preserves completeness on deep satisfiable plunges.
     */
    const val LOW_CONFLICT_RESTART_DECISIONS: Long = LEARNED_CLAUSE_LIMIT.toLong()

    /**
     * Clause-growth threshold for low-conflict restarts in [SmtTermSession]. Matches
     * [LEARNED_CLAUSE_LIMIT] so a run that accumulates one reclamation window of clauses without
     * enough conflicts to trigger EMA restarts still returns to root to propagate and reclaim.
     */
    const val LOW_CONFLICT_RESTART_CLAUSE_GROWTH: Int = LEARNED_CLAUSE_LIMIT

    /**
     * Maximum permanent literals emitted during a single bit-vector arrangement check in
     * [BitVectorDomainComponent]. Covers roughly two full 256-bit bit-blasted equalities, sixteen
     * 256-bit point-refutation clauses, or hundreds of narrow-word equalities per leaf check while
     * always publishing at least one violation so progress is never blocked; remaining mismatches
     * are reconciled on subsequent checks after propagation.
     */
    const val BV_ARRANGEMENT_CHECK_LITERAL_BUDGET: Long = 8_192L

    /**
     * Number of leaf-model point conflicts on one deferred bitvector operation before
     * [IncrementalBitVectorOpComponent] considers bit-blasting that operation on demand. Lets
     * unused or EUF-refuted wide operations emit zero permanent clauses while promoting genuinely
     * constrained operations once conflict work funds their circuit size.
     */
    const val LAZY_BV_BLAST_THRESHOLD: Int = 8

    /**
     * Deferred bit-blasting clause allowance earned per lazy bitvector leaf conflict. Funds
     * on-demand bit-blasting from search work rather than a fixed session ceiling: 8 conflicts
     * earn 65,536 clauses (immediately funding 32-bit operations), 9 conflicts fund 64-bit
     * operations, and wider operations (such as 256-bit multiplications) remain eligible as soon
     * as accumulated conflict work covers their estimated circuit size. Exceeding the currently
     * earned allowance emits a sound CDCL conflict clause and accrues additional allowance for
     * future promotion rather than permanently withholding bit-level propagation.
     */
    const val LAZY_BV_BLAST_CLAUSES_PER_CONFLICT: Long = 8_192L

    /** Clauses of an `and` or `or` gate. */
    const val BV_AND_CLAUSES: Long = 3L

    /** Clauses of an `xor` gate. */
    const val BV_XOR_CLAUSES: Long = 4L

    /** Clauses of an `ite` gate. */
    const val BV_ITE_CLAUSES: Long = 4L

    /** Clauses per bit of an equality test: an `xor` and an `and` gate. */
    const val BV_EQUALITY_CLAUSES: Long = 7L

    /** Clauses per bit of an order test: an `xor` and an `ite` gate. */
    const val BV_LESS_CLAUSES: Long = 8L

    /** Estimated clauses per bit of a negation. */
    const val BV_NEGATION_CLAUSES: Long = 10L

    /** Clauses of a full adder: two `xor`, two `and` and one `or` gate. */
    const val BV_ADDER_CLAUSES: Long = 17L

    /** Bit pairs of an overflow check per pair of the product, which it forms at twice the width. */
    const val BV_OVERFLOW_PRODUCT_WEIGHT: Long = 4L

    /**
     * Maximum bit-vector width for channeling snapshot distinctness into a finite-domain integer
     * `AllDifferent` (`2^12 = 4,096` domain values). Wider words route to the sorting network or
     * pairwise circuit instead of introducing large finite integer domains.
     */
    const val BV_DISTINCT_ALLDIFF_MAX_WIDTH: Int = 12

    /**
     * Minimum arity for channeling small-width bit-vector distinctness into `AllDifferent` in
     * snapshot lowering, matching `ALL_DIFFERENT_WITNESS_MIN_ARITY`. Below four words, pairwise
     * bit equality keeps small pure-Boolean problems compact without integer channeling columns.
     */
    const val BV_DISTINCT_ALLDIFF_MIN_ARITY: Int = 4

    /**
     * Minimum arity for lowering bit-vector distinctness via Batcher's odd-even mergesort and
     * adjacent neighbor comparisons rather than pairwise equality circuits. At 32 words, odd-even
     * mergesort emits fewer clauses than pairwise equalities (191 comparators vs 496 pairs) and
     * scales as `O(w n log² n)` instead of `Θ(w n²)`. Below this threshold pairwise equalities
     * emit fewer clauses.
     */
    const val BV_DISTINCT_SORT_MIN_ARITY: Int = 32

    /**
     * Rolling gate-deduplication cap for the sorting network used by large-arity bit-vector
     * distinctness, matching the SMT-LIB bit-vector gate cache limit. Exceeding it rotates out the
     * older half of cached gates without affecting soundness or completeness.
     */
    const val BV_DISTINCT_SORT_GATE_CACHE_LIMIT: Int = 65_536
}

@InternalKlauseApi
data class SmtProbeLimits(
    val maxDecisions: Long = Long.MAX_VALUE,
    val workLimit: Long = 0L,
    val maxRefinements: Int = Int.MAX_VALUE,
) {
    // What a check of [session] left of these limits for the next check of the same query.
    fun afterCheck(session: SmtTermSession): SmtProbeLimits = SmtProbeLimits(
        maxDecisions = decisionsLeft(maxDecisions, session.checks.decisions),
        workLimit = workLeft(workLimit, session.checks.work),
        maxRefinements = if (maxRefinements == Int.MAX_VALUE) maxRefinements
        else (maxRefinements - session.checks.settledRefinements).coerceAtLeast(0),
    )

    @InternalKlauseApi
    companion object {
        val None = SmtProbeLimits()

        val Handoff = SmtProbeLimits(
            maxDecisions = SmtTuning.HANDOFF_DECISION_LIMIT,
            workLimit = SmtTuning.HANDOFF_WORK_LIMIT,
            maxRefinements = SmtTuning.HANDOFF_REFINEMENT_LIMIT,
        )
    }
}

internal fun decisionsLeft(limit: Long, used: Long): Long =
    if (limit == Long.MAX_VALUE) limit else (limit - used).coerceAtLeast(0L)

// Zero is no limit, so a limit that is used up leaves one unit.
internal fun workLeft(limit: Long, used: Long): Long = if (limit == 0L) 0L else (limit - used).coerceAtLeast(1L)
