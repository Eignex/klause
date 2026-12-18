package com.eignex.klause.presolve

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.linear.AffineMatrixOptions
import com.eignex.klause.presolve.linear.AffineSingletons
import com.eignex.klause.presolve.linear.DependentEqualities
import com.eignex.klause.presolve.linear.LinearSubSumAggregation
import com.eignex.klause.presolve.linear.SingletonInequalityProjection
import com.eignex.klause.presolve.linear.isAffineDefinition
import com.eignex.klause.presolve.structural.ComparisonClauseFold
import com.eignex.klause.presolve.structural.DuplicateColumnMerges
import com.eignex.klause.presolve.structural.DuplicateColumns
import com.eignex.klause.presolve.structural.RedundantConstraints
import com.eignex.klause.presolve.structural.StructuralReduction
import com.eignex.klause.presolve.structural.SubsetDomination
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.util.ExecutionControl

internal const val PROBE_PASS_MAX_CANDIDATES = 2_048
internal const val IMPLICATION_GRAPH_MAX_CANDIDATES = 2_048

internal class MatrixPassResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean = false,
)

// Per-session mutable cursor and incremental cache state shared across rounds on one PresolveMatrix.
internal class MatrixPassState(
    val isFinite: Boolean,
    passes: List<PresolvePass>,
    val finiteBase: BakedProblem? = null,
) {
    val hasStrengthen = PresolvePass.STRENGTHEN_COEFFICIENTS in passes
    val hasDiophantine = PresolvePass.REDUCE_DIOPHANTINE in passes

    val sweepCursor = MatrixChangeCursor()
    val parallelRows = MatrixParallelRows()
    val subsets = SubsetDomination()
    val subsetCursor = MatrixChangeCursor()
    val globalCursor = MatrixChangeCursor()
    val affineCursor = MatrixChangeCursor()
    val aggregateCursor = MatrixChangeCursor()
    val sparsifyCursor = MatrixChangeCursor()
    val dependentCursor = MatrixChangeCursor()
    val singletonCursor = MatrixChangeCursor()
    val dupColumnsCursor = MatrixChangeCursor()
    val dualFixCursor = MatrixChangeCursor()
    val structuralCursor = MatrixChangeCursor()
    val comparisonCursor = MatrixChangeCursor()
    val xorCursor = MatrixChangeCursor()
    val clauseSubsumeCursor = MatrixChangeCursor()
    val amoCursor = MatrixChangeCursor()
    val implicationCursor = MatrixChangeCursor()
    val bveCursor = MatrixChangeCursor()
    val bceCursor = MatrixChangeCursor()
    val probeOpenCursor = MatrixChangeCursor()
    val probeCursor = MatrixChangeCursor()
    val symmetryCursor = MatrixChangeCursor()
    val objSymmetryCursor = MatrixChangeCursor()

    // Non-rebuild sample lifts (finite duplicate-column aggregate splits) composed with matrix rebuilds.
    val finiteReconstructs = ArrayList<(Sample) -> Sample>()

    // Tracked for one-shot SourceDelta extraction when structural/symmetry passes consume clipped declarations.
    var clippedDeclarations = false
    var clippedValueSets: Map<Int, IntDomain> = emptyMap()

    fun hasPendingSweepWork(matrix: PresolveMatrix): Boolean =
        matrix.changeLog.hasPendingSlots(sweepCursor) ||
            matrix.changeLog.hasPendingBoolCols(sweepCursor) ||
            matrix.changeLog.hasPendingIntCols(sweepCursor) ||
            matrix.changeLog.hasPendingRealCols(sweepCursor)

    fun hasAffineWork(matrix: PresolveMatrix?, control: ExecutionControl): Boolean {
        val m = matrix ?: return true
        if (!affineCursor.hasVisitedSlots) return true
        if (m.changeLog.hasPendingIntCols(affineCursor)) return true
        if (!m.changeLog.hasPendingSlots(affineCursor)) return false
        val saved = affineCursor.copy()
        val touched = m.changeLog.drainSlotIds(affineCursor, m.slotCount) { m.isLive(it) }
        control.charge(touched.size.toLong())
        for (slot in touched) {
            if (!m.isLive(slot)) {
                affineCursor.restoreFrom(saved)
                return true
            }
            val row = m.rowOrNull(slot) ?: continue
            if (isAffineDefinition(row)) {
                affineCursor.restoreFrom(saved)
                return true
            }
        }
        m.syncCursor(affineCursor)
        return false
    }
}

/**
 * The catalogue of presolve passes; each entry co-locates its metadata with the transform it runs.
 *
 * @property id serializable form for [PresolveConfig.parse] and the CLI `--presolve` flag.
 * @property stage where the pass runs; [Stage.CONSTRUCTION] and [Stage.EXTERNAL] passes are only read via
 *  [PresolveConfig.resolved].
 * @property capability the least input representation the pass needs.
 * @property timing cost tier; a [PresolveEmphasis] enables a set of tiers.
 * @property preservesSolutionSet whether the pass leaves the solution set and count exactly intact. A pass
 *  may instead collapse the set (symmetry breaking, dual fixing) or inflate the count by leaving an
 *  eliminated variable unconstrained (affine elimination); such passes are disabled for
 *  solution-set-sensitive queries, including explicit overrides.
 * @property autoEligible whether emphasis may enable it; opt-in passes need an explicit override.
 * @property skipAfterEmpty whether the round engine parks the pass after a completed miss until the host
 *  reports a changed relevant input revision.
 */
enum class PresolvePass(
    val id: String,
    val stage: Stage,
    internal val capability: Capability,
    val timing: PresolveTiming,
    val preservesSolutionSet: Boolean,
    val autoEligible: Boolean,
    val skipAfterEmpty: Boolean = false,
) {
    /** GCD + bounded-integer coefficient strengthening. */
    STRENGTHEN_COEFFICIENTS(
        "strengthen",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        true,
        autoEligible = true,
        skipAfterEmpty = true,
    ),

    /**
     * Modular bound tightening: `sum(a_i * x_i) = b` confines each `x_j` to a residue class
     * mod `gcd(a_i : i != j)`.
     */
    REDUCE_DIOPHANTINE(
        "diophantine",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /** One-shot GF(2) elimination over xor factors and integer-equality parities, emitting forced units. */
    DERIVE_XOR_UNITS(
        "xor-units",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        true,
        autoEligible = true,
        skipAfterEmpty = true,
    ),

    /**
     * Drops duplicate factors, fuses and tightens canonical parallel linear rows in place, and removes
     * dominated inequalities and vacuous globals. Runs before [ELIMINATE_AFFINE_SINGLETONS] so fused
     * equalities become affine pivots in the same round.
     */
    REMOVE_REDUNDANT("subsume", Stage.PROBLEM, Capability.SOURCE, PresolveTiming.FAST, true, autoEligible = true),

    /**
     * Affine singleton elimination. The eliminated variable is left unconstrained and rebuilt from its
     * partner, so a complete enumerator would over-count; hence not solution-set preserving.
     */
    ELIMINATE_AFFINE_SINGLETONS(
        "affine",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /**
     * Folds a sub-sum that a unit-pivot equality defines as one variable back into every other row holding
     * it; the defining equality is retained. Runs before [REMOVE_REDUNDANT] so shrunk rows dedup.
     */
    AGGREGATE_SUB_SUMS(
        "aggregate",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /** Exact row subtraction against retained integer equalities to strictly fewer nonzero terms. */
    SPARSIFY_LINEAR_ROWS(
        "sparsify",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = true,
        autoEligible = true,
        skipAfterEmpty = true,
    ),

    /**
     * Drops equalities the other equalities imply and refutes a block with no rational solution, catching
     * dependence through three or more rows that pairwise fusion and subsumption miss.
     */
    DROP_DEPENDENT_EQUALITIES(
        "dependent-rows",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = true,
        autoEligible = true,
        skipAfterEmpty = true,
    ),

    /** Each factor rewrites itself into simpler factors when its structure pins it. Solution-set exact. */
    REDUCE_STRUCTURAL(
        "structural",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /**
     * Folds a clause over sole-use single-variable reified-comparison indicators into one
     * [com.eignex.klause.factor.arithmetic.ComparisonClause]. Finite preparation keeps clauses over columns
     * binary-column substitution converts unless enabled explicitly; see [PresolveConfig.keepsBinaryComparisons].
     * The dropped indicators are left unconstrained, so not solution-set preserving.
     */
    FOLD_COMPARISON_CLAUSES(
        "comparison-clause",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /**
     * Folds two integer columns with coinciding coefficients into one aggregate, rebuilding the dropped
     * one from it. The dropped variable is left unconstrained, so not solution-set preserving.
     */
    MERGE_DUPLICATE_COLUMNS(
        "dup-columns",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /**
     * Fourier-Motzkin projection of a non-objective variable occurring in exactly one linear inequality,
     * rebuilt at its most permissive bound. Not solution-set preserving.
     */
    PROJECT_SINGLETON_INEQUALITIES(
        "singleton-column",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.FAST,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /** Verified finite variable symmetry preserving the exact current objective. */
    BREAK_OBJECTIVE_SYMMETRIES(
        "objective-symmetry",
        Stage.PROBLEM,
        Capability.FINITE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = false,
        autoEligible = true,
        skipAfterEmpty = true,
    ),

    /**
     * Interchangeable-variable, block and value symmetry breaking. On a source model only the breaks a
     * theory can own are posted; see [SymmetryBreaking.breakSourceSymmetries].
     */
    BREAK_SYMMETRIES(
        "symmetry",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = false,
        autoEligible = true,
        skipAfterEmpty = true,
    ),

    /**
     * Dual fixing: pins a variable to a bound when the objective and constraint structure guarantee an
     * optimum there. Not solution-set preserving.
     */
    DUAL_FIX(
        "dual-fix",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /** Construction-time failed-literal probing, run by [RootBaker]. */
    PROBE_FAILED_LITERALS(
        "probe-failed-literals",
        Stage.CONSTRUCTION,
        Capability.FINITE,
        PresolveTiming.EXHAUSTIVE,
        true,
        autoEligible = true,
    ),

    /** Construction-time bound SAC. */
    PROBE_INT_BOUNDS(
        "probe-int-bounds",
        Stage.CONSTRUCTION,
        Capability.FINITE,
        PresolveTiming.EXHAUSTIVE,
        true,
        autoEligible = true,
    ),

    /** Construction-time interior-hole SAC; implies [PROBE_INT_BOUNDS]. */
    PROBE_INT_HOLES(
        "probe-int-holes",
        Stage.CONSTRUCTION,
        Capability.FINITE,
        PresolveTiming.EXHAUSTIVE,
        true,
        autoEligible = true,
    ),

    /**
     * [PROBE]'s source form alone, run while some column is still open; the plan drops it wherever [PROBE]
     * runs.
     */
    PROBE_OPEN_RANGES(
        "probe-open",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        true,
        autoEligible = true,
    ),

    /** Failed-literal and common-bound probing to fixpoint. Solution-preserving. */
    PROBE("probe", Stage.PROBLEM, Capability.SOURCE, PresolveTiming.EXHAUSTIVE, true, autoEligible = true),

    /**
     * Collapses mutual-implication cycles to one representative and drops transitively redundant binary
     * clauses. A merged variable is left unconstrained, so not solution-set preserving.
     */
    IMPLICATION_GRAPH(
        "impl-graph",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.EXHAUSTIVE,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /**
     * Bounded variable elimination over the pure-SAT part. The eliminated variable is left unconstrained,
     * so not solution-set preserving.
     */
    ELIMINATE_BOOL_VARS(
        "bve",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.EXHAUSTIVE,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /** Subsumption and self-subsuming resolution of original short clauses, preserving every assignment. */
    SUBSUME_CLAUSES(
        "clause-subsume",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /** Blocked-clause elimination over the pure-SAT part. Satisfiability-preserving only. */
    ELIMINATE_BLOCKED_CLAUSES(
        "bce",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.EXHAUSTIVE,
        preservesSolutionSet = false,
        autoEligible = true,
    ),

    /** Merges pairwise exclusions into maximal at-most-one cliques. Solution-set exact. */
    MERGE_AMO_CLIQUES(
        "amo-clique",
        Stage.PROBLEM,
        Capability.SOURCE,
        PresolveTiming.MEDIUM,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /**
     * Substitutes each `{0, 1}` integer column with a Boolean literal; see [BinaryColumnSubstitution].
     * Runs ahead of round one on the session matrix. Solution-set exact.
     */
    SUBSTITUTE_BINARY_COLUMNS(
        "binary-columns",
        Stage.EXTERNAL,
        Capability.FINITE,
        PresolveTiming.FAST,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /**
     * LP-relaxation harvest, run by [PresolvePipeline] between round-engine fixpoints. Exhaustive tier since
     * it solves an LP per probe; it skips a relaxation too large to probe within the search's budget.
     */
    LP_HARVEST(
        "lp-harvest",
        Stage.EXTERNAL,
        Capability.FINITE,
        PresolveTiming.EXHAUSTIVE,
        preservesSolutionSet = true,
        autoEligible = true,
    ),

    /**
     * Posts the reified difference rows as one joint difference-constraint system after the round fixpoint,
     * since its variable mentions would block affine elimination. Redundant with the rows it reads.
     */
    POST_DIFFERENCE_SYSTEM(
        "difference-system",
        Stage.EXTERNAL,
        Capability.FINITE,
        PresolveTiming.FAST,
        preservesSolutionSet = true,
        autoEligible = true,
    ),
    ;

    // Passes whose finite analysis of a model the source lane already analysed rarely reduces more: root
    // domains do not reach their criteria, so a completed source run over the same model stands in for it.
    // A spending heuristic, not a soundness argument.
    internal val finiteRepeatsSource: Boolean
        get() = this == BREAK_SYMMETRIES || this == MERGE_AMO_CLIQUES || this == DUAL_FIX ||
            this == REMOVE_REDUNDANT || this == SPARSIFY_LINEAR_ROWS || this == SUBSUME_CLAUSES

    // A source run that would examine nothing declines, so its record never stands in for the finite analysis.
    internal fun sourceEligible(problem: Problem): Boolean = when (this) {
        BREAK_SYMMETRIES -> SymmetryBreaking.sourceExamines(problem)
        else -> true
    }

    internal fun namespaceEligible(problem: Problem, factorCount: Int = problem.factors.size): Boolean = when (this) {
        SUBSUME_CLAUSES -> OriginalClauseSubsumption.eligible(problem.numBoolVars, factorCount)
        PROBE_OPEN_RANGES -> problem.numRealVars > 0 || problem.intBounds.hasOpenSides
        AGGREGATE_SUB_SUMS -> problem.numIntVars >= 3
        SPARSIFY_LINEAR_ROWS -> problem.numIntVars > 0 && LinearSubSumAggregation.sparsificationEligible(factorCount)
        FOLD_COMPARISON_CLAUSES -> problem.numBoolVars > 0 && problem.numIntVars > 0
        DROP_DEPENDENT_EQUALITIES -> problem.numIntVars > 0 || problem.numRealVars > 0
        ELIMINATE_BOOL_VARS, ELIMINATE_BLOCKED_CLAUSES, IMPLICATION_GRAPH,
        PROBE_FAILED_LITERALS, -> problem.numBoolVars > 0
        ELIMINATE_AFFINE_SINGLETONS, REDUCE_DIOPHANTINE, PROJECT_SINGLETON_INEQUALITIES,
        PROBE_INT_BOUNDS, PROBE_INT_HOLES, SUBSTITUTE_BINARY_COLUMNS, -> problem.numIntVars > 0
        MERGE_DUPLICATE_COLUMNS -> problem.numIntVars >= 2
        else -> true
    }

    /** Semantic and multiplicity guarantees under a protected or exactly substituted objective. */
    val guarantees: TransformationGuarantees
        get() = when {
            preservesSolutionSet -> TransformationGuarantees.IDENTITY
            this == ELIMINATE_AFFINE_SINGLETONS || this == IMPLICATION_GRAPH || this == FOLD_COMPARISON_CLAUSES ->
                TransformationGuarantees(true, true, true, false, true)
            else -> TransformationGuarantees(true, true, true, false, false)
        }

    // Single matrix execution hook shared by all Stage.PROBLEM passes in both source and finite sessions.
    internal fun applyMatrix(
        matrix: PresolveMatrix,
        state: MatrixPassState,
        ctx: PresolveContext,
        control: ExecutionControl,
    ): MatrixPassResult = when (this) {
        STRENGTHEN_COEFFICIENTS -> {
            val options = RowSweepOptions(
                foldFixed = true,
                tightenActivity = true,
                strengthenCoefficients = true,
                reduceDiophantine = state.hasDiophantine,
                carveSmallDomains = state.isFinite,
            )
            val r = MatrixRowSweep.sweep(matrix, state.sweepCursor, options, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        REDUCE_DIOPHANTINE -> {
            if (state.hasStrengthen && state.sweepCursor.hasVisitedSlots && !state.hasPendingSweepWork(matrix)) {
                MatrixPassResult(changed = false, infeasible = false)
            } else {
                val options = if (state.hasStrengthen) {
                    RowSweepOptions(
                        foldFixed = true,
                        tightenActivity = true,
                        strengthenCoefficients = true,
                        reduceDiophantine = true,
                        carveSmallDomains = state.isFinite,
                    )
                } else {
                    RowSweepOptions(
                        foldFixed = false,
                        tightenActivity = false,
                        strengthenCoefficients = false,
                        reduceDiophantine = true,
                        carveSmallDomains = state.isFinite,
                    )
                }
                val r = MatrixRowSweep.sweep(matrix, state.sweepCursor, options, control)
                MatrixPassResult(r.changed, r.infeasible, r.interrupted)
            }
        }

        DERIVE_XOR_UNITS -> {
            val r = XorUnits.deriveOnMatrix(matrix, state.xorCursor, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        REMOVE_REDUNDANT -> {
            val p12 = state.parallelRows.reconcile(matrix, control)
            when {
                p12.infeasible -> MatrixPassResult(changed = true, infeasible = true)
                p12.interrupted -> MatrixPassResult(changed = p12.changed, infeasible = false, interrupted = true)
                else -> {
                    val p35Changed = RedundantConstraints.applyPhases3To5OnMatrix(
                        matrix, state.subsets, state.subsetCursor, state.globalCursor, control,
                    )
                    MatrixPassResult(
                        changed = p12.changed || p35Changed,
                        infeasible = matrix.infeasible,
                        interrupted = control.presolveStopped(),
                    )
                }
            }
        }

        ELIMINATE_AFFINE_SINGLETONS -> {
            val r = AffineSingletons.eliminateOnMatrix(
                matrix,
                state.affineCursor,
                AffineMatrixOptions(
                    objectiveIntVars = ctx.objectiveIntVars,
                    objective = ctx.linearObjective,
                    isFinite = state.isFinite,
                    capWide = state.isFinite && ctx.affineUnderdetermined,
                    pivotOrder = ctx.affinePivotOrder,
                    preserveStructure = ctx.preserveStructure,
                ),
                control,
            )
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        AGGREGATE_SUB_SUMS -> {
            val r = LinearSubSumAggregation.aggregateOnMatrix(matrix, state.aggregateCursor, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        SPARSIFY_LINEAR_ROWS -> {
            val r = LinearSubSumAggregation.sparsifyOnMatrix(matrix, state.sparsifyCursor, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        DROP_DEPENDENT_EQUALITIES -> {
            val r = DependentEqualities.dropImpliedOnMatrix(matrix, state.dependentCursor, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        REDUCE_STRUCTURAL -> {
            val r = StructuralReduction.reduceOnMatrix(
                matrix,
                state.structuralCursor,
                isFinite = state.isFinite,
                preserveStructure = ctx.preserveStructure,
                control = control,
            )
            if (!state.isFinite && r.changed && r.clippedDeclarations) {
                matrix.columns.markIntColumnsModified()
                state.clippedDeclarations = true
            }
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        FOLD_COMPARISON_CLAUSES -> {
            val r = ComparisonClauseFold.foldOnMatrix(
                matrix,
                state.comparisonCursor,
                ctx.objectiveBoolVars,
                ctx.keepBinaryComparisons,
                ctx.objectiveIntVars,
                control,
            )
            MatrixPassResult(r.changed, infeasible = false, interrupted = r.interrupted)
        }

        MERGE_DUPLICATE_COLUMNS -> {
            val r = DuplicateColumns.mergeOnMatrix(
                matrix,
                state.dupColumnsCursor,
                ctx.objectiveIntVars,
                isFinite = state.isFinite,
                control = control,
            )
            if (r.changed && state.isFinite && r.finiteBatches.isNotEmpty()) {
                state.finiteReconstructs.add(DuplicateColumnMerges(r.finiteBatches)::reconstruct)
            }
            MatrixPassResult(r.changed, infeasible = false, interrupted = r.interrupted)
        }

        PROJECT_SINGLETON_INEQUALITIES -> {
            val r = SingletonInequalityProjection.projectOnMatrix(
                matrix, state.singletonCursor, ctx.objectiveIntVars, control,
            )
            MatrixPassResult(r.changed, infeasible = false, interrupted = r.interrupted)
        }

        BREAK_OBJECTIVE_SYMMETRIES -> {
            val r = SymmetryBreaking.breakOnMatrix(
                matrix,
                state.objSymmetryCursor,
                isFinite = true,
                objectiveIntVars = ctx.objectiveIntVars,
                objectiveBoolVars = ctx.objectiveBoolVars,
                objective = ctx.linearObjective,
                useObjectiveSymmetry = true,
                solutionSetSensitive = ctx.solutionSetSensitive,
                modelBreaksSymmetry = ctx.modelBreaksSymmetry,
                control = control,
            )
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        BREAK_SYMMETRIES -> {
            val r = SymmetryBreaking.breakOnMatrix(
                matrix,
                state.symmetryCursor,
                isFinite = state.isFinite,
                objectiveIntVars = ctx.objectiveIntVars,
                objectiveBoolVars = ctx.objectiveBoolVars,
                solutionSetSensitive = ctx.solutionSetSensitive,
                modelBreaksSymmetry = ctx.modelBreaksSymmetry,
                control = control,
            )
            if (!state.isFinite && r.changed && r.clippedValueSets.isNotEmpty()) {
                for ((v, dom) in r.clippedValueSets) matrix.restrictIntDomain(v, dom, control)
                state.clippedValueSets = if (state.clippedValueSets.isEmpty()) {
                    r.clippedValueSets
                } else {
                    state.clippedValueSets + r.clippedValueSets
                }
            }
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        DUAL_FIX -> {
            val r = DominatedVariables.fixOnMatrix(
                matrix, state.dualFixCursor, ctx.objectiveIntCoeffs, ctx.objectiveBoolCoeffs, control,
            )
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        PROBE_OPEN_RANGES -> {
            val r = Probing.probeIntervalOnMatrix(matrix, state.probeOpenCursor, PROBE_PASS_MAX_CANDIDATES, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        PROBE -> {
            val base = state.finiteBase
            val r = if (state.isFinite && base != null) {
                Probing.probeFiniteOnMatrix(matrix, state.probeCursor, base, PROBE_PASS_MAX_CANDIDATES, control)
            } else {
                Probing.probeIntervalOnMatrix(matrix, state.probeCursor, PROBE_PASS_MAX_CANDIDATES, control)
            }
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        IMPLICATION_GRAPH -> {
            val r = ImplicationGraph.reduceOnMatrix(
                matrix,
                state.implicationCursor,
                isFinite = state.isFinite,
                maxCandidates = IMPLICATION_GRAPH_MAX_CANDIDATES,
                objectiveBoolVars = ctx.objectiveBoolVars,
                finiteProblem = state.finiteBase,
                control = control,
            )
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        ELIMINATE_BOOL_VARS -> {
            val r = BoundedVariableElimination.eliminateOnMatrix(
                matrix, state.bveCursor, ctx.objectiveBoolVars, control,
            )
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        SUBSUME_CLAUSES -> {
            val r = OriginalClauseSubsumption.simplifyOnMatrix(matrix, state.clauseSubsumeCursor, control)
            MatrixPassResult(r.changed, r.infeasible, r.interrupted)
        }

        ELIMINATE_BLOCKED_CLAUSES -> {
            val r = BlockedClauseElimination.eliminateOnMatrix(
                matrix, state.bceCursor, ctx.objectiveBoolVars, control,
            )
            MatrixPassResult(r.changed, infeasible = false, interrupted = r.interrupted)
        }

        MERGE_AMO_CLIQUES -> {
            val r = AmoCliqueMerge.mergeOnMatrix(matrix, state.amoCursor, source = !state.isFinite, control = control)
            MatrixPassResult(r.changed, infeasible = false, interrupted = r.interrupted)
        }

        else -> error("$name is a $stage pass and has no Stage.PROBLEM matrix hook")
    }

    // One-shot source convenience helper delegating to the single matrix hook.
    internal fun applySource(problem: Problem, ctx: PresolveContext): SourceDelta {
        if (stage != Stage.PROBLEM || capability != Capability.SOURCE) {
            error("$name has no source form: it is a $stage pass needing $capability")
        }
        if (this == PROBE_OPEN_RANGES && !namespaceEligible(problem)) return SourceDelta()
        if (ctx.cancellation()) return SourceDelta()
        val matrix = PresolveMatrixCodec.load(
            problem,
            objective = ctx.linearObjective,
            control = ctx.cancellation,
            foldSingleVar = false,
        ) ?: return SourceDelta()
        val state = MatrixPassState(isFinite = false, passes = listOf(this))
        val res = applyMatrix(matrix, state, ctx, ctx.cancellation)
        if (res.infeasible) return SourceDelta(infeasible = true)
        if (!res.changed) return SourceDelta()
        return PresolveMatrixCodec.extractSourceDelta(
            problem = problem,
            matrix = matrix,
            initialObjective = ctx.linearObjective,
            extraClippedValueSets = state.clippedValueSets,
            preserveClippedBounds = state.clippedDeclarations,
        )
    }

    // One-shot finite convenience helper delegating to the single matrix hook.
    internal fun applyFinite(problem: BakedProblem, ctx: PresolveContext): PassDelta {
        if (stage != Stage.PROBLEM) {
            error("PresolvePass.applyFinite is defined only for Stage.PROBLEM passes; $name is a $stage pass")
        }
        if (ctx.cancellation()) return PassDelta()
        val matrix = PresolveMatrixCodec.loadFinite(
            problem,
            objective = ctx.linearObjective,
            control = ctx.cancellation,
            foldSingleVar = false,
        ) ?: return PassDelta()
        val state = MatrixPassState(isFinite = true, passes = listOf(this), finiteBase = problem)
        val res = applyMatrix(matrix, state, ctx, ctx.cancellation)
        if (res.infeasible) return PassDelta(infeasible = true)
        if (!res.changed) return PassDelta()
        val extraLift = if (state.finiteReconstructs.isEmpty()) {
            null
        } else {
            PresolveRoundEngine.compose(state.finiteReconstructs)
        }
        return PresolveMatrixCodec.extractFiniteDelta(
            problem = problem,
            matrix = matrix,
            initialObjective = ctx.linearObjective,
            extraReconstruct = extraLift,
        )
    }

    /** Where a pass runs. */
    enum class Stage {
        /** Run by [RootBaker] during the root bake. */
        CONSTRUCTION,

        /** A problem-to-problem transform run before solving, via [Presolver.run]. */
        PROBLEM,

        /** Run by [PresolvePipeline] around the round engine; the enum only carries the config toggle. */
        EXTERNAL,
    }

    internal enum class Capability {
        // Declared bounds and factors only; safe before a finite projection exists.
        SOURCE,

        // Finite domains or root-propagation state.
        FINITE,
        ;

        fun supports(required: Capability): Boolean = this == FINITE || required == SOURCE
    }

    /** Lookup by serializable [id] and the id listing for spec parsing / errors. */
    companion object {
        /** The pass whose [id] equals [id], or `null` if none matches. */
        fun fromId(id: String): PresolvePass? = entries.firstOrNull { it.id == id }

        /** Canonical pass ids joined for `--help` / error messages: `strengthen | affine | ...`. */
        fun ids(): String = entries.joinToString(" | ") { it.id }
    }
}
