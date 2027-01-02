package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.linear.AffineMatrixOptions
import com.eignex.klause.presolve.linear.AffineSingletons
import com.eignex.klause.presolve.linear.DependentEqualities
import com.eignex.klause.presolve.linear.ExactEqualityEchelon
import com.eignex.klause.presolve.linear.LinearSubSumAggregation
import com.eignex.klause.presolve.linear.RealLinearElimination
import com.eignex.klause.presolve.linear.SingletonInequalityProjection
import com.eignex.klause.presolve.linear.SparsifyResume
import com.eignex.klause.presolve.linear.isAffineDefinition
import com.eignex.klause.presolve.structural.ComparisonClauseFold
import com.eignex.klause.presolve.structural.DuplicateColumns
import com.eignex.klause.presolve.structural.IntegerStructure
import com.eignex.klause.presolve.structural.RedundantConstraints
import com.eignex.klause.presolve.structural.StructuralReduction
import com.eignex.klause.presolve.structural.SubsetDomination
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
class MatrixPassResult(
    val changed: Boolean,
    val infeasible: Boolean = false,
    val interrupted: Boolean = false,
) {
    internal companion object {
        val UNCHANGED = MatrixPassResult(changed = false)
        val INTERRUPTED = MatrixPassResult(changed = false, interrupted = true)
        val REFUTED = MatrixPassResult(changed = true, infeasible = true)
    }
}

// Per-session mutable cursor and incremental cache state shared across rounds on one PresolveMatrix.
internal class MatrixPassState(
    val isFinite: Boolean,
    passes: List<PresolvePass>,
    val finiteBase: BakedProblem? = null,
    val exactEqualityEchelon: ExactEqualityEchelon? = null,
) {
    val hasStrengthen = PresolvePass.STRENGTHEN_COEFFICIENTS in passes
    val hasDiophantine = PresolvePass.REDUCE_DIOPHANTINE in passes
    val hasClauseSubsumption = PresolvePass.SUBSUME_CLAUSES in passes

    var recoveredIntegerStructure = false
    val sweepCursor = MatrixChangeCursor()
    val parallelRows = MatrixParallelRows()
    val subsets = SubsetDomination()
    val subsetCursor = MatrixChangeCursor()
    val cliqueCursor = MatrixChangeCursor()
    val globalCursor = MatrixChangeCursor()
    val affineCursor = MatrixChangeCursor()
    val realAffineCursor = MatrixChangeCursor()
    val aggregateCursor = MatrixChangeCursor()
    val aggregateResume = SweepResume()
    val sparsifyCursor = MatrixChangeCursor()
    val sparsifyResume = SparsifyResume()
    val dependentCursor = MatrixChangeCursor()
    val singletonCursor = MatrixChangeCursor()
    val realSingletonCursor = MatrixChangeCursor()
    val dupColumnsCursor = MatrixChangeCursor()
    val dualFixCursor = MatrixChangeCursor()
    val coverResume = PassResume()
    val structuralCursor = MatrixChangeCursor()
    val comparisonCursor = MatrixChangeCursor()
    val xorCursor = MatrixChangeCursor()
    val clauseSubsumeCursor = MatrixChangeCursor()
    val clauseSubsumeState = ClauseSubsumptionState()
    val amoCursor = MatrixChangeCursor()
    val implicationCursor = MatrixChangeCursor()
    val implicationResume = ImplicationResume()
    val bveCursor = MatrixChangeCursor()
    val bveResume = BveResume()
    val bceCursor = MatrixChangeCursor()
    val bceResume = ClauseSweepResume()
    val probeOpenCursor = MatrixChangeCursor()
    val probeOpenResume = PassResume()
    val probeCursor = MatrixChangeCursor()
    val probeResume = PassResume()
    val probeRealResume = PassResume()
    val symmetryCursor = MatrixChangeCursor()
    val objSymmetryCursor = MatrixChangeCursor()
    var clausalSymmetryPosted = false

    fun hasAffineWork(matrix: PresolveMatrix?, control: ExecutionControl): Boolean {
        val m = matrix ?: return true
        if (m.columns.relaxesRows && m.numRealVars > 0) {
            if (!realAffineCursor.hasVisitedSlots ||
                !m.changeLog.unchangedSince(realAffineCursor, bools = true, ints = true, reals = true)
            ) {
                return true
            }
        }
        if (m.numIntVars == 0) return false
        if (!affineCursor.hasVisitedSlots) return true
        if (m.changeLog.hasPendingIntCols(affineCursor)) return true
        if (!m.changeLog.hasPendingSlots(affineCursor)) return false
        val saved = affineCursor.copy()
        val touched = m.drainChangedSlotIds(affineCursor, control) ?: return true
        for (slot in touched) {
            if (!m.isLive(slot)) {
                affineCursor.restoreFrom(saved)
                return true
            }
            val row = m.rowOrNull(slot) ?: continue
            if (isAffineDefinition(row, m.columns)) {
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
 * @property timing cost tier; a [PresolveEmphasis] enables a set of tiers.
 * @property preservesSolutionSet whether the pass leaves the solution set and count exactly intact. A pass
 *  may instead collapse the set (symmetry breaking, dual fixing) or inflate the count by leaving an
 *  eliminated variable unconstrained (affine elimination); such passes are disabled for
 *  solution-set-sensitive queries, including explicit overrides.
 * @property stage where the pass runs; [Stage.CONSTRUCTION] and [Stage.EXTERNAL] passes are only read via
 *  [PresolveConfig.resolved].
 * @property capability the least input representation the pass needs.
 * @property skipAfterEmpty whether the round engine parks the pass after a completed miss until the host
 *  reports a changed relevant input revision.
 */
enum class PresolvePass(
    val id: String,
    val timing: PresolveTiming,
    val preservesSolutionSet: Boolean,
    val stage: Stage = Stage.PROBLEM,
    internal val capability: Capability = Capability.SOURCE,
    val skipAfterEmpty: Boolean = false,
) {
    /** Recover affine distinctness groups and Boolean channel sums from exact integer rows. */
    RECOVER_INTEGER_STRUCTURE("integer-structure", PresolveTiming.MEDIUM, preservesSolutionSet = true),

    /** GCD + bounded-integer coefficient strengthening. */
    STRENGTHEN_COEFFICIENTS("strengthen", PresolveTiming.FAST, preservesSolutionSet = true, skipAfterEmpty = true),

    /**
     * Modular bound tightening: `sum(a_i * x_i) = b` confines each `x_j` to a residue class
     * mod `gcd(a_i : i != j)`.
     */
    REDUCE_DIOPHANTINE("diophantine", PresolveTiming.FAST, preservesSolutionSet = true),

    /** One-shot GF(2) elimination over xor factors and integer-equality parities, emitting forced units. */
    DERIVE_XOR_UNITS("xor-units", PresolveTiming.FAST, preservesSolutionSet = true, skipAfterEmpty = true),

    /**
     * Drops duplicate factors, fuses and tightens canonical parallel linear rows in place, and removes
     * dominated inequalities and vacuous globals. Runs before [ELIMINATE_AFFINE_SINGLETONS] so fused
     * equalities become affine pivots in the same round.
     */
    REMOVE_REDUNDANT("subsume", PresolveTiming.FAST, preservesSolutionSet = true),

    /**
     * Affine singleton elimination. The eliminated variable is left unconstrained and rebuilt from its
     * partner, so a complete enumerator would over-count; hence not solution-set preserving.
     */
    ELIMINATE_AFFINE_SINGLETONS("affine", PresolveTiming.FAST, preservesSolutionSet = false),

    /**
     * Folds a sub-sum that a unit-pivot equality defines as one variable back into every other row holding
     * it; the defining equality is retained. Runs before [REMOVE_REDUNDANT] so shrunk rows dedup.
     */
    AGGREGATE_SUB_SUMS("aggregate", PresolveTiming.MEDIUM, preservesSolutionSet = true),

    /** Exact row subtraction against retained integer equalities to strictly fewer nonzero terms. */
    SPARSIFY_LINEAR_ROWS("sparsify", PresolveTiming.MEDIUM, preservesSolutionSet = true, skipAfterEmpty = true),

    /**
     * Drops equalities the other equalities imply and refutes a block with no rational solution, catching
     * dependence through three or more rows that pairwise fusion and subsumption miss. Exact rational
     * elimination runs when an exact echelon backend is supplied (as in `PresolvePipeline`); standalone
     * [Presolver.run] handles relaxed numerical equalities only.
     */
    DROP_DEPENDENT_EQUALITIES(
        "dependent-rows", PresolveTiming.MEDIUM, preservesSolutionSet = true, skipAfterEmpty = true,
    ),

    /** Each factor rewrites itself into simpler factors when its structure pins it. Solution-set exact. */
    REDUCE_STRUCTURAL("structural", PresolveTiming.FAST, preservesSolutionSet = true),

    /**
     * Folds a clause over sole-use single-variable reified-comparison indicators into one
     * `ComparisonClause`. Finite preparation keeps clauses over columns binary-column substitution converts
     * unless enabled explicitly; see `PresolveConfig.keepsBinaryComparisons`. The dropped indicators are
     * left unconstrained, so not solution-set preserving.
     */
    FOLD_COMPARISON_CLAUSES("comparison-clause", PresolveTiming.FAST, preservesSolutionSet = false),

    /**
     * Folds two integer columns with coinciding coefficients into one aggregate, rebuilding the dropped
     * one from it. The dropped variable is left unconstrained, so not solution-set preserving.
     */
    MERGE_DUPLICATE_COLUMNS("dup-columns", PresolveTiming.FAST, preservesSolutionSet = false),

    /**
     * Fourier-Motzkin projection of a non-objective variable occurring in exactly one linear inequality,
     * rebuilt at its most permissive bound. Not solution-set preserving.
     */
    PROJECT_SINGLETON_INEQUALITIES("singleton-column", PresolveTiming.FAST, preservesSolutionSet = false),

    /** Verified finite variable symmetry preserving the exact current objective. */
    BREAK_OBJECTIVE_SYMMETRIES(
        "objective-symmetry", PresolveTiming.MEDIUM, preservesSolutionSet = false,
        capability = Capability.FINITE, skipAfterEmpty = true,
    ),

    /**
     * Interchangeable-variable, block and value symmetry breaking. On a source model only the breaks a
     * theory can own are posted; see `SymmetryBreaking`.
     */
    BREAK_SYMMETRIES("symmetry", PresolveTiming.MEDIUM, preservesSolutionSet = false, skipAfterEmpty = true),

    /**
     * Dual fixing: pins a variable to a bound when the objective and constraint structure guarantee an
     * optimum there. Not solution-set preserving.
     */
    DUAL_FIX("dual-fix", PresolveTiming.MEDIUM, preservesSolutionSet = false),

    /** Construction-time failed-literal probing, run by [RootBaker]. */
    PROBE_FAILED_LITERALS(
        "probe-failed-literals", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = true,
        stage = Stage.CONSTRUCTION, capability = Capability.FINITE,
    ),

    /** Construction-time bound SAC. */
    PROBE_INT_BOUNDS(
        "probe-int-bounds", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = true,
        stage = Stage.CONSTRUCTION, capability = Capability.FINITE,
    ),

    /** Construction-time interior-hole SAC; implies [PROBE_INT_BOUNDS]. */
    PROBE_INT_HOLES(
        "probe-int-holes", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = true,
        stage = Stage.CONSTRUCTION, capability = Capability.FINITE,
    ),

    /**
     * [PROBE]'s source form alone, run while some column is still open; the plan drops it wherever [PROBE]
     * runs.
     */
    PROBE_OPEN_RANGES("probe-open", PresolveTiming.MEDIUM, preservesSolutionSet = true),

    /** Failed-literal and common-bound probing to fixpoint. Solution-preserving. */
    PROBE("probe", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = true),

    /**
     * Collapses mutual-implication cycles to one representative and drops transitively redundant binary
     * clauses. A merged variable is left unconstrained, so not solution-set preserving.
     */
    IMPLICATION_GRAPH("impl-graph", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = false),

    /**
     * Bounded variable elimination over the pure-SAT part. The eliminated variable is left unconstrained,
     * so not solution-set preserving.
     */
    ELIMINATE_BOOL_VARS("bve", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = false),

    /** Subsumption and self-subsuming resolution of original short clauses, preserving every assignment. */
    SUBSUME_CLAUSES("clause-subsume", PresolveTiming.MEDIUM, preservesSolutionSet = true),

    /** Blocked-clause elimination over the pure-SAT part. Satisfiability-preserving only. */
    ELIMINATE_BLOCKED_CLAUSES("bce", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = false),

    /** Merges pairwise exclusions into maximal at-most-one cliques. Solution-set exact. */
    MERGE_AMO_CLIQUES("amo-clique", PresolveTiming.MEDIUM, preservesSolutionSet = true),

    /**
     * Substitutes each `{0, 1}` integer column with a Boolean literal; see `BinaryColumnSubstitution`.
     * Runs ahead of round one on the session matrix. Solution-set exact.
     */
    SUBSTITUTE_BINARY_COLUMNS(
        "binary-columns", PresolveTiming.FAST, preservesSolutionSet = true,
        stage = Stage.EXTERNAL, capability = Capability.FINITE,
    ),

    /**
     * LP-relaxation harvest, run by `PresolvePipeline` between round-engine fixpoints. Exhaustive tier since
     * it solves an LP per probe; it skips a relaxation too large to probe within the search's budget.
     */
    LP_HARVEST(
        "lp-harvest", PresolveTiming.EXHAUSTIVE, preservesSolutionSet = true,
        stage = Stage.EXTERNAL, capability = Capability.FINITE,
    ),
    ;

    // Passes whose finite analysis of a model the source lane already analysed rarely reduces more: root
    // domains do not reach their criteria, so a completed source run over the same model stands in for it.
    // A spending heuristic, not a soundness argument. BREAK_SYMMETRIES is excluded because the source lane
    // posts only scalar orders and never SymmetryHandling or precedence chains.
    internal val finiteRepeatsSource: Boolean
        get() = this == RECOVER_INTEGER_STRUCTURE || this == MERGE_AMO_CLIQUES ||
            this == DUAL_FIX || this == REMOVE_REDUNDANT || this == SPARSIFY_LINEAR_ROWS || this == SUBSUME_CLAUSES ||
            this == DROP_DEPENDENT_EQUALITIES

    // A source run that would examine nothing declines, so its record never stands in for the finite analysis.
    internal fun sourceEligible(problem: Problem): Boolean = when (this) {
        BREAK_SYMMETRIES -> SymmetryBreaking.sourceExamines(problem)
        else -> true
    }

    @InternalKlauseApi
    fun namespaceEligible(problem: Problem): Boolean = when (this) {
        RECOVER_INTEGER_STRUCTURE -> problem.numIntVars >= 3 || (problem.numIntVars > 0 && problem.numBoolVars > 0)
        PROBE_OPEN_RANGES -> (problem.numBoolVars > 0 || problem.numIntVars > 0) &&
            (problem.numRealVars > 0 || problem.intBounds.hasOpenSides)
        PROBE -> problem.numBoolVars > 0 || problem.numIntVars > 0 || problem.numRealVars == 0
        DERIVE_XOR_UNITS, BREAK_SYMMETRIES, BREAK_OBJECTIVE_SYMMETRIES, ->
            problem.numBoolVars > 0 || problem.numIntVars > 0
        AGGREGATE_SUB_SUMS -> problem.numIntVars >= 3
        SPARSIFY_LINEAR_ROWS -> problem.numIntVars > 0
        FOLD_COMPARISON_CLAUSES -> problem.numBoolVars > 0 && problem.numIntVars > 0
        DROP_DEPENDENT_EQUALITIES -> problem.numIntVars > 0 || problem.numRealVars > 0
        SUBSUME_CLAUSES, ELIMINATE_BOOL_VARS, ELIMINATE_BLOCKED_CLAUSES, IMPLICATION_GRAPH,
        PROBE_FAILED_LITERALS, MERGE_AMO_CLIQUES, -> problem.numBoolVars > 0
        ELIMINATE_AFFINE_SINGLETONS, PROJECT_SINGLETON_INEQUALITIES, ->
            problem.numIntVars > 0 || (problem.numRealVars > 0 && problem.semantics.relaxesRows(problem.numRealVars))
        REDUCE_DIOPHANTINE, PROBE_INT_BOUNDS, PROBE_INT_HOLES, SUBSTITUTE_BINARY_COLUMNS, -> problem.numIntVars > 0
        MERGE_DUPLICATE_COLUMNS -> problem.numIntVars >= 2
        else -> true
    }

    /** Semantic and multiplicity guarantees under a protected or exactly substituted objective. */
    val guarantees: TransformationGuarantees
        get() = when {
            preservesSolutionSet -> TransformationGuarantees.IDENTITY
            this == ELIMINATE_AFFINE_SINGLETONS || this == IMPLICATION_GRAPH -> TransformationGuarantees.COVERING
            else -> TransformationGuarantees(true, true, true, false, false)
        }

    // Folding an indicator that only implies its comparison drops the solutions leaving it false while the comparison
    // holds, so the fold covers the source only where the context keeps it to equivalences.
    internal fun guaranteesUnder(context: PresolveContext): TransformationGuarantees =
        if (this == FOLD_COMPARISON_CLAUSES && context.solutionCoverage) TransformationGuarantees.COVERING
        else guarantees

    // Single matrix execution hook shared by all Stage.PROBLEM passes in both source and finite sessions.
    internal fun applyMatrix(
        matrix: PresolveMatrix,
        state: MatrixPassState,
        ctx: PresolveContext,
        control: ExecutionControl,
    ): MatrixPassResult = when (this) {
        RECOVER_INTEGER_STRUCTURE -> {
            if (state.recoveredIntegerStructure) {
                MatrixPassResult.UNCHANGED
            } else {
                val result = IntegerStructure.recover(matrix, control)
                state.recoveredIntegerStructure = !result.interrupted
                result
            }
        }

        STRENGTHEN_COEFFICIENTS -> {
            val options = RowSweepOptions(
                foldFixed = true,
                tightenActivity = true,
                strengthenCoefficients = true,
                reduceDiophantine = state.hasDiophantine,
                carveSmallDomains = state.isFinite,
            )
            MatrixRowSweep.sweep(matrix, state.sweepCursor, options, control)
        }

        REDUCE_DIOPHANTINE -> {
            if (state.hasStrengthen &&
                matrix.changeLog.unchangedSince(state.sweepCursor, bools = true, ints = true, reals = true)
            ) {
                MatrixPassResult.UNCHANGED
            } else {
                val options = RowSweepOptions(
                    foldFixed = state.hasStrengthen,
                    tightenActivity = state.hasStrengthen,
                    strengthenCoefficients = state.hasStrengthen,
                    reduceDiophantine = true,
                    carveSmallDomains = state.isFinite,
                )
                MatrixRowSweep.sweep(matrix, state.sweepCursor, options, control)
            }
        }

        DERIVE_XOR_UNITS -> XorUnits.deriveOnMatrix(matrix, state.xorCursor, control)

        REMOVE_REDUNDANT -> {
            val clauseSubsumeInterrupted = state.clauseSubsumeState.interrupted ||
                (state.isFinite && control.presolveBudget()?.invocations?.lastOrNull {
                    it.pass == SUBSUME_CLAUSES.id && it.lane == PresolveLane.SOURCE
                }?.outcome == PresolveInvocationOutcome.INTERRUPTED)
            val p12 = state.parallelRows.reconcile(
                matrix,
                control,
                skipClauses = state.hasClauseSubsumption && !clauseSubsumeInterrupted,
            )
            when {
                p12.infeasible -> MatrixPassResult.REFUTED
                p12.interrupted -> MatrixPassResult(changed = p12.changed, interrupted = true)
                else -> {
                    val p35 = RedundantConstraints.applyPhases3To5OnMatrix(
                        matrix, state.subsets, state.subsetCursor, state.cliqueCursor, state.globalCursor, control,
                    )
                    MatrixPassResult(
                        changed = p12.changed || p35.changed,
                        infeasible = matrix.infeasible || p35.infeasible,
                        interrupted = p35.interrupted || control.presolveStopped(),
                    )
                }
            }
        }

        ELIMINATE_AFFINE_SINGLETONS -> {
            val intRes = if (matrix.numIntVars > 0) {
                AffineSingletons.eliminateOnMatrix(
                    matrix,
                    state.affineCursor,
                    AffineMatrixOptions(
                        objectiveIntVars = ctx.objectiveIntVars,
                        objective = ctx.linearObjective,
                        isFinite = state.isFinite,
                        capWide = state.isFinite && ctx.affineUnderdetermined,
                    ),
                    control,
                )
            } else {
                MatrixPassResult.UNCHANGED
            }
            withRealColumns(intRes, matrix, ctx, control) {
                val activeObjective = matrix.objective ?: ctx.linearObjective
                RealLinearElimination.eliminateOnMatrix(
                    matrix = matrix,
                    cursor = state.realAffineCursor,
                    objective = activeObjective,
                    objectiveRealCoeffs = ctx.objectiveRealCoeffs,
                    allowObjectiveRewrite = activeObjective != null,
                    control = control,
                )
            }
        }

        AGGREGATE_SUB_SUMS -> LinearSubSumAggregation.aggregateOnMatrix(
            matrix, state.aggregateCursor, control, state.aggregateResume,
        )

        SPARSIFY_LINEAR_ROWS -> LinearSubSumAggregation.sparsifyOnMatrix(
            matrix, state.sparsifyCursor, control, state.sparsifyResume,
        )

        DROP_DEPENDENT_EQUALITIES -> DependentEqualities.dropImpliedOnMatrix(
            matrix, state.dependentCursor, control, state.exactEqualityEchelon,
        )

        REDUCE_STRUCTURAL -> {
            val r = StructuralReduction.reduceOnMatrix(
                matrix,
                state.structuralCursor,
                isFinite = state.isFinite,
                control = control,
            )
            if (!state.isFinite && r.changed && r.clippedDeclarations) {
                matrix.columns.markIntColumnsModified()
            }
            r.pass
        }

        FOLD_COMPARISON_CLAUSES -> ComparisonClauseFold.foldOnMatrix(
            matrix,
            state.comparisonCursor,
            ctx.objectiveBoolVars,
            ctx.keepBinaryComparisons,
            ctx.objectiveIntVars,
            control,
            foldImplied = !ctx.solutionCoverage,
        )

        MERGE_DUPLICATE_COLUMNS -> {
            DuplicateColumns.mergeOnMatrix(
                matrix,
                state.dupColumnsCursor,
                ctx.objectiveIntVars,
                isFinite = state.isFinite,
                control = control,
            )
        }

        PROJECT_SINGLETON_INEQUALITIES -> {
            val intRes = if (matrix.numIntVars > 0) {
                SingletonInequalityProjection.projectOnMatrix(
                    matrix, state.singletonCursor, ctx.objectiveIntVars, control,
                )
            } else {
                MatrixPassResult.UNCHANGED
            }
            withRealColumns(intRes, matrix, ctx, control) {
                RealLinearElimination.projectSingletonInequalitiesOnMatrix(
                    matrix = matrix,
                    cursor = state.realSingletonCursor,
                    objective = matrix.objective ?: ctx.linearObjective,
                    objectiveRealCoeffs = ctx.objectiveRealCoeffs,
                    control = control,
                )
            }
        }

        BREAK_OBJECTIVE_SYMMETRIES -> {
            val r = SymmetryBreaking.breakOnMatrix(
                matrix,
                state.objSymmetryCursor,
                isFinite = true,
                objectiveIntVars = ctx.objectiveIntVars,
                objectiveBoolVars = ctx.objectiveBoolVars,
                objectiveRealVars = ctx.objectiveRealVars,
                objective = ctx.linearObjective,
                useObjectiveSymmetry = true,
                solutionSetSensitive = ctx.solutionSetSensitive,
                modelBreaksSymmetry = ctx.modelBreaksSymmetry,
                alreadyBroken = state.clausalSymmetryPosted,
                control = control,
            )
            if (r.postedClausalSymmetry) state.clausalSymmetryPosted = true
            r.pass
        }

        BREAK_SYMMETRIES -> {
            val r = SymmetryBreaking.breakOnMatrix(
                matrix,
                state.symmetryCursor,
                isFinite = state.isFinite,
                objectiveIntVars = ctx.objectiveIntVars,
                objectiveBoolVars = ctx.objectiveBoolVars,
                objectiveRealVars = ctx.objectiveRealVars,
                solutionSetSensitive = ctx.solutionSetSensitive,
                modelBreaksSymmetry = ctx.modelBreaksSymmetry,
                alreadyBroken = state.clausalSymmetryPosted,
                control = control,
            )
            if (r.postedClausalSymmetry) state.clausalSymmetryPosted = true
            if (!state.isFinite && r.changed && r.clippedValueSets.isNotEmpty()) {
                for ((v, dom) in r.clippedValueSets) matrix.restrictIntDomain(v, dom, control)
            }
            r.pass
        }

        DUAL_FIX -> DominatedVariables.fixOnMatrix(
            matrix = matrix,
            cursor = state.dualFixCursor,
            objectiveIntCoeffs = ctx.objectiveIntCoeffs,
            objectiveBoolCoeffs = ctx.objectiveBoolCoeffs,
            control = control,
            coverResume = state.coverResume,
            objectiveRealCoeffs = ctx.objectiveRealCoeffs,
            allowRealReductions = ctx.allowRealColumnReductions,
        )

        PROBE_OPEN_RANGES ->
            Probing.probeIntervalOnMatrix(
                matrix, state.probeOpenCursor, control, state.probeOpenResume,
            )

        PROBE -> {
            val base = state.finiteBase
            if (state.isFinite && base != null) {
                Probing.probeFiniteOnMatrix(
                    matrix, state.probeCursor, base, control, state.probeResume, state.probeRealResume,
                )
            } else {
                Probing.probeIntervalOnMatrix(
                    matrix, state.probeCursor, control, state.probeResume,
                )
            }
        }

        IMPLICATION_GRAPH -> ImplicationGraph.reduceOnMatrix(
            matrix,
            state.implicationCursor,
            isFinite = state.isFinite,
            objectiveBoolVars = ctx.objectiveBoolVars,
            finiteProblem = state.finiteBase,
            control = control,
            resume = state.implicationResume,
        )

        ELIMINATE_BOOL_VARS -> BoundedVariableElimination.eliminateOnMatrix(
            matrix, state.bveCursor, ctx.objectiveBoolVars, control, state.bveResume,
        )

        SUBSUME_CLAUSES -> OriginalClauseSubsumption.simplifyOnMatrix(
            matrix, state.clauseSubsumeCursor, control, state.clauseSubsumeState,
        )

        ELIMINATE_BLOCKED_CLAUSES -> BlockedClauseElimination.eliminateOnMatrix(
            matrix, state.bceCursor, ctx.objectiveBoolVars, control, state.bceResume, isFinite = state.isFinite,
        )

        MERGE_AMO_CLIQUES ->
            AmoCliqueMerge.mergeOnMatrix(matrix, state.amoCursor, source = !state.isFinite, control = control)

        else -> error("$name is a $stage pass and has no Stage.PROBLEM matrix hook")
    }

    // Continues a pass over the integer columns with its half over the real columns.
    private inline fun withRealColumns(
        integers: MatrixPassResult,
        matrix: PresolveMatrix,
        ctx: PresolveContext,
        control: ExecutionControl,
        reals: () -> MatrixPassResult,
    ): MatrixPassResult {
        val ended = integers.infeasible || matrix.infeasible || integers.interrupted || control.presolveStopped()
        val reducesReals = ctx.allowRealColumnReductions && matrix.columns.relaxesRows && matrix.numRealVars > 0
        if (ended || !reducesReals) return integers
        val result = reals()
        return MatrixPassResult(
            changed = integers.changed || result.changed,
            infeasible = result.infeasible || matrix.infeasible,
            interrupted = result.interrupted,
        )
    }

    /** Where a pass runs. */
    enum class Stage {
        /** Run by [RootBaker] during the root bake. */
        CONSTRUCTION,

        /** A problem-to-problem transform run before solving, via [Presolver.run]. */
        PROBLEM,

        /** Run by `PresolvePipeline` around the round engine; the enum only carries the config toggle. */
        EXTERNAL,
    }

    @InternalKlauseApi
    enum class Capability {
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
