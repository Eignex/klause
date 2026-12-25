package com.eignex.klause.presolve

// Fixed non-heuristic presolve constants: diagnostic signature cap and cancellation poll cadences.
// Prepared-model signature: wider domains hash summary endpoints and counts instead of individual values.
internal const val SIGNATURE_MAX_DOMAIN_ENTRIES: Long = 4096L

// Cancellation poll cadences.
internal const val ROW_SWEEP_POLL_STRIDE: Int = 64
internal const val CLAUSE_SCAN_POLL_MASK: Int = 0xFF

// Every heuristic tuning constant of presolve, carried on PresolveConfig so lab sweeps can override
// individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
internal data class PresolveTuning(
    // Round schedule. The fixpoint is almost always reached well before; reaching this cap exits the round loop and
    // hands the partially reduced model to search.
    val maxPresolveRounds: Int = 16,
    // Share of the model that other passes must change before a pass above `PresolveTiming.FAST` runs again,
    // in addition to its observed cost/yield threshold.
    val rerunChangeFraction: Double = 0.01,
    // Caps any single elective pass to at most 1/N of remaining phase budget while N+ passes remain due; exceeding
    // interrupts that pass slice and leaves unspent budget in the pool.
    val maxPassSliceDivisor: Int = 4,
    // Outer presolve + LP-harvest loop: exits after maxPresolveHarvestRounds even if harvest still tightens;
    // maxPreProbingLpWork caps pre-probing LP component proofs (aborting early on expiry);
    // maxFruitlessPreBakeColumns stops pre-bake OBBT after that many fruitless columns.
    val maxPresolveHarvestRounds: Int = 4,
    val maxPreProbingLpWork: Long = 4_000_000L,
    val maxFruitlessPreBakeColumns: Int = 6,
    // Work units per entry of an external transform that is not matrix-native, relative to one simplex operation.
    val defaultPassBaseWorkWeight: Long = 10L,
    // Root construction and root propagation work weights.
    val rootConstructionWeight: Long = 53L,
    val rootPropagationWeight: Long = 53L,
    // Integer-variable-to-factor ratio above which affine elimination caps its wide folds.
    val underdeterminedRatio: Int = 8,
    // Matrix occurrence index: variables with more occurrences defer removal to lazy compaction instead of eager swap.
    val occurrenceEagerRemoveLimit: Int = 32,
    // Matrix row sweep: Diophantine reduction skips interior hole carving above the span cap (still tightening
    // endpoints).
    val diophantineDomainSpanCap: Long = 4096L,
    // Parallel rows work weight.
    val parallelRowsWorkWeight: Long = 10L,
    // Bake-time SAC probe budgets, in `propagate` calls. Exceeding per-variable or total budget stops probing that
    // variable or pass, marks the invocation interrupted, and keeps deductions found so far.
    val cappedProbeBudgetPerVar: Int = 256,
    val cappedProbeTotalBudget: Int = 20_000,
    val aggressiveProbeBudgetPerVar: Int = 4_096,
    val aggressiveProbeTotalBudget: Int = 250_000,
    // Bounded integer probing: depleting credit without refutations or exhausting the work cap aborts probing and
    // keeps partial deductions; each refuted value restores integerProbeCreditPerRefutation credits.
    val integerProbeInitialCredit: Int = 128,
    val integerProbeCreditPerRefutation: Int = 32,
    val integerProbeMaxWork: Long = 50_000_000L,
    // Candidates one matrix pass may examine; remaining Booleans are skipped for that pass and the cursor is synced.
    val probePassMaxCandidates: Int = 2_048,
    val implicationGraphMaxCandidates: Int = 2_048,
    // Interval probe work units per row term visited, scaled like the other source passes.
    val probeSourceWorkWeight: Long = 10L,
    // Row visits one interval probe fixpoint may spend, per row of the model; exceeding stops the fixpoint and commits
    // partial tightenings.
    val probeSourceVisitsPerRow: Long = 8L,
    // A probed real bound is kept only when it moves by more than the larger of these to prevent Zeno cycling
    // (fixed-node MINLP/QFNRA A/B scaling both by 0.1x and 10x over 2 seeds tied verdicts and objectives).
    val probeRealMinAbs: Double = 1e-9,
    val probeRealMinRel: Double = 1e-6,
    // Work units per implication edge or graph node visited, relative to one simplex operation.
    val implicationGraphWorkWeight: Long = 10L,
    // Blocked clause elimination. Exceeding the occurrence cap skips blocking on that literal; exceeding the visit cap
    // stops checking the current clause and moves to the next.
    val bceAttemptVisitCap: Int = 65_536,
    val bceOccurrenceCap: Int = 4_096,
    val bceWorkWeight: Long = 10L,
    // Bounded variable elimination. Exceeding the resolvent product, width, or pivot-work cap skips eliminating that
    // variable and continues to the next.
    val bveResolventProductCap: Int = 4_096,
    val bveResolventWidthCap: Int = 64,
    val bvePivotWorkCap: Int = 65_536,
    val bveWorkWeight: Long = 10L,
    // Original clause subsumption: clauses wider than clauseSubsumptionMaxWidth are ignored; exceeding work,
    // candidate, or literal caps interrupts the pass and keeps partial reductions.
    val clauseSubsumptionMaxWidth: Int = 8,
    val clauseSubsumptionMaxWork: Long = 1_000_000L,
    val clauseSubsumptionDefaultCandidates: Long = 100_000L,
    val clauseSubsumptionDefaultLiterals: Long = 1_000_000L,
    // XOR elimination, in `rows × pivots × words`. Past it GF(2) elimination is skipped (leaving implied root units and
    // GF(2) refutations to search); parity rows still propagate normally.
    val xorEliminationWorkCap: Long = 100_000_000L,
    // At-most-one clique merging, in simplex-operation units. The match weight is per factor visited and per
    // literal compared against a candidate clique.
    val amoMatchWorkWeight: Long = 5L,
    val amoIndexWorkPerLiteral: Long = 48L,
    val amoFootprintWorkPerLiteral: Long = 32L,
    val amoCollectWorkPerSlot: Long = 96L,
    // Dominated variables and cover column dominance: exceeding index or compare work caps returns INTERRUPTED with
    // zero or partial column pins.
    val dominanceSafetyVisitWork: Long = 8L,
    val coverDominanceMaxIndexWork: Long = 1_000_000L,
    val coverDominanceMaxCompareWork: Long = 1_000_000L,
    val coverDominanceCompareWorkPerEntry: Long = 16L,
    // Hashing or rebuilding one structural-key word, in simplex-operation units; refinement rounds measure 7k to
    // 15k words per millisecond.
    val symmetryKeyWorkWeight: Long = 24L,
    // Symmetry verification is quadratic in the group size; skipping only forgoes symmetries.
    val symmetryMaxVerifiedGroup: Int = 40,
    // Guards on the symmetry generator search: a size skip, a deterministic work budget, and bailing with what
    // was found. All are sound: every returned permutation is verified by `isAutomorphism`.
    // A factor of degree `d` and key weight `w` costs `Θ(d·w)` per refinement round, and a data-heavy
    // factor such as a wide table has `w ≫ d`.
    val symmetryGeneratorRoundCostBudget: Long = 500_000L,
    // Charged per refinement arc; a work count rather than wall-clock, so it is reproducible.
    val symmetryGeneratorWorkBudget: Int = 200_000,
    // The value-incidence scan is `O((maxValue − minValue) · numIntVars)`; exceeding skips value-symmetry breaking.
    val valueOrbitScanBudget: Long = 50_000_000L,
    // Segment starts gathered before sorting; a hole-dense model past it keeps the per-value scan.
    val valueSegmentBoundaryCap: Long = 1_000_000L,
    // Bound on summed `Factor.structuralKeyWeight` for value-symmetry verification; exceeding skips value-symmetry
    // breaking.
    val valueOrbitKeyBudget: Long = 1_000_000L,
    // Affine elimination: exceeding span, fill-in, absorb, or factor caps skips those folds or the pass; exceeding
    // fill-in budget or scan abort exits the fold loop and syncs the cursor.
    val residueDomainSpanCap: Int = 1024,
    val affineWideFillIn: Int = 64,
    val foldAbsorbCap: Int = 16,
    val affineFillInBudget: Long = 300_000L,
    val affineScanAbort: Int = 200_000,
    val affineDefaultMaxFactors: Int = 1_000_000,
    // Work units per scanned factor, tested term or folded fill-in entry, relative to one simplex operation.
    val affineWorkWeight: Long = 10L,
    // Dependent equalities: rows or totals above entry/bit caps are skipped or abort elimination; reading a row or
    // converting one coefficient to exact form uses equalityRowReadWorkWeight in simplex-operation units.
    val dependentEqualitiesMaxRowEntries: Int = 4096,
    val dependentEqualitiesMaxTotalEntries: Int = 262144,
    val dependentEqualitiesMaxBits: Int = 4096,
    val equalityRowReadWorkWeight: Long = 45L,
    // Linear sub-sum aggregation: exceeding scan work interrupts the pass; exceeding width, ratios, or scale
    // skips that candidate row or rewrite.
    val subSumMaxScanWork: Long = 1_000_000L,
    val subSumScanWorkPerTerm: Long = 8L,
    val subSumMaxSparseWidth: Int = 4096,
    val subSumMaxRatios: Int = 8,
    val subSumMaxScale: Long = 4L,
    val subSumSparseWorkPerTerm: Long = 128L,
    // Singleton inequality projection.
    val projectionWorkWeight: Long = 10L,
    // Structural reduction: every factor is charged; hook candidates also pay for their columns.
    val structuralWorkWeight: Long = 10L,
    // Comparison clause folding.
    val comparisonFoldWorkWeight: Long = 10L,
    // Work units per factor, column, term, signature entry or rewrite visit of duplicate columns.
    val duplicateColumnsWorkWeight: Long = 10L,
    // Compact factor expansion: factors exceeding these caps stay unexpanded with their native propagators.
    val compactExpansionWorkWeight: Long = 4L,
    val maxExpandedBins: Int = 64,
    val complementExpandCap: Long = 65_536L,
    val denseRegularCap: Long = 65_536L,
    // Reified global expansion.
    val reifiedExpansionWorkWeight: Long = 10L,
    // Subset domination: rows wider than subsetWidthCap are ignored; exceeding subsetVisitCap pauses and resumes
    // on the next call; reaching subsetPairCap stops further pair comparisons while remembered pairs remain active.
    val subsetWidthCap: Int = 128,
    val subsetVisitCap: Int = 65_536,
    val subsetPairCap: Int = 65_536,
    val subsetWorkWeight: Long = 10L,
) {
    init {
        validateScheduleAndBudgets()
        validateProbingAndClauses()
        validateDominanceAndSymmetry()
        validateLinearAndStructural()
    }

    private fun validateScheduleAndBudgets() {
        require(maxPresolveRounds >= 0) { "maxPresolveRounds must be non-negative" }
        require(rerunChangeFraction.isFinite() && rerunChangeFraction in 0.0..1.0) {
            "rerunChangeFraction must be in [0, 1]"
        }
        require(maxPassSliceDivisor > 0) { "maxPassSliceDivisor must be positive" }
        require(maxPresolveHarvestRounds >= 0) { "maxPresolveHarvestRounds must be non-negative" }
        require(maxPreProbingLpWork >= 0L) { "maxPreProbingLpWork must be non-negative" }
        require(maxFruitlessPreBakeColumns > 0) { "maxFruitlessPreBakeColumns must be positive" }
        require(defaultPassBaseWorkWeight > 0L) { "defaultPassBaseWorkWeight must be positive" }
        require(rootConstructionWeight > 0L) { "rootConstructionWeight must be positive" }
        require(rootPropagationWeight > 0L) { "rootPropagationWeight must be positive" }
        require(underdeterminedRatio > 0) { "underdeterminedRatio must be positive" }
        require(occurrenceEagerRemoveLimit >= 0) { "occurrenceEagerRemoveLimit must be non-negative" }
        require(diophantineDomainSpanCap >= 0L) { "diophantineDomainSpanCap must be non-negative" }
        require(parallelRowsWorkWeight > 0L) { "parallelRowsWorkWeight must be positive" }
        require(cappedProbeBudgetPerVar >= 0) { "cappedProbeBudgetPerVar must be non-negative" }
        require(cappedProbeTotalBudget >= 0) { "cappedProbeTotalBudget must be non-negative" }
        require(aggressiveProbeBudgetPerVar >= 0) { "aggressiveProbeBudgetPerVar must be non-negative" }
        require(aggressiveProbeTotalBudget >= 0) { "aggressiveProbeTotalBudget must be non-negative" }
    }

    private fun validateProbingAndClauses() {
        require(integerProbeInitialCredit >= 0) { "integerProbeInitialCredit must be non-negative" }
        require(integerProbeCreditPerRefutation >= 0) { "integerProbeCreditPerRefutation must be non-negative" }
        require(integerProbeMaxWork >= 0L) { "integerProbeMaxWork must be non-negative" }
        require(probePassMaxCandidates >= 0) { "probePassMaxCandidates must be non-negative" }
        require(implicationGraphMaxCandidates >= 0) { "implicationGraphMaxCandidates must be non-negative" }
        require(probeSourceWorkWeight > 0L) { "probeSourceWorkWeight must be positive" }
        require(probeSourceVisitsPerRow > 0L) { "probeSourceVisitsPerRow must be positive" }
        require(probeRealMinAbs.isFinite() && probeRealMinAbs >= 0.0) { "probeRealMinAbs must be non-negative" }
        require(probeRealMinRel.isFinite() && probeRealMinRel >= 0.0) { "probeRealMinRel must be non-negative" }
        require(implicationGraphWorkWeight > 0L) { "implicationGraphWorkWeight must be positive" }
        require(bceAttemptVisitCap > 0) { "bceAttemptVisitCap must be positive" }
        require(bceOccurrenceCap >= 0) { "bceOccurrenceCap must be non-negative" }
        require(bceWorkWeight > 0L) { "bceWorkWeight must be positive" }
        require(bveResolventProductCap >= 0) { "bveResolventProductCap must be non-negative" }
        require(bveResolventWidthCap >= 0) { "bveResolventWidthCap must be non-negative" }
        require(bvePivotWorkCap > 0) { "bvePivotWorkCap must be positive" }
        require(bveWorkWeight > 0L) { "bveWorkWeight must be positive" }
        require(clauseSubsumptionMaxWidth >= 0) { "clauseSubsumptionMaxWidth must be non-negative" }
        require(clauseSubsumptionMaxWork >= 0L) { "clauseSubsumptionMaxWork must be non-negative" }
        require(clauseSubsumptionDefaultCandidates >= 0L) {
            "clauseSubsumptionDefaultCandidates must be non-negative"
        }
        require(clauseSubsumptionDefaultLiterals >= 0L) { "clauseSubsumptionDefaultLiterals must be non-negative" }
        require(xorEliminationWorkCap >= 0L) { "xorEliminationWorkCap must be non-negative" }
    }

    private fun validateDominanceAndSymmetry() {
        require(amoMatchWorkWeight > 0L) { "amoMatchWorkWeight must be positive" }
        require(amoIndexWorkPerLiteral > 0L) { "amoIndexWorkPerLiteral must be positive" }
        require(amoFootprintWorkPerLiteral > 0L) { "amoFootprintWorkPerLiteral must be positive" }
        require(amoCollectWorkPerSlot > 0L) { "amoCollectWorkPerSlot must be positive" }
        require(dominanceSafetyVisitWork > 0L) { "dominanceSafetyVisitWork must be positive" }
        require(coverDominanceMaxIndexWork >= 0L) { "coverDominanceMaxIndexWork must be non-negative" }
        require(coverDominanceMaxCompareWork >= 0L) { "coverDominanceMaxCompareWork must be non-negative" }
        require(coverDominanceCompareWorkPerEntry > 0L) { "coverDominanceCompareWorkPerEntry must be positive" }
        require(symmetryKeyWorkWeight > 0L) { "symmetryKeyWorkWeight must be positive" }
        require(symmetryMaxVerifiedGroup >= 0) { "symmetryMaxVerifiedGroup must be non-negative" }
        require(symmetryGeneratorRoundCostBudget >= 0L) { "symmetryGeneratorRoundCostBudget must be non-negative" }
        require(symmetryGeneratorWorkBudget >= 0) { "symmetryGeneratorWorkBudget must be non-negative" }
        require(valueOrbitScanBudget >= 0L) { "valueOrbitScanBudget must be non-negative" }
        require(valueSegmentBoundaryCap >= 0L) { "valueSegmentBoundaryCap must be non-negative" }
        require(valueOrbitKeyBudget >= 0L) { "valueOrbitKeyBudget must be non-negative" }
    }

    private fun validateLinearAndStructural() {
        require(residueDomainSpanCap >= 0) { "residueDomainSpanCap must be non-negative" }
        require(affineWideFillIn >= 0) { "affineWideFillIn must be non-negative" }
        require(foldAbsorbCap >= 0) { "foldAbsorbCap must be non-negative" }
        require(affineFillInBudget >= 0L) { "affineFillInBudget must be non-negative" }
        require(affineScanAbort >= 0) { "affineScanAbort must be non-negative" }
        require(affineDefaultMaxFactors >= 0) { "affineDefaultMaxFactors must be non-negative" }
        require(affineWorkWeight > 0L) { "affineWorkWeight must be positive" }
        require(dependentEqualitiesMaxRowEntries > 0) { "dependentEqualitiesMaxRowEntries must be positive" }
        require(dependentEqualitiesMaxTotalEntries > 0) { "dependentEqualitiesMaxTotalEntries must be positive" }
        require(dependentEqualitiesMaxBits > 0) { "dependentEqualitiesMaxBits must be positive" }
        require(equalityRowReadWorkWeight > 0L) { "equalityRowReadWorkWeight must be positive" }
        require(subSumMaxScanWork >= 0L) { "subSumMaxScanWork must be non-negative" }
        require(subSumScanWorkPerTerm > 0L) { "subSumScanWorkPerTerm must be positive" }
        require(subSumMaxSparseWidth >= 0) { "subSumMaxSparseWidth must be non-negative" }
        require(subSumMaxRatios > 0) { "subSumMaxRatios must be positive" }
        require(subSumMaxScale > 0L) { "subSumMaxScale must be positive" }
        require(subSumSparseWorkPerTerm > 0L) { "subSumSparseWorkPerTerm must be positive" }
        require(projectionWorkWeight > 0L) { "projectionWorkWeight must be positive" }
        require(structuralWorkWeight > 0L) { "structuralWorkWeight must be positive" }
        require(comparisonFoldWorkWeight > 0L) { "comparisonFoldWorkWeight must be positive" }
        require(duplicateColumnsWorkWeight > 0L) { "duplicateColumnsWorkWeight must be positive" }
        require(compactExpansionWorkWeight > 0L) { "compactExpansionWorkWeight must be positive" }
        require(maxExpandedBins >= 0) { "maxExpandedBins must be non-negative" }
        require(complementExpandCap >= 0L) { "complementExpandCap must be non-negative" }
        require(denseRegularCap >= 0L) { "denseRegularCap must be non-negative" }
        require(reifiedExpansionWorkWeight > 0L) { "reifiedExpansionWorkWeight must be positive" }
        require(subsetWidthCap >= 0) { "subsetWidthCap must be non-negative" }
        require(subsetVisitCap > 0) { "subsetVisitCap must be positive" }
        require(subsetPairCap >= 0) { "subsetPairCap must be non-negative" }
        require(subsetWorkWeight > 0L) { "subsetWorkWeight must be positive" }
    }

    companion object {
        val DEFAULT = PresolveTuning()
    }
}
