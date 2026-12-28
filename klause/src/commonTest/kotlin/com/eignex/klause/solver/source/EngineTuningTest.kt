package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParamOverrides
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.relaxation.LpRelaxationTuning
import com.eignex.klause.portfolio.PortfolioTuning
import com.eignex.klause.presolve.PresolveTuning
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class EngineTuningTest {
    @Test
    fun `empty overrides should produce default engine tuning`() {
        val parsed = EngineTuning.parse(emptyList())

        assertEquals(EngineTuning.DEFAULT, parsed)
        assertTrue(parsed.isDefault)
    }

    @Test
    fun `parsing every bnb tuning key should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "bnb.aggressive-root-cut-rounds=0",
                "bnb.root-cut-slice-fraction=1.0",
                "bnb.rounding-heuristic-full-depth=2",
                "bnb.rounding-heuristic-cadence=4",
                "bnb.node-lp-compact-retired-rows=64",
                "bnb.probe-side-node-iteration-factor=3",
                "bnb.probe-min-iterations-per-side=12",
                "bnb.probe-node-budget-divisor=6",
                "bnb.spatial-node-lp-pivot-factor=25",
                "bnb.spatial-node-lp-pivot-base=100",
                "bnb.spatial-node-lp-max-restarts=3",
                "bnb.spatial-max-lp-bits=2048",
                "bnb.spatial-exact-rounding-bits=24",
                "bnb.spatial-max-propagation-steps=1024",
                "bnb.spatial-max-exact-propagation-steps=64",
                "bnb.spatial-min-improvement=0.0",
                "bnb.polish-max-rounds=0",
                "bnb.polish-max-iterations=0",
                "bnb.polish-required-decrease=0.75",
                "bnb.max-guard-coefficient=25000",
                "bnb.frontier-refutation-max-entries=16",
                "bnb.frontier-refutation-work-divisor=16",
                "bnb.compact-refutation-max-depth=16",
                "bnb.compact-refutation-max-visited=64",
            ),
        )

        val expected = BnbTuning(
            aggressiveRootCutRounds = 0,
            rootCutSliceFraction = 1.0,
            roundingHeuristicFullDepth = 2,
            roundingHeuristicCadence = 4L,
            nodeLpCompactRetiredRows = 64,
            probeSideNodeIterationFactor = 3,
            probeMinIterationsPerSide = 12,
            probeNodeBudgetDivisor = 6,
            spatialNodeLpPivotFactor = 25,
            spatialNodeLpPivotBase = 100,
            spatialNodeLpMaxRestarts = 3,
            spatialMaxLpBits = 2048,
            spatialExactRoundingBits = 24,
            spatialMaxPropagationSteps = 1024,
            spatialMaxExactPropagationSteps = 64,
            spatialMinImprovement = 0.0,
            polishMaxRounds = 0,
            polishMaxIterations = 0,
            polishRequiredDecrease = 0.75,
            maxGuardCoefficient = 25_000L,
            frontierRefutationMaxEntries = 16,
            frontierRefutationWorkDivisor = 16L,
            compactRefutationMaxDepth = 16,
            compactRefutationMaxVisited = 64,
        )
        assertEquals(expected, parsed.bnb)
        assertEquals(24, parsed.bnb.spatialExactCutAnchorMaxBits)
        assertEquals(48, parsed.bnb.spatialExactBoundMaxBits)
        assertEquals(24, BNB_TUNING_SCHEMA.keys.size)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing presolve tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "presolve.max-presolve-rounds=12",
                "presolve.abort-fraction=0.01",
                "presolve.rerun-change-fraction=0.05",
                "presolve.max-non-shrinking-rounds=3",
                "presolve.fast-pass-cooldown-divisor=4",
                "presolve.domain-carve-span-cap=32",
                "presolve.probe-per-var=16",
                "presolve.probe-total=200",
                "presolve.pre-probing-lp-budget-divisor=8",
                "presolve.integer-probe-budget-divisor=4",
                "presolve.compact-expansion-table-cap=1024",
            ),
        )

        val expected = PresolveTuning.DEFAULT.copy(
            maxPresolveRounds = 12,
            abortFraction = 0.01,
            rerunChangeFraction = 0.05,
            maxNonShrinkingRounds = 3,
            fastPassCooldownDivisor = 4,
            domainCarveSpanCap = 32L,
            probeBudgetPerVar = 16,
            probeTotalBudget = 200,
            preProbingLpBudgetDivisor = 8L,
            integerProbeBudgetDivisor = 4L,
            compactExpansionTableCap = 1024L,
        )
        assertEquals(expected, parsed.presolve)
        assertEquals(23, PRESOLVE_TUNING_SCHEMA.keys.size)
        assertEquals(8L, parsed.presolve.residueDomainSpanCap)
        assertEquals(1024L, PresolveTuning.DEFAULT.residueDomainSpanCap)
        assertEquals(BnbTuning.DEFAULT, parsed.bnb)
        assertEquals(LocalSearchTuning.DEFAULT, parsed.localSearch)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing localsearch tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "localsearch.implied-factor-initial-weight=0.25",
                "localsearch.schedule-window=65536",
                "localsearch.wide-domain-draws=8",
                "localsearch.repair-max-choice-values=16",
                "localsearch.default-violated-sample=2",
                "localsearch.objective-seed-max-step=512",
            ),
        )

        val expected = LocalSearchTuning.DEFAULT.copy(
            impliedFactorInitialWeight = 0.25,
            scheduleWindow = 65_536L,
            wideDomainDraws = 8,
            repairMaxChoiceValues = 16L,
            defaultViolatedSample = 2,
            objectiveSeedMaxStep = 512,
        )
        assertEquals(expected, parsed.localSearch)
        assertEquals(BnbTuning.DEFAULT, parsed.bnb)
        assertEquals(PresolveTuning.DEFAULT, parsed.presolve)
        assertEquals(BacktrackTuning.DEFAULT, parsed.backtrack)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing backtrack tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "backtrack.learned-reduction-interval=500",
                "backtrack.root-literal-limit=4096",
                "backtrack.parity-max-bytes=2097152",
                "backtrack.lp-verify-work-divisor=50",
                "backtrack.clause-primal-initial-work=1024",
                "backtrack.clause-primal-work-divisor=4",
                "backtrack.lp-guidance-max-candidates=2048",
                "backtrack.lb-tree-budget=128",
                "backtrack.pump-rounds=10",
                "backtrack.regression-prop-squash=8.0",
                "backtrack.regression-activity-decay=0.9",
                "backtrack.learned-memory-work=1024",
                "backtrack.vivify-batch=64",
                "backtrack.inprocessing-work=5000",
                "backtrack.arithmetic-learning-work=16384",
            ),
        )

        val expected = BacktrackTuning.DEFAULT.copy(
            learnedReductionInterval = 500L,
            rootLiteralLimit = 4096,
            parityMaxBytes = 2_097_152L,
            lpVerifyWorkDivisor = 50L,
            clausePrimalInitialWork = 1024L,
            clausePrimalWorkDivisor = 4L,
            lpGuidanceMaxCandidates = 2048,
            lbTreeBudget = 128L,
            pumpRounds = 10,
            regressionPropSquash = 8.0,
            regressionActivityDecay = 0.9,
            paramOverrides = BacktrackParamOverrides(
                learnedMemoryWork = 1024L,
                vivifyBatch = 64,
                inprocessingWork = 5000L,
                arithmeticLearningWork = 16_384L,
            ),
        )
        assertEquals(expected, parsed.backtrack)
        assertEquals(51, BACKTRACK_TUNING_SCHEMA.keys.size)
        assertEquals(BnbTuning.DEFAULT, parsed.bnb)
        assertEquals(PresolveTuning.DEFAULT, parsed.presolve)
        assertEquals(LocalSearchTuning.DEFAULT, parsed.localSearch)
        assertEquals(LpEngineTuning.DEFAULT, parsed.lpEngine)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing portfolio tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "portfolio.slice-work=2000",
                "portfolio.slice-max-work=20000",
                "portfolio.slice-growth=2.0",
                "portfolio.phase-retention=0.5",
                "portfolio.reseed-stale-threshold=5",
                "portfolio.companion-active-ms=7000",
            ),
        )

        assertEquals(
            PortfolioTuning(
                sliceWork = 2_000L,
                maxSliceWork = 20_000L,
                sliceGrowth = 2.0,
                phaseRetention = 0.5,
                reseedStaleThreshold = 5,
                companionActiveMillis = 7_000L,
            ),
            parsed.portfolio,
        )
        assertEquals(6, PORTFOLIO_TUNING_SCHEMA.keys.size)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing lp engine tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "lp.default-refactor-update-limit=100",
                "lp.refactor-relative-residual-tolerance=1e-7",
                "lp.min-crash-pivot-ratio=0.05",
                "lp.primal-refresh-interval=64",
                "lp.dse-min-weight=1e-5",
                "lp.dual-pivot-row-dense-ratio=0.75",
                "lp.artificial-bound-floor=1e5",
                "lp.artificial-bound-ceiling=1e8",
                "lp.perturbation-max-rounds=2",
                "lp.tableau-min-violation=1e-4",
                "lp.max-tableau-cut-divisors=32",
                "lp.cleanup-pivots=200",
                "lp.exact-dual-budget-fraction=0.1",
                "lp.reconstruction-max-denominator=1024",
                "lp.reconstruction-floor-bits=16",
                "lp.default-dual-scale-bits=24",
                "lp.max-unadmitted-component-owners=64",
            ),
        )

        val expected = LpEngineTuning.DEFAULT.copy(
            defaultRefactorUpdateLimit = 100,
            refactorRelativeResidualTolerance = 1e-7,
            minCrashPivotRatio = 0.05,
            primalRefreshInterval = 64,
            dseMinWeight = 1e-5,
            dualPivotRowDenseRatio = 0.75,
            artificialBoundFloor = 1e5,
            artificialBoundCeiling = 1e8,
            perturbationMaxRounds = 2,
            tableauMinViolation = 1e-4,
            maxTableauCutDivisors = 32,
            cleanupPivots = 200,
            exactDualBudgetFraction = 0.1,
            reconstructionMaxDenominator = 1024L,
            reconstructionFloorBits = 16,
            defaultDualScaleBits = 24,
            maxUnadmittedComponentOwners = 64,
        )
        assertEquals(expected, parsed.lpEngine)
        assertEquals(BnbTuning.DEFAULT, parsed.bnb)
        assertEquals(PresolveTuning.DEFAULT, parsed.presolve)
        assertEquals(LocalSearchTuning.DEFAULT, parsed.localSearch)
        assertEquals(BacktrackTuning.DEFAULT, parsed.backtrack)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing model facing lp tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "lp.fbbt-max-passes=8",
                "lp.max-refutation-rounds=32",
                "lp.source-lp-work-quantum=10000000",
                "lp.source-lp-operations=12",
                "lp.ladder-warmup=32",
                "lp.ladder-reprobe-base=16",
                "lp.ladder-reprobe-max=1024",
                "lp.min-node-work-ops=5000",
                "lp.max-node-work-ops=50000000",
                "lp.initial-node-work-ops=500000",
                "lp.work-budget-degenerate-share=0.4",
                "lp.gated-update-limit=200",
                "lp.shave-max-iters=32",
                "lp.obbt-max-vars=32",
                "lp.lp-harvest-max-relaxation-cost=100000",
                "lp.cut-pool-max-cuts=1024",
                "lp.cut-pool-min-orthogonality=0.1",
                "lp.cut-activity-decay=0.75",
                "lp.max-cover-lift-capacity=2048",
                "lp.default-root-cut-rounds=4",
                "lp.max-root-cuts-per-round=16",
                "lp.max-root-cuts=64",
                "lp.min-cut-efficacy=1e-4",
                "lp.model-cut-min-fractional-part=1e-4",
                "lp.hull-compact-max-columns=512",
                "lp.hull-expanded-max-columns=2048",
                "lp.max-ti-horizon=256",
                "lp.makespan-link-rounds=32",
            ),
        )

        val expected = LpTuning.DEFAULT.copy(
            fbbtMaxPasses = 8,
            maxRefutationRounds = 32,
            sourceLpWorkQuantum = 10_000_000L,
            sourceLpMaxOperations = 12,
            bounding = LpBoundingTuning.DEFAULT.copy(
                ladderWarmup = 32,
                ladderReprobeBase = 16,
                ladderReprobeMax = 1024,
                minNodeWorkOps = 5_000L,
                maxNodeWorkOps = 50_000_000L,
                initialNodeWorkOps = 500_000L,
                workBudgetDegenerateShare = 0.4,
                gatedUpdateLimit = 200,
                shaveMaxIters = 32,
                obbtMaxVars = 32,
                lpHarvestMaxRelaxationCost = 100_000L,
            ),
            cut = CutTuning.DEFAULT.copy(
                cutPoolMaxCuts = 1024,
                cutPoolMinOrthogonality = 0.1,
                cutActivityDecay = 0.75,
                maxCoverLiftCapacity = 2048L,
                defaultRootCutRounds = 4,
                maxRootCutsPerRound = 16,
                maxRootCuts = 64,
                minCutEfficacy = 1e-4,
                modelCutMinFractionalPart = 1e-4,
            ),
            relaxation = LpRelaxationTuning.DEFAULT.copy(
                hullCompactMaxColumns = 512,
                hullExpandedMaxColumns = 2048,
                maxTiHorizon = 256,
                makespanLinkRounds = 32L,
            ),
        )
        assertEquals(expected, parsed.lp)
        assertEquals(64, parsed.lp.obbtMaxSideSolves)
        assertEquals(8, parsed.lp.bounding.minQueryPreparationNodes)
        assertEquals(1024, parsed.lp.bounding.maxQueryDelay)
        assertEquals(0.9, parsed.lp.cut.modelCutMaxCosine, 1e-12)
        assertEquals(LpEngineTuning.DEFAULT, parsed.lpEngine)
        assertEquals(122, LP_TUNING_SCHEMA.keys.size)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `cross field lp tuning violations should be rejected`() {
        val invalidPairs = listOf(
            listOf("lp.artificial-bound-floor=1e8", "lp.artificial-bound-ceiling=1e5"),
            listOf("lp.min-node-work-ops=5000000", "lp.max-node-work-ops=1000000"),
            listOf("lp.min-node-work-ops=50000", "lp.initial-node-work-ops=10000"),
            listOf("lp.max-node-work-ops=500000", "lp.initial-node-work-ops=1000000"),
            listOf("lp.ladder-reprobe-base=128", "lp.ladder-reprobe-max=64"),
            listOf("lp.max-root-cuts=16", "lp.max-root-cuts-per-round=32"),
            listOf("portfolio.slice-work=10000", "portfolio.slice-max-work=5000"),
        )
        for (pair in invalidPairs) {
            assertFailsWith<PipelineConfigException>("expected failure for $pair") {
                EngineTuning.parse(pair)
            }
        }
    }

    @Test
    fun `consolidated lp cut tuning keys should be rejected as unknown`() {
        val removedKeys = listOf(
            "lp.cut-pool-rounds=4",
            "lp.separator-work-limit=500000",
            "lp.model-cut-work-limit=250000",
            "lp.root-cut-round-work-limit=400000",
        )
        for (entry in removedKeys) {
            assertFailsWith<PipelineConfigException>("expected unknown key failure for $entry") {
                EngineTuning.parse(listOf(entry))
            }
        }
    }

    @Test
    fun `consolidated presolve tuning keys should be rejected as unknown`() {
        val removedKeys = listOf(
            "presolve.capped-probe-budget-per-var=128",
            "presolve.capped-probe-total-budget=10000",
            "presolve.aggressive-probe-budget-per-var=2048",
            "presolve.aggressive-probe-total-budget=100000",
            "presolve.diophantine-domain-span-cap=4096",
            "presolve.residue-domain-span-cap=1024",
            "presolve.complement-expand-cap=65536",
            "presolve.dense-regular-cap=65536",
        )
        for (entry in removedKeys) {
            assertFailsWith<PipelineConfigException>("expected unknown key failure for $entry") {
                EngineTuning.parse(listOf(entry))
            }
        }
    }

    @Test
    fun `consolidated bnb and backtrack tuning keys should be rejected as unknown`() {
        val removedKeys = listOf(
            "bnb.default-pseudocost=1.0",
            "bnb.pseudocost-score-floor=1e-6",
            "bnb.spatial-exact-cut-anchor-max-bits=32",
            "bnb.spatial-exact-bound-max-bits=64",
            "bnb.spatial-min-exact-improvement=1e-4",
            "bnb.polish-gradient-decrease=1e-8",
            "bnb.polish-initial-entries=32",
            "bnb.polish-initial-rows=16",
            "bnb.polish-entries-per-charge=16",
            "bnb.frontier-refutation-max-work=160000",
            "bnb.frontier-refutation-max-verify-steps=4096",
            "bnb.frontier-refutation-max-verify-polls=4096",
            "backtrack.learned-first-reduction-conflicts=300",
            "backtrack.learned-reduction-interval-increment=300",
            "backtrack.parity-max-scratch-bytes=4194304",
            "backtrack.parity-max-attach-bytes=4194304",
            "backtrack.lp-verify-budget-millis=100",
            "backtrack.lp-branch-min-score=1e-9",
            "backtrack.lp-branch-scan-cap=8192",
            "backtrack.directional-history-max-candidates=8192",
            "backtrack.checked-history-max-work=125000",
        )
        for (entry in removedKeys) {
            assertFailsWith<PipelineConfigException>("expected unknown key failure for $entry") {
                EngineTuning.parse(listOf(entry))
            }
        }
    }

    @Test
    fun `malformed tuning overrides should be rejected strictly`() {
        val malformed = listOf(
            "",
            "bnb.polish-max-rounds",
            "=1",
            "bnb.polish-max-rounds=",
            "polish-max-rounds=1",
            ".polish-max-rounds=1",
            "bnb.=1",
            "bnb.a.b=1",
            " bnb.polish-max-rounds=1",
            "bnb.polish-max-rounds= 1",
            "bnb.polish-max-rounds=1 ",
        )
        for (entry in malformed) {
            assertFailsWith<PipelineConfigException>("expected failure for `$entry`") {
                EngineTuning.parse(listOf(entry))
            }
        }
    }

    @Test
    fun `unknown engine or unknown key should be rejected strictly`() {
        assertFailsWith<PipelineConfigException> {
            EngineTuning.parse(listOf("unknown.polish-max-rounds=1"))
        }
        assertFailsWith<PipelineConfigException> {
            EngineTuning.parse(listOf("BNB.polish-max-rounds=1"))
        }
        assertFailsWith<PipelineConfigException> {
            EngineTuning.parse(listOf("bnb.not-a-real-key=1"))
        }
    }

    @Test
    fun `invalid types and out of range values should be rejected strictly`() {
        val invalid = listOf(
            "bnb.aggressive-root-cut-rounds=-1",
            "bnb.aggressive-root-cut-rounds=1.5",
            "bnb.aggressive-root-cut-rounds=abc",
            "bnb.root-cut-slice-fraction=0.0",
            "bnb.root-cut-slice-fraction=1.01",
            "bnb.root-cut-slice-fraction=NaN",
            "bnb.root-cut-slice-fraction=Infinity",
            "bnb.rounding-heuristic-full-depth=-1",
            "bnb.rounding-heuristic-cadence=0",
            "bnb.node-lp-compact-retired-rows=0",
            "bnb.spatial-max-lp-bits=0",
            "bnb.spatial-exact-rounding-bits=0",
            "bnb.spatial-exact-rounding-bits=63",
            "bnb.spatial-max-propagation-steps=0",
            "bnb.spatial-max-exact-propagation-steps=0",
            "bnb.spatial-min-improvement=-1e-9",
            "bnb.polish-max-rounds=-1",
            "bnb.polish-max-iterations=-1",
            "bnb.polish-required-decrease=0.0",
            "bnb.polish-required-decrease=1.5",
            "bnb.max-guard-coefficient=0",
            "bnb.frontier-refutation-max-entries=0",
            "bnb.frontier-refutation-work-divisor=0",
            "bnb.compact-refutation-max-depth=0",
            "bnb.compact-refutation-max-visited=0",
            "presolve.max-presolve-rounds=-1",
            "presolve.rerun-change-fraction=-0.01",
            "presolve.rerun-change-fraction=1.5",
            "presolve.max-non-shrinking-rounds=0",
            "presolve.fast-pass-cooldown-divisor=0",
            "presolve.domain-carve-span-cap=-1",
            "presolve.pre-probing-lp-budget-divisor=0",
            "presolve.integer-probe-budget-divisor=0",
            "presolve.sub-sum-max-scale=0",
            "presolve.compact-expansion-table-cap=-1",
            "localsearch.implied-factor-initial-weight=0.0",
            "localsearch.schedule-window=0",
            "localsearch.anchored-draw-bits=62",
            "localsearch.repair-max-choice-values=0",
            "localsearch.real-move-step-ratio=1.0",
            "localsearch.default-violated-sample=0",
            "backtrack.learned-cap-admission-divisor=0",
            "backtrack.learned-reduction-interval=0",
            "backtrack.learned-idle-retired-per-mille=1001",
            "backtrack.root-literal-limit=0",
            "backtrack.parity-max-bytes=-1",
            "backtrack.lp-verify-work-divisor=0",
            "backtrack.clause-primal-work-divisor=0",
            "backtrack.lp-guidance-max-candidates=-1",
            "backtrack.root-crash-work-limit=0",
            "backtrack.checked-history-work-share=0",
            "backtrack.pump-min-flip=0",
            "backtrack.regression-prop-squash=0.0",
            "backtrack.regression-activity-decay=0.0",
            "backtrack.regression-activity-decay=1.01",
            "lp.max-simplex-restarts=-1",
            "lp.default-refactor-update-limit=0",
            "lp.refactor-relative-residual-tolerance=0.0",
            "lp.min-crash-pivot-ratio=0.0",
            "lp.min-crash-pivot-ratio=1.01",
            "lp.dse-max-density=1.01",
            "lp.artificial-bound-factor=1.0",
            "lp.perturbation-max-heal-ratio=0.0",
            "lp.exact-dual-budget-fraction=0.0",
            "lp.exact-dual-budget-fraction=1.01",
            "lp.reconstruction-floor-bits=0",
            "lp.reconstruction-floor-bits=61",
            "lp.default-dual-scale-bits=-1",
            "lp.default-dual-scale-bits=41",
            "lp.max-unadmitted-component-owners=0",
            "lp.hull-compact-max-columns=-1",
            "lp.hull-expanded-max-columns=-1",
            "lp.obbt-neighborhood-rows=0",
            "lp.max-refutation-row-terms=0",
            "lp.source-lp-work-quantum=0",
            "lp.ladder-warmup=0",
            "lp.work-budget-degenerate-share=1.5",
            "lp.gated-update-limit=0",
            "lp.min-row-generation-batch=0",
            "lp.cut-pool-min-orthogonality=1.5",
            "lp.cut-activity-decay=0.0",
            "lp.cut-activity-decay=1.5",
            "lp.cut-pool-max-consecutive-inactive=0",
            "lp.model-cut-max-int-coeff=0",
            "lp.model-cut-max-exact-bits=0",
            "lp.min-cut-efficacy=-0.1",
            "lp.model-cut-min-fractional-part=0.0",
            "lp.model-cut-min-fractional-part=0.5",
            "lp.min-makespan-cover=0",
            "lp.makespan-link-rounds=-1",
        )
        for (entry in invalid) {
            assertFailsWith<PipelineConfigException>("expected failure for `$entry`") {
                EngineTuning.parse(listOf(entry))
            }
        }
    }

    @Test
    fun `duplicate tuning keys should be rejected`() {
        assertFailsWith<PipelineConfigException> {
            EngineTuning.parse(listOf("bnb.polish-max-rounds=4", "bnb.polish-max-rounds=4"))
        }
        assertFailsWith<PipelineConfigException> {
            EngineTuning.parse(listOf("bnb.polish-max-rounds=4", "bnb.polish-max-rounds=8"))
        }
        assertFailsWith<PipelineConfigException> {
            ExecutionOptions().withTuning(listOf("bnb.polish-max-rounds=4"))
                .withTuning(listOf("bnb.polish-max-rounds=8"))
        }
    }

    @Test
    fun `execution options should preserve tuning across derived copies and stay out of public options`() {
        val base = ExecutionOptions.parse(listOf("seed=7")).withTuning(listOf("bnb.polish-max-rounds=6"))

        val stripped = base.without(ExecutionOption.seed)
        val mergedLeft = base.overriddenBy(ExecutionOptions(ExecutionOption.arms(4)))
        val mergedRight = ExecutionOptions(ExecutionOption.arms(4)).overriddenBy(base)

        assertEquals(6, stripped.tuning.bnb.polishMaxRounds)
        assertEquals(6, mergedLeft.tuning.bnb.polishMaxRounds)
        assertEquals(6, mergedRight.tuning.bnb.polishMaxRounds)
        assertTrue(
            ExecutionOption.entries.none {
                it.id.startsWith("bnb.") ||
                    it.id.startsWith("presolve.") ||
                    it.id.startsWith("localsearch.") ||
                    it.id.startsWith("backtrack.") ||
                    it.id.startsWith("lp.") ||
                    it.id.startsWith("portfolio.") ||
                    it.id == "tune"
            },
        )
    }
}
