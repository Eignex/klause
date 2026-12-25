package com.eignex.klause.solver.source

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.PipelineConfigException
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
                "bnb.rounding-heuristic-cadence=4",
                "bnb.default-pseudocost=2.5",
                "bnb.pseudocost-score-floor=1e-5",
                "bnb.node-lp-compact-retired-rows=64",
                "bnb.spatial-max-lp-bits=2048",
                "bnb.spatial-max-propagation-steps=1024",
                "bnb.spatial-max-exact-propagation-steps=64",
                "bnb.spatial-min-improvement=0.0",
                "bnb.spatial-min-exact-improvement=1e-3",
                "bnb.polish-max-rounds=0",
                "bnb.polish-max-iterations=0",
                "bnb.polish-required-decrease=0.75",
                "bnb.polish-gradient-decrease=1e-6",
                "bnb.polish-initial-entries=64",
                "bnb.polish-initial-rows=32",
                "bnb.polish-entries-per-charge=8",
                "bnb.max-guard-coefficient=25000",
                "bnb.frontier-refutation-max-entries=16",
                "bnb.frontier-refutation-max-work=0",
                "bnb.max-retained-coverage-bytes=1048576",
            ),
        )

        val expected = BnbTuning(
            aggressiveRootCutRounds = 0,
            rootCutSliceFraction = 1.0,
            roundingHeuristicCadence = 4L,
            defaultPseudocost = 2.5,
            pseudocostScoreFloor = 1e-5,
            nodeLpCompactRetiredRows = 64,
            spatialMaxLpBits = 2048,
            spatialMaxPropagationSteps = 1024,
            spatialMaxExactPropagationSteps = 64,
            spatialMinImprovement = 0.0,
            spatialMinExactImprovement = 1e-3,
            polishMaxRounds = 0,
            polishMaxIterations = 0,
            polishRequiredDecrease = 0.75,
            polishGradientDecrease = 1e-6,
            polishInitialEntries = 64,
            polishInitialRows = 32,
            polishEntriesPerCharge = 8,
            maxGuardCoefficient = 25_000L,
            frontierRefutationMaxEntries = 16,
            frontierRefutationMaxWork = 0L,
            maxRetainedCoverageBytes = 1_048_576L,
        )
        assertEquals(expected, parsed.bnb)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `parsing presolve tuning keys should update only the overridden fields`() {
        val parsed = EngineTuning.parse(
            listOf(
                "presolve.max-presolve-rounds=12",
                "presolve.rerun-change-fraction=0.05",
                "presolve.probe-real-min-abs=1e-4",
                "presolve.diophantine-domain-span-cap=32",
                "presolve.dependent-equalities-max-row-entries=128",
                "presolve.subset-width-cap=16",
            ),
        )

        val expected = PresolveTuning.DEFAULT.copy(
            maxPresolveRounds = 12,
            rerunChangeFraction = 0.05,
            probeRealMinAbs = 1e-4,
            diophantineDomainSpanCap = 32L,
            dependentEqualitiesMaxRowEntries = 128,
            subsetWidthCap = 16,
        )
        assertEquals(expected, parsed.presolve)
        assertEquals(BnbTuning.DEFAULT, parsed.bnb)
        assertFalse(parsed.isDefault)
    }

    @Test
    fun `malformed tuning overrides should be rejected strictly`() {
        val malformed = listOf(
            "",
            "bnb.default-pseudocost",
            "=1",
            "bnb.default-pseudocost=",
            "default-pseudocost=1",
            ".default-pseudocost=1",
            "bnb.=1",
            "bnb.a.b=1",
            " bnb.default-pseudocost=1",
            "bnb.default-pseudocost= 1",
            "bnb.default-pseudocost=1 ",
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
            EngineTuning.parse(listOf("unknown.default-pseudocost=1.0"))
        }
        assertFailsWith<PipelineConfigException> {
            EngineTuning.parse(listOf("BNB.default-pseudocost=1.0"))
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
            "bnb.rounding-heuristic-cadence=0",
            "bnb.default-pseudocost=0.0",
            "bnb.default-pseudocost=-1.0",
            "bnb.default-pseudocost=-Infinity",
            "bnb.pseudocost-score-floor=0.0",
            "bnb.node-lp-compact-retired-rows=0",
            "bnb.spatial-max-lp-bits=0",
            "bnb.spatial-max-propagation-steps=0",
            "bnb.spatial-max-exact-propagation-steps=0",
            "bnb.spatial-min-improvement=-1e-9",
            "bnb.spatial-min-exact-improvement=-1e-4",
            "bnb.polish-max-rounds=-1",
            "bnb.polish-max-iterations=-1",
            "bnb.polish-required-decrease=0.0",
            "bnb.polish-required-decrease=1.5",
            "bnb.polish-gradient-decrease=0.0",
            "bnb.polish-gradient-decrease=1.0",
            "bnb.polish-initial-entries=0",
            "bnb.polish-initial-rows=0",
            "bnb.polish-entries-per-charge=0",
            "bnb.max-guard-coefficient=0",
            "bnb.frontier-refutation-max-entries=0",
            "bnb.frontier-refutation-max-work=-1",
            "bnb.max-retained-coverage-bytes=0",
            "presolve.max-presolve-rounds=-1",
            "presolve.rerun-change-fraction=-0.01",
            "presolve.rerun-change-fraction=1.5",
            "presolve.probe-real-min-abs=-1e-9",
            "presolve.probe-real-min-rel=NaN",
            "presolve.diophantine-domain-span-cap=-1",
            "presolve.dependent-equalities-max-row-entries=0",
            "presolve.subset-visit-cap=0",
            "presolve.sub-sum-max-scale=0",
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
        val base = ExecutionOptions.parse(listOf("seed=7")).withTuning(listOf("bnb.default-pseudocost=3.0"))

        val numerical = base.withNumericalCompletion()
        val stripped = base.without(ExecutionOption.seed)
        val mergedLeft = base.overriddenBy(ExecutionOptions(ExecutionOption.arms(4)))
        val mergedRight = ExecutionOptions(ExecutionOption.arms(4)).overriddenBy(base)

        assertEquals(3.0, numerical.tuning.bnb.defaultPseudocost)
        assertEquals(3.0, stripped.tuning.bnb.defaultPseudocost)
        assertEquals(3.0, mergedLeft.tuning.bnb.defaultPseudocost)
        assertEquals(3.0, mergedRight.tuning.bnb.defaultPseudocost)
        assertTrue(
            ExecutionOption.entries.none {
                it.id.startsWith("bnb.") || it.id.startsWith("presolve.") || it.id == "tune"
            },
        )
    }
}
