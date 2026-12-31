package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.portfolio.PortfolioTuning
import com.eignex.klause.presolve.PresolveTuning
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class EngineTuningTest {
    @Test
    fun `spatial rounding should set the precision of anchors and bounds`() {
        val parsed = EngineTuning.parse(listOf("bnb.spatial-exact-rounding-bits=24"))

        assertEquals(24, parsed.bnb.spatialExactCutAnchorMaxBits)
        assertEquals(48, parsed.bnb.spatialExactBoundMaxBits)
    }

    @Test
    fun `residue carving should use a quarter of the configured span`() {
        val parsed = EngineTuning.parse(listOf("presolve.domain-carve-span-cap=32"))

        assertEquals(8L, parsed.presolve.residueDomainSpanCap)
    }

    @Test
    fun `backtrack edits should preserve the other settings of the selected arm`() {
        val arm = BacktrackParams(randomSeed = 42L)
        val parsed = EngineTuning.parse(
            listOf(
                "backtrack.learned-memory-work=1024",
                "backtrack.vivify-batch=64",
                "backtrack.inprocessing-work=5000",
                "backtrack.arithmetic-learning-work=16384",
            ),
        )

        assertEquals(
            arm.copy(
                learnedMemoryWork = 1024L,
                vivifyBatch = 64,
                inprocessingWork = 5000L,
                arithmeticLearningWork = 16_384L,
            ),
            parsed.backtrack.applyParamEdits(arm),
        )
    }

    @Test
    fun `nested LP overrides should compose when deriving query and cut limits`() {
        val parsed = EngineTuning.parse(
            listOf(
                "lp.ladder-warmup=32",
                "lp.obbt-max-vars=32",
                "lp.cut-pool-min-orthogonality=0.1",
            ),
        )

        assertEquals(64, parsed.lp.obbtMaxSideSolves)
        assertEquals(8, parsed.lp.bounding.minQueryPreparationNodes)
        assertEquals(1024, parsed.lp.bounding.maxQueryDelay)
        assertEquals(0.9, parsed.lp.cut.modelCutMaxCosine, 1e-12)
    }

    @Test
    fun `each tuning key should change a setting of its own`() {
        assertKeysChangeOwnSetting(BNB_TUNING_SCHEMA, BnbTuning.DEFAULT)
        assertKeysChangeOwnSetting(PRESOLVE_TUNING_SCHEMA, PresolveTuning.DEFAULT)
        assertKeysChangeOwnSetting(LOCALSEARCH_TUNING_SCHEMA, LocalSearchTuning.DEFAULT)
        assertKeysChangeOwnSetting(BACKTRACK_TUNING_SCHEMA, BacktrackTuning.DEFAULT)
        assertKeysChangeOwnSetting(TuningSchema("backtrack", BACKTRACK_PARAM_FIELDS), BacktrackParams())
        assertKeysChangeOwnSetting(LP_TUNING_SCHEMA, LpTuning.DEFAULT)
        assertKeysChangeOwnSetting(PORTFOLIO_TUNING_SCHEMA, PortfolioTuning.DEFAULT)
    }

    private fun <T> assertKeysChangeOwnSetting(schema: TuningSchema<T>, default: T) {
        val keysBySettings = HashMap<T, String>()
        for (key in schema.keys) {
            val changed = listOf("1", "2", "0.5", "0.25", "true", "false").firstNotNullOfOrNull { raw ->
                try {
                    schema.apply(default, key, raw).takeIf { it != default }
                } catch (_: PipelineConfigException) {
                    null
                }
            }
            assertNotNull(changed, "${schema.engine}.$key changes nothing")
            assertNull(keysBySettings.put(changed, key), "${schema.engine}.$key changes the setting of another key")
        }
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
}
