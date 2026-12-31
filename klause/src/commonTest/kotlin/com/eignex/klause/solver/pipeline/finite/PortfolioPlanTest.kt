package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_LP_SHARE
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.ProblemFacts
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class PortfolioPlanTest {
    private val satisfaction = PortfolioScenario.sequential(Kind.CSP)
    private val clausal = ProblemProfile(ProblemClass.Sat, optimizing = false, wide = false, scheduling = false)
    private val optimization = PortfolioScenario.sequential(Kind.COP)
    private val mixedInteger =
        ProblemProfile(ProblemClass.MixedInteger, optimizing = true, wide = false, scheduling = false)
    private val lpIdentities = listOf(BacktrackArm.SatOptimized, BacktrackArm.LpDefault, null)
    private fun mixedOptimization(
        params: List<String>,
        seed: Long = 1L,
        cores: Int = 1,
        tuning: List<String> = emptyList(),
    ): PortfolioScenario {
        val options = ExecutionOptions.parse(params).withTuning(tuning)
        return buildPortfolioScenario(
            options.reader(), seed, cores, Kind.COP, EngineMix.MIXED, 6,
            portfolioTuning = options.tuning.portfolio,
        )
    }

    // Scenarios that the automatic policy of a clausal satisfaction leaves alone.
    private fun requestedScenarios() = listOf(
        satisfaction.copy(kind = Kind.COP),
        satisfaction.copy(engine = EngineMix.BACKTRACK),
        satisfaction.copy(btPool = listOf { BacktrackCatalog.byLabel("clausal-balanced") }),
        satisfaction.copy(lsPool = listOf { LocalSearchCatalog.byLabel("probsat/plain") }),
        satisfaction.copy(btEdit = { it }),
        satisfaction.copy(annotationArm = BacktrackParams(randomSeed = 0L)),
    )

    @Test
    fun `curated linear MIP optimization should reserve half the schedule for LP bounding`() {
        val intMipProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = true, wide = false, scheduling = false)
        val intMipFacts = ProblemFacts(intMipProfile, integerLinear = true) { true }
        val mixedFacts = ProblemFacts(mixedInteger, mixedIntegerLinear = true) { true }
        val pbFacts = ProblemFacts(
            ProblemProfile(ProblemClass.PseudoBoolean, optimizing = true, wide = false, scheduling = false),
            pseudoBooleanLinear = true,
        ) { true }
        val nonLinearFacts = ProblemFacts(intMipProfile) { true }

        assertEquals(
            listOf(0.0, LINEAR_MIP_LP_SHARE, 0.0),
            linearMipLpShares(optimization, intMipProfile, intMipFacts, lpIdentities).toList(),
        )
        assertEquals(
            listOf(0.0, LINEAR_MIP_LP_SHARE, 0.0),
            linearMipLpShares(optimization, mixedInteger, mixedFacts, lpIdentities).toList(),
        )
        assertEquals(
            listOf(0.0, LINEAR_MIP_LP_SHARE, 0.0),
            linearMipLpShares(optimization, pbFacts.profile, pbFacts, lpIdentities).toList(),
        )
        assertTrue(
            linearMipLpShares(
                optimization, mixedInteger, mixedFacts, lpIdentities, hasNumericalCompanion = true,
            ).isEmpty(),
        )
        assertTrue(linearMipLpShares(optimization, intMipProfile, nonLinearFacts, lpIdentities).isEmpty())
    }

    @Test
    fun `explicit or non clausal search should keep unreserved scheduling`() {
        val identities = listOf(null, BacktrackArm.ClausalBalanced)

        for (control in requestedScenarios()) {
            assertTrue(clausalProofShares(control, clausal, identities).isEmpty())
        }
        val pseudoBoolean = clausal.copy(problemClass = ProblemClass.PseudoBoolean)
        assertTrue(clausalProofShares(satisfaction, pseudoBoolean, identities).isEmpty())
        assertTrue(clausalProofShares(satisfaction, clausal, listOf(BacktrackArm.SatOptimized)).isEmpty())
    }

    @Test
    fun `portfolio should reject invalid slice schedules`() {
        for (tuning in listOf(
            listOf("portfolio.slice-work=0"),
            listOf("portfolio.slice-work=-1"),
            listOf("portfolio.slice-max-work=4999"),
            listOf("portfolio.slice-growth=0.5"),
            listOf("portfolio.slice-growth=NaN"),
            listOf("portfolio.slice-growth=Infinity"),
        )) {
            assertFailsWith<PipelineConfigException> {
                mixedOptimization(emptyList(), tuning = tuning)
            }
        }
        for (params in listOf(
            listOf("portfolio-work=0"),
            listOf("portfolio-work=-1"),
        )) {
            assertFailsWith<PipelineConfigException> {
                mixedOptimization(params)
            }
        }
    }

    @Test
    fun `finite objectives should keep unreserved scheduling with continuous constraints`() {
        val identities = listOf(BacktrackArm.SatOptimized, BacktrackArm.LpDefault)

        for (objective in listOf(
            null,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LinearObjective(realCoefficients = doubleArrayOf(0.0)),
        )) {
            assertTrue(continuousLpShares(optimization, mixedInteger, identities, objective).isEmpty())
        }
    }
}
