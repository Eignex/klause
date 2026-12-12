package com.eignex.klause.portfolio

import com.eignex.kumulant.bandit.univariate.BetaBernoulliTS
import com.eignex.kumulant.bandit.univariate.MultiArmedBandit
import kotlin.math.pow
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import com.eignex.util.random.nextBeta as nextDistributionBeta

class DiscountedThompsonTest {

    @Test
    fun `a later weighted reward should discount both outcomes`() {
        val bandit = DiscountedThompson(2, Random(3), 4.0)
        val reference = Random(3)
        bandit.update(0, 0.25, 2.0)
        bandit.update(1, 0.75, 4.0)

        val expected = listOf(1.25 to 1.75, 4.0 to 2.0)
        val unrestricted = expected.indices.maxBy { arm ->
            reference.nextDistributionBeta(expected[arm].first, expected[arm].second)
        }
        val restricted = expected.indices.maxBy { arm ->
            reference.nextBeta(expected[arm].first, expected[arm].second)
        }

        assertEquals(unrestricted, bandit.choose())
        assertEquals(restricted, bandit.chooseAmong(expected.indices.toList()))
        assertEquals(reference.nextInt(), bandit.random.nextInt())
    }

    @Test
    fun `fading a success only arm should preserve its failure prior`() {
        val random = Random(3)
        val bandit = DiscountedThompson(2, random, 200.0)
        val laterWeights = listOf(1.0, 1.1122, 1.0924, 1.0418, 1.0)
        bandit.update(0, 1.0, 1.0002)
        bandit.fade(0.25)
        for (weight in laterWeights) bandit.fade(2.0.pow(-weight / 200.0))
        val retained = laterWeights.fold(0.25 * 1.0002) { mass, weight -> mass * 2.0.pow(-weight / 200.0) }
        val reference = Random(3)

        bandit.chooseAmong(listOf(0, 1))
        reference.nextBeta(1.0 + retained, 1.0)
        reference.nextBeta(1.0, 1.0)

        assertEquals(reference.nextInt(), random.nextInt())
    }

    @Test
    fun `a legacy snapshot should restore failure evidence from its totals`() {
        val bandit = DiscountedThompson(2, Random(3), 200.0)
        val legacy = DiscountedThompsonState(
            inner = MultiArmedBandit(2, BetaBernoulliTS(), Random(3)).exportState(),
            successes = listOf(0.5, 1.0),
            trials = listOf(2.0, 1.0),
        )
        val reference = Random(3)
        bandit.restoreState(legacy)

        bandit.chooseAmong(listOf(0, 1))
        reference.nextBeta(1.5, 2.5)
        reference.nextBeta(2.0, 1.0)

        assertEquals(reference.nextInt(), bandit.random.nextInt())
    }

    @Test
    fun `a restored bandit should choose like the original`() {
        val original = DiscountedThompson(4, Random(11), 4.0)
        repeat(24) { step -> original.update(step % 4, (step % 5) / 4.0, (step % 3) / 2.0) }
        original.fade(0.5)
        val restored = DiscountedThompson(4, Random(11), 4.0)

        restored.restoreState(original.exportState())

        repeat(16) {
            assertEquals(original.choose(), restored.choose())
            assertEquals(original.chooseAmong(listOf(0, 2, 3)), restored.chooseAmong(listOf(0, 2, 3)))
        }
    }

    private fun choicesOf(bandit: DiscountedThompson, arm: Int, rounds: Int): Int =
        (0 until rounds).count { bandit.choose() == arm }

    private fun trained(halfLife: Double = 1_000.0): DiscountedThompson {
        val bandit = DiscountedThompson(2, Random(7), halfLife)
        repeat(200) {
            bandit.update(0, 0.0, 1.0)
            bandit.update(1, 1.0, 1.0)
        }
        return bandit
    }

    @Test
    fun `an arm that earns nothing should almost never be chosen`() {
        assertTrue(choicesOf(trained(), arm = 0, rounds = 1_000) < 10)
    }

    @Test
    fun `fading all evidence should make the arms equally likely again`() {
        val bandit = trained()

        bandit.fade(0.0)

        assertTrue(choicesOf(bandit, arm = 0, rounds = 1_000) in 400..600)
    }

    @Test
    fun `a short half-life should let a written-off arm win once its rival stops paying`() {
        val bandit = trained(halfLife = 5.0)

        repeat(50) { bandit.update(1, 0.0, 1.0) }
        repeat(5) { bandit.update(0, 1.0, 1.0) }

        assertTrue(choicesOf(bandit, arm = 0, rounds = 1_000) > 500)
    }

    @Test
    fun `choosing among arms should pick the best of them and none outside`() {
        val bandit = DiscountedThompson(3, Random(7), 1_000.0)
        repeat(200) {
            bandit.update(0, 0.0, 1.0)
            bandit.update(1, 1.0, 1.0)
            bandit.update(2, 0.5, 1.0)
        }

        val choices = List(1_000) { bandit.chooseAmong(listOf(0, 2)) }

        assertTrue(choices.none { it == 1 } && choices.count { it == 2 } > 990)
    }
}
