package com.eignex.klause.portfolio

import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class FamilyPolicyTest {

    private val pair = listOf(ArmFamily.Backtrack, ArmFamily.LocalSearch)

    private fun choicesOf(policy: FamilyPolicy, family: ArmFamily, rounds: Int = 1_000): Int =
        (0 until rounds).count { policy.choose(pair) == family }

    @Test
    fun `discarded feasibility evidence should restore classification priors`() {
        val profile = ProblemProfile(ProblemClass.Continuous, optimizing = true, wide = false, scheduling = false)
        for (prior in listOf(FamilyPrior.UNIFORM, FamilyPrior.of(profile))) {
            val untouched = FamilyPolicy(Random(3), prior)
            val learned = FamilyPolicy(Random(3), prior)
            repeat(8) { learned.record(ArmFamily.LocalSearch, progressed = true, plateau = true) }

            learned.fade(0.0)

            assertEquals(List(1_000) { untouched.choose(pair) }, List(1_000) { learned.choose(pair) })
        }
    }

    @Test
    fun `partial phase retention should weaken learned discovery bias`() {
        val prior = FamilyPolicy(Random(3))
        val full = FamilyPolicy(Random(3))
        val retained = FamilyPolicy(Random(3))
        for (policy in listOf(full, retained)) {
            repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = true, plateau = true) }
        }

        retained.fade(0.25)

        val retainedChoices = choicesOf(retained, ArmFamily.LocalSearch)
        assertTrue(retainedChoices > choicesOf(prior, ArmFamily.LocalSearch))
        assertTrue(retainedChoices < choicesOf(full, ArmFamily.LocalSearch))
    }

    @Test
    fun `splitting the same paid exposure should preserve family choices`() {
        for (reward in listOf(0.0, 0.25, 1.0)) {
            val whole = FamilyPolicy(Random(3))
            val split = FamilyPolicy(Random(3))
            for (policy in listOf(whole, split)) {
                repeat(4) { policy.record(ArmFamily.Backtrack, progressed = true, plateau = true) }
            }

            whole.record(ArmFamily.LocalSearch, progressed = reward > 0.0, plateau = true,
                reward = reward, weight = 2.0)
            repeat(16) {
                split.record(ArmFamily.LocalSearch, progressed = reward > 0.0, plateau = true,
                    reward = reward, weight = 0.125)
            }

            assertEquals(List(1_000) { whole.choose(pair) }, List(1_000) { split.choose(pair) })
        }
    }

    @Test
    fun `zero paid exposure should supply no evidence or fading`() {
        val unchanged = FamilyPolicy(Random(3))
        val unpaid = FamilyPolicy(Random(3))
        for (policy in listOf(unchanged, unpaid)) {
            repeat(4) { policy.record(ArmFamily.Backtrack, progressed = true, plateau = true) }
        }

        repeat(100) {
            unpaid.record(ArmFamily.LocalSearch, progressed = true, plateau = true, reward = 1.0, weight = 0.0)
        }

        assertEquals(List(1_000) { unchanged.choose(pair) }, List(1_000) { unpaid.choose(pair) })
    }

    @Test
    fun `longer zero yield exposure should yield more discretionary family share`() {
        val cheap = FamilyPolicy(Random(3))
        val costly = FamilyPolicy(Random(3))

        repeat(8) {
            cheap.record(ArmFamily.Backtrack, progressed = false, plateau = true, reward = 0.0, weight = 0.01)
            costly.record(ArmFamily.Backtrack, progressed = false, plateau = true, reward = 0.0, weight = 1.0)
        }

        assertTrue(choicesOf(costly, ArmFamily.LocalSearch) > choicesOf(cheap, ArmFamily.LocalSearch))
    }

    @Test
    fun `low fractional progress should not earn full family success`() {
        val policy = FamilyPolicy(Random(3))

        repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = true, plateau = true, reward = 0.1) }

        assertTrue(choicesOf(policy, ArmFamily.Backtrack) > 700)
    }

    @Test
    fun `a plateaued local search should hand its share to backtrack`() {
        val policy = FamilyPolicy(Random(3))

        repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = false, plateau = true) }

        assertTrue(choicesOf(policy, ArmFamily.Backtrack) > 800)
    }

    @Test
    fun `local search should win its share back once it progresses again`() {
        val policy = FamilyPolicy(Random(3))
        repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = false, plateau = true) }

        repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = true, plateau = true) }

        assertTrue(choicesOf(policy, ArmFamily.LocalSearch) > 600)
    }

    @Test
    fun `a leaning prior should still give the other family turns`() {
        val profile = ProblemProfile(ProblemClass.Continuous, optimizing = true, wide = false, scheduling = false)
        val policy = FamilyPolicy(Random(3), FamilyPrior.of(profile))

        assertTrue(choicesOf(policy, ArmFamily.LocalSearch) > 30)
    }

    @Test
    fun `policy should choose only an eligible family`() {
        val policy = FamilyPolicy(Random(3))
        repeat(8) { policy.record(ArmFamily.Lns, progressed = true, plateau = true) }

        assertEquals(setOf(ArmFamily.Backtrack), List(100) { policy.choose(listOf(ArmFamily.Backtrack)) }.toSet())
    }

    @Test
    fun `local search without progress before an incumbent should record failures`() {
        val policy = FamilyPolicy(Random(3))

        repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = false, plateau = false) }

        assertTrue(choicesOf(policy, ArmFamily.Backtrack) > 800)
    }

    @Test
    fun `partial local search progress before an incumbent should record matching failures`() {
        val policy = FamilyPolicy(Random(3))

        repeat(8) { policy.record(ArmFamily.LocalSearch, progressed = true, plateau = false, reward = 0.1) }

        assertTrue(choicesOf(policy, ArmFamily.Backtrack) > 700)
    }

    @Test
    fun `unobservable backtrack segments before an incumbent should not fade local search evidence`() {
        val baseline = FamilyPolicy(Random(3))
        val interleaved = FamilyPolicy(Random(3))
        for (policy in listOf(baseline, interleaved)) {
            repeat(6) { policy.record(ArmFamily.LocalSearch, progressed = false, plateau = false) }
        }

        repeat(12) { interleaved.record(ArmFamily.Backtrack, progressed = false, plateau = false) }

        assertEquals(List(1_000) { baseline.choose(pair) }, List(1_000) { interleaved.choose(pair) })
    }
}
