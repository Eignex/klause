package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.explainAtoms
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SharedCpPremisesTest {
    private class Publication(
        val trigger: SearchDecision,
        val bound: SearchDecision,
        val premise: SearchAtomPremise = SearchAtomPremise.Asserted(trigger),
    )

    // A peer that publishes each bound under its premise once the search asserts its trigger.
    private fun publishing(vararg publications: Publication): SearchComponent = object : SearchComponent {
        override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
            val publication = publications.firstOrNull { it.trigger == decision } ?: return ComponentResult.Consistent
            return context.publish(publication.bound, publication.premise)
        }
    }

    @Test
    fun `a deferred bound should explain from its original named decision`() {
        val native = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        native.enableIntegerRowLearning()
        val cause = SearchDecision.IntAtLeast(0, 3)
        val shared = startedSession(0, CpSearchComponent(native), decisions = listOf(cause))
        val premise = shared.intLowerBoundPremise(1)
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(2, 1)))
        val before = native.work

        val explanation = assertNotNull(shared.explainAtoms(premise))

        assertContentEquals(intArrayOf(assertNotNull(shared.atomLiteral(cause)) xor 1), explanation.literals)
        assertTrue(native.work > before)
    }

    @Test
    fun `a deferred bound should explain after a later assertion at its level`() {
        val native = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        val cause = SearchDecision.IntAtLeast(0, 3)
        val shared = startedSession(0, CpSearchComponent(native), decisions = listOf(cause))
        val premise = shared.intLowerBoundPremise(1)
        assertIs<PropagationResult.Implied>(native.assertObjectiveBound(2, 4, atMost = true))

        val explanation = assertNotNull(shared.explainAtoms(premise))

        assertContentEquals(intArrayOf(assertNotNull(shared.atomLiteral(cause)) xor 1), explanation.literals)
    }

    @Test
    fun `a deferred bound should read within an allowance its native walk exceeds`() {
        val native = PropagationSession(Problem(0, 6, Array(6) { IntDomain(0, 10) },
            Array(5) { Linear(intArrayOf(1, -1), intArrayOf(it, it + 1), LinearOp.LE, 0) }), pbLearning = false)
        val cause = SearchDecision.IntAtLeast(0, 3)
        val shared = startedSession(0, CpSearchComponent(native), decisions = listOf(cause))
        val premise = shared.intLowerBoundPremise(5)

        val explanation = assertNotNull(shared.explainAtoms(premise, maxNodes = 8))

        assertContentEquals(intArrayOf(assertNotNull(shared.atomLiteral(cause)) xor 1), explanation.literals)
    }

    @Test
    fun `a deferred bound should read a shared native subproof once`() {
        val diamonds = 6
        val factors = (0 until diamonds).flatMap { d ->
            val (base, left, right, join) = intArrayOf(3 * d, 3 * d + 1, 3 * d + 2, 3 * d + 3)
            listOf(
                Linear(intArrayOf(1, -1), intArrayOf(base, left), LinearOp.LE, 0),
                Linear(intArrayOf(1, -1), intArrayOf(base, right), LinearOp.LE, 0),
                Linear(intArrayOf(1, 1, -1), intArrayOf(left, right, join), LinearOp.LE, 3),
            )
        }
        val native = PropagationSession(Problem(0, 3 * diamonds + 1, Array(3 * diamonds + 1) { IntDomain(0, 10) },
            factors), pbLearning = false)
        val cause = SearchDecision.IntAtLeast(0, 3)
        val shared = startedSession(0, CpSearchComponent(native), decisions = listOf(cause))
        val premise = shared.intLowerBoundPremise(3 * diamonds)

        val explanation = assertNotNull(shared.explainAtoms(premise, maxNodes = 64))

        assertContentEquals(intArrayOf(assertNotNull(shared.atomLiteral(cause)) xor 1), explanation.literals)
    }

    @Test
    fun `a bound published beside a peer over source Booleans should build its proof only when read`() {
        val native = PropagationSession(Problem(1, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        val cause = SearchDecision.IntAtLeast(0, 3)
        val shared = startedSession(
            1, object : SearchComponent {}, CpSearchComponent(native), decisions = listOf(cause),
        )
        val premise = shared.intLowerBoundPremise(1)
        val before = native.work

        val explanation = assertNotNull(shared.explainAtoms(premise))

        assertContentEquals(intArrayOf(assertNotNull(shared.atomLiteral(cause)) xor 1), explanation.literals)
        assertTrue(native.work > before)
    }

    @Test
    fun `a crossing conflict should explain through a bound published without its proof`() {
        val native = PropagationSession(Problem(1, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        val peer = publishing(Publication(SearchDecision.Bool(0), SearchDecision.IntAtMost(1, 2)))
        val cause = SearchDecision.IntAtLeast(0, 3)
        val shared = startedSession(1, peer, CpSearchComponent(native), decisions = listOf(cause))

        val conflict = assertIs<ComponentResult.Conflict>(shared.push(SearchDecision.Bool(0)))

        assertContentEquals(intArrayOf(1, assertNotNull(shared.atomLiteral(cause)) xor 1).sortedArray(),
            assertNotNull(conflict.explanation).literals.sortedArray())
    }

    @Test
    fun `a held bound premise should be unavailable once its publishing level is retracted`() {
        val native = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(2, 1), LinearOp.LE, 0),
        )), pbLearning = false)
        val shared = startedSession(0, CpSearchComponent(native), decisions = listOf(SearchDecision.IntAtLeast(0, 3)))
        val held = shared.intLowerBoundPremise(1)
        shared.popTo(0)
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(2, 3)))

        assertNull(shared.explainAtoms(held))
    }

    @Test
    fun `inherited unavailable leaves should remain unavailable across publication proofs`() {
        for (depth in 0..3) {
            val native = PropagationSession(Problem(0, 4, Array(4) { IntDomain(0, 10) },
                Array(3) { Linear(intArrayOf(1, -1), intArrayOf(it, it + 1), LinearOp.LE, 0) }),
                pbLearning = false)
            var inherited: SearchAtomPremise = SearchAtomPremise.Unavailable
            repeat(depth) { inherited = SearchAtomPremise.All(listOf(inherited)) }
            val peer = object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult = context.publish(
                    SearchDecision.IntAtLeast(0, 3), inherited)
            }
            val cp = CpSearchComponent(native)
            val shared = startedSession(0, peer, cp)
            val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

            val premises = (1..3).map { publication.bound(it, upper = false) }

            for (premise in premises) assertNull(shared.explainAtoms(premise))
        }
    }

    @Test
    fun `unavailable proof branch should not replace an independent named premise`() {
        val native = PropagationSession(Problem(2, 4, Array(4) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(2, 3), LinearOp.LE, 0),
        )), pbLearning = false)
        val peer = publishing(
            Publication(
                SearchDecision.Bool(0), SearchDecision.IntAtLeast(0, 3),
                SearchAtomPremise.All(listOf(SearchAtomPremise.Unavailable)),
            ),
            Publication(SearchDecision.Bool(2), SearchDecision.IntAtLeast(2, 4)),
        )
        val cp = CpSearchComponent(native)
        val shared = startedSession(2, peer, cp, decisions = listOf(SearchDecision.Bool(0), SearchDecision.Bool(2)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val unavailable = publication.bound(1, upper = false)
        val named = publication.bound(3, upper = false)
        val unavailableAgain = publication.bound(1, upper = false)
        val namedAgain = publication.bound(3, upper = false)

        assertNull(shared.explainAtoms(unavailable))
        assertContentEquals(intArrayOf(3), assertNotNull(shared.explainAtoms(named)).literals)
        assertNull(shared.explainAtoms(unavailableAgain))
        assertContentEquals(intArrayOf(3), assertNotNull(shared.explainAtoms(namedAgain)).literals)
    }

    @Test
    fun `independent inherited bounds should preserve both equality premises`() {
        val native = PropagationSession(Problem(2, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
        )), pbLearning = false)
        val peer = publishing(
            Publication(SearchDecision.Bool(0), SearchDecision.IntAtLeast(0, 3)),
            Publication(SearchDecision.Bool(2), SearchDecision.IntAtMost(0, 3)),
        )
        val cp = CpSearchComponent(native)
        val shared = startedSession(2, peer, cp, decisions = listOf(SearchDecision.Bool(0), SearchDecision.Bool(2)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val equality = SearchAtomPremise.All(listOf(
            publication.bound(1, upper = false), publication.bound(1, upper = true),
        ))

        assertContentEquals(intArrayOf(1, 3), assertNotNull(shared.explainAtoms(equality)).literals.sortedArray())
    }

    @Test
    fun `inactive or partly unavailable inherited proofs should not supply publication reasons`() {
        val asserted = SearchAtomPremise.Asserted(SearchDecision.Bool(0))
        val cases = listOf(
            Triple(2, SearchDecision.Bool(2), asserted),
            Triple(1, SearchDecision.Bool(0), SearchAtomPremise.All(listOf(asserted, SearchAtomPremise.Unavailable))),
        )
        for ((booleans, trigger, inherited) in cases) {
            val native = PropagationSession(Problem(booleans, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            )), pbLearning = false)
            val peer = publishing(Publication(trigger, SearchDecision.IntAtLeast(0, 3), inherited))
            val cp = CpSearchComponent(native)
            val shared = startedSession(booleans, peer, cp, decisions = listOf(trigger))
            val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

            val first = publication.bound(1, upper = false)
            val repeated = publication.bound(1, upper = false)

            assertNull(shared.explainAtoms(first), "$inherited")
            assertNull(shared.explainAtoms(repeated), "$inherited")
        }
    }

    @Test
    fun `native deductions should preserve distinct named bounds`() {
        val native = PropagationSession(Problem(2, 3, Array(3) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        )), pbLearning = false)
        val peer = publishing(
            Publication(SearchDecision.Bool(0), SearchDecision.IntAtLeast(0, 2)),
            Publication(SearchDecision.Bool(2), SearchDecision.IntAtLeast(1, 3)),
        )
        val cp = CpSearchComponent(native)
        val shared = startedSession(2, peer, cp, decisions = listOf(SearchDecision.Bool(0), SearchDecision.Bool(2)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val premise = publication.bound(2, upper = false)

        assertContentEquals(intArrayOf(1, 3), assertNotNull(shared.explainAtoms(premise)).literals.sortedArray())
    }
}
