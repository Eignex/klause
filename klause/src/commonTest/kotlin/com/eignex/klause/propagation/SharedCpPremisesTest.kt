package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.explainAtoms
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SharedCpPremisesTest {
    @Test
    fun `a deferred bound should explain from its original named decision`() {
        val native = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        native.enableIntegerRowLearning()
        val shared = SearchSession(listOf(CpSearchComponent(native)), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        val cause = SearchDecision.IntAtLeast(0, 3)
        assertIs<ComponentResult.Consistent>(shared.push(cause))
        val premise = shared.intLowerBoundPremise(1)
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(2, 1)))
        val before = native.work

        val explanation = assertNotNull(shared.explainAtoms(premise))

        assertContentEquals(intArrayOf(assertNotNull(shared.atomLiteral(cause)) xor 1), explanation.literals)
        assertTrue(native.work > before)
    }

    @Test
    fun `a deferred bound should decline after a new scoped assertion`() {
        val native = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        native.enableIntegerRowLearning()
        val shared = SearchSession(listOf(CpSearchComponent(native)), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(0, 3)))
        val premise = shared.intLowerBoundPremise(1)
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(2, 1)))
        assertIs<PropagationResult.Implied>(native.assertObjectiveBound(2, 4, atMost = true))

        assertNull(shared.explainAtoms(premise))
    }

    @Test
    fun `a deferred bound should respect the caller proof allowance`() {
        val native = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        native.enableIntegerRowLearning()
        val shared = SearchSession(listOf(CpSearchComponent(native)), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(0, 3)))
        val premise = shared.intLowerBoundPremise(1)
        val before = native.work

        assertNull(shared.explainAtoms(premise, maxNodes = 2))

        assertEquals(before, native.work)
        assertNotNull(shared.explainAtoms(premise))
    }

    @Test
    fun `a bound published beside a peer over source Booleans should build its proof only when read`() {
        val native = PropagationSession(Problem(1, 2, Array(2) { IntDomain(0, 10) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0))), pbLearning = false)
        val shared = SearchSession(listOf(object : SearchComponent {}, CpSearchComponent(native)),
            atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        val cause = SearchDecision.IntAtLeast(0, 3)
        assertIs<ComponentResult.Consistent>(shared.push(cause))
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
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision == SearchDecision.Bool(0)) {
                    context.publish(SearchDecision.IntAtMost(1, 2), SearchAtomPremise.Asserted(decision))
                } else ComponentResult.Consistent
        }
        val shared = SearchSession(listOf(peer, CpSearchComponent(native)), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        val cause = SearchDecision.IntAtLeast(0, 3)
        assertIs<ComponentResult.Consistent>(shared.push(cause))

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
        val shared = SearchSession(listOf(CpSearchComponent(native)), atoms = SearchAtomRegistry(0))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.IntAtLeast(0, 3)))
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
            val shared = SearchSession(listOf(peer, cp), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Consistent>(shared.initialize())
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
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult = when (decision) {
                SearchDecision.Bool(0) -> context.publish(
                    SearchDecision.IntAtLeast(0, 3), SearchAtomPremise.All(listOf(SearchAtomPremise.Unavailable)),
                )
                SearchDecision.Bool(2) -> context.publish(
                    SearchDecision.IntAtLeast(2, 4), SearchAtomPremise.Asserted(decision),
                )
                else -> ComponentResult.Consistent
            }
        }
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(peer, cp), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(2)))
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
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult = when (decision) {
                SearchDecision.Bool(0) -> context.publish(
                    SearchDecision.IntAtLeast(0, 3), SearchAtomPremise.Asserted(decision),
                )
                SearchDecision.Bool(2) -> context.publish(
                    SearchDecision.IntAtMost(0, 3), SearchAtomPremise.Asserted(decision),
                )
                else -> ComponentResult.Consistent
            }
        }
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(peer, cp), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(2)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val equality = SearchAtomPremise.All(listOf(
            publication.bound(1, upper = false), publication.bound(1, upper = true),
        ))

        assertContentEquals(intArrayOf(1, 3), assertNotNull(shared.explainAtoms(equality)).literals.sortedArray())
    }

    @Test
    fun `inactive inherited assertions should not supply publication reasons`() {
        val native = PropagationSession(Problem(2, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        )), pbLearning = false)
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision == SearchDecision.Bool(2)) context.publish(
                    SearchDecision.IntAtLeast(0, 3), SearchAtomPremise.Asserted(SearchDecision.Bool(0)),
                ) else ComponentResult.Consistent
        }
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(peer, cp), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(2)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val first = publication.bound(1, upper = false)
        val repeated = publication.bound(1, upper = false)

        assertNull(shared.explainAtoms(first))
        assertNull(shared.explainAtoms(repeated))
    }

    @Test
    fun `branched inherited proofs should retain unavailable siblings`() {
        val native = PropagationSession(Problem(1, 2, Array(2) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        )), pbLearning = false)
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision == SearchDecision.Bool(0)) context.publish(
                    SearchDecision.IntAtLeast(0, 3), SearchAtomPremise.All(listOf(
                        SearchAtomPremise.Asserted(decision), SearchAtomPremise.Unavailable,
                    )),
                ) else ComponentResult.Consistent
        }
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(peer, cp), atoms = SearchAtomRegistry(1))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(0)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val first = publication.bound(1, upper = false)
        val repeated = publication.bound(1, upper = false)

        assertNull(shared.explainAtoms(first))
        assertNull(shared.explainAtoms(repeated))
    }

    @Test
    fun `native deductions should preserve distinct named bounds`() {
        val native = PropagationSession(Problem(2, 3, Array(3) { IntDomain(0, 10) }, arrayOf(
            Linear(intArrayOf(1, 1, -1), intArrayOf(0, 1, 2), LinearOp.LE, 0),
        )), pbLearning = false)
        val peer = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult = when (decision) {
                SearchDecision.Bool(0) -> context.publish(
                    SearchDecision.IntAtLeast(0, 2), SearchAtomPremise.Asserted(decision),
                )
                SearchDecision.Bool(2) -> context.publish(
                    SearchDecision.IntAtLeast(1, 3), SearchAtomPremise.Asserted(decision),
                )
                else -> ComponentResult.Consistent
            }
        }
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(peer, cp), atoms = SearchAtomRegistry(2))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(0)))
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(2)))
        val publication = CpPublicationPremises(cp, shared, rootLevel = 0)

        val premise = publication.bound(2, upper = false)

        assertContentEquals(intArrayOf(1, 3), assertNotNull(shared.explainAtoms(premise)).literals.sortedArray())
    }
}
