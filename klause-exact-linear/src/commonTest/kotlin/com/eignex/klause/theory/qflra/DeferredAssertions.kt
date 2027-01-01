package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

internal object DeferredAssertions : LpSearchPolicy {
    override val eagerAssertionScopes: Boolean get() = false
}

internal fun IncrementalLiraCore.startSession(atoms: Int): SearchSession =
    startedSession(atoms, lp).also { assertTrue(install()) }

internal fun IncrementalLiraCore.decide(session: SearchSession, literal: Int) {
    assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(literal)))
    assertTrue(atLevel(session.decisionLevel))
}

internal fun IncrementalLiraCore.assertRelation(
    session: SearchSession,
    literal: Int,
    terms: List<SourceBoundTerm>,
    op: LinearOp,
    bound: BigFraction,
    strict: Boolean = false,
) = enqueueAssertion(
    assertNotNull(normalizeRelation(terms, op, bound, strict)),
    SearchAtomPremise.Asserted(SearchDecision.Bool(literal)),
    session.decisionLevel,
)
