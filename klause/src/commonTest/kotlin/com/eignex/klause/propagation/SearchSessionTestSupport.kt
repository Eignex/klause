package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import kotlin.test.assertIs

// A session over [components] and [booleans] source Booleans that accepted its root and then each of [decisions].
internal fun startedSession(
    booleans: Int,
    vararg components: SearchComponent,
    decisions: List<SearchDecision> = emptyList(),
): SearchSession {
    val session = SearchSession(components.asList(), atoms = SearchAtomRegistry(booleans))
    assertIs<ComponentResult.Consistent>(session.initialize())
    for (decision in decisions) assertIs<ComponentResult.Consistent>(session.push(decision))
    return session
}
