package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class RestartClauseImportsTest {
    @Test
    fun `importing a shared unit clause on a pure Boolean native engine should propagate at root`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
        )
        val native = PropagationSession(problem, nativeSat = true)
        assertTrue(native.usesNativeSat)
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(cp))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        val imports = RestartClauseImports(cp)
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) {
                session.tryImportClause(SharedClause(intArrayOf(Lit.make(0, true)), longArrayOf(), lbd = 1))
            }
        }

        imports.exchange(exchange, shared)
        val disposition = imports.advance(shared)

        assertEquals(SearchRunDisposition.Continue, disposition)
        assertEquals(true, shared.boolValue(0))
        assertEquals(true, shared.boolValue(1))
        assertEquals(true, shared.boolValue(2))
    }

    @Test
    fun `importing a conflicting shared unit clause on a pure Boolean native engine should exhaust`() {
        val problem = boolProblem(
            2,
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
        )
        val native = PropagationSession(problem, nativeSat = true)
        assertTrue(native.usesNativeSat)
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(cp))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        val imports = RestartClauseImports(cp)
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) {
                session.tryImportClause(SharedClause(intArrayOf(Lit.make(0, true)), longArrayOf(), lbd = 1))
            }
        }

        imports.exchange(exchange, shared)
        val disposition = imports.advance(shared)

        assertEquals(SearchRunDisposition.Exhausted, disposition)
    }
}
