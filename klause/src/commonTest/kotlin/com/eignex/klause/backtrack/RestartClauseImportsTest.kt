package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchRunDisposition
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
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

    @Test
    fun `a slice pause mid batch during native restart import should resume cleanly`() {
        val variables = 64
        val clauses = Array(variables - 1) { i ->
            Clause(intArrayOf(Lit.make(i, false), Lit.make(i + 1, true)))
        }
        val problem = boolProblem(variables, *clauses)
        val native = PropagationSession(problem, nativeSat = true)
        assertTrue(native.usesNativeSat)
        val cp = CpSearchComponent(native)
        var armed = false
        var polls = 0
        var cancelled = false
        val control = object : ExecutionControl() {
            override val stopPolling = StopPolling(1)
            override fun isCancelled(): Boolean {
                if (!armed) return false
                if (cancelled) return true
                if (++polls >= 3) {
                    cancelled = true
                    return true
                }
                return false
            }
        }
        val shared = SearchSession(listOf(cp), cancellation = control)
        assertIs<ComponentResult.Consistent>(shared.initialize())
        val imports = RestartClauseImports(cp)
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) {
                session.tryImportClause(SharedClause(intArrayOf(Lit.make(0, true)), longArrayOf(), lbd = 1))
            }
        }

        imports.exchange(exchange, shared)
        armed = true
        assertEquals(SearchRunDisposition.Pause, imports.advance(shared))
        assertTrue(imports.pending)

        armed = false
        cancelled = false
        assertEquals(SearchRunDisposition.Continue, imports.advance(shared))
        assertEquals(true, shared.boolValue(variables - 1))
    }

    @Test
    fun `pending units retracted to root on a pure Boolean native engine should propagate on restart`() {
        val problem = boolProblem(
            3,
            Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
        )
        val native = PropagationSession(problem, nativeSat = true)
        assertTrue(native.usesNativeSat)
        val cp = CpSearchComponent(native)
        val shared = SearchSession(listOf(cp))
        assertIs<ComponentResult.Consistent>(shared.initialize())
        assertIs<ComponentResult.Consistent>(shared.push(SearchDecision.Bool(Lit.make(0, true))))
        native.addLearnedClause(Clause(intArrayOf(Lit.make(1, true))), lbd = 1)
        shared.popTo(0)
        assertTrue(native.hasPendingUnits)
        val imports = RestartClauseImports(cp)
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit
        }

        imports.exchange(exchange, shared)
        val disposition = imports.advance(shared)

        assertEquals(SearchRunDisposition.Continue, disposition)
        assertEquals(true, shared.boolValue(1))
        assertEquals(true, shared.boolValue(2))
    }
}
