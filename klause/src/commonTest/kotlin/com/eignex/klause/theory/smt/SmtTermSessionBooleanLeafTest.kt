package com.eignex.klause.theory.smt

import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtTermSessionBooleanLeafTest {
    @Test
    fun `a saved model should keep its Boolean assignment after an opposite assumption`() {
        SmtTermSession().use { smt ->
            val flag = smt.declareConst("flag", SmtTermSort.Bool)
            val opposite = smt.not(flag)
            val first = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(assumptions = listOf(flag)))

            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(assumptions = listOf(opposite)))

            assertTrue(first.model.boolValue(flag))
        }
    }

    @Test
    fun `checking already equal Boolean nodes should stop mid scan and allow a retry`() {
        val cc = CongruenceClosureComponent()
        val domain = SmtTermSession.BoolDomainComponent(cc)
        val truth = cc.addConstant()
        domain.configure(truth, cc.addConstant())
        val count = 256
        repeat(count) { i ->
            val node = cc.addConstant()
            domain.register(node, Lit.make(i, true))
            assertTrue(cc.addUnconditionalEquality(node, truth))
        }
        var remaining = Int.MAX_VALUE
        val control = ExecutionControl(cancellationPredicate = { --remaining <= 0 })
        val session = SearchSession(listOf(cc, domain), cancellation = control, atoms = SearchAtomRegistry(count))
        assertIs<ComponentResult.Consistent>(session.initialize())

        remaining = 3
        assertIs<ComponentCheck.Indeterminate>(domain.check(session))
        remaining = Int.MAX_VALUE
        assertIs<ComponentCheck.Feasible>(domain.check(session))
    }
}
