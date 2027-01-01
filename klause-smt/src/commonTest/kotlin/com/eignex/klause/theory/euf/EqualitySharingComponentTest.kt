package com.eignex.klause.theory.euf

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExactIntValue
import com.eignex.klause.solver.search.SearchExactRealValue
import com.eignex.klause.solver.search.SearchResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.realTerm
import com.eignex.klause.theory.qflra.IncrementalLiraComponent
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class EqualitySharingComponentTest {
    @Test
    fun `congruence equality should propagate eagerly to linear arithmetic and refute conflict`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val a = cc.addConstant(sort = 1)
            val b = cc.addConstant(sort = 1)
            val fa = cc.addApplication(f, intArrayOf(a), sort = 2)
            val fb = cc.addApplication(f, intArrayOf(b), sort = 2)

            val vFa = lira.addIntVariable(upper = bigIntOf(1))
            val vFb = lira.addIntVariable(lower = bigIntOf(2))
            sharer.shareIntTerm(fa, vFa)
            sharer.shareIntTerm(fb, vFb)
            assertTrue(cc.addUnconditionalEquality(a, b))

            val session = SearchSession(listOf(cc, lira, sharer), atoms = SearchAtomRegistry(0))
            assertIs<ComponentResult.Conflict>(session.initialize())
        }
    }

    @Test
    fun `model-based equality sharing should detect arithmetic-implied equality into EUF`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val xTerm = cc.addConstant(sort = 1)
            val yTerm = cc.addConstant(sort = 1)
            val fx = cc.addApplication(f, intArrayOf(xTerm), sort = 2)
            val fy = cc.addApplication(f, intArrayOf(yTerm), sort = 2)

            val xVar = lira.addIntVariable(lower = bigIntOf(1), upper = bigIntOf(1))
            val yVar = lira.addIntVariable(lower = bigIntOf(1), upper = bigIntOf(1))
            sharer.shareIntTerm(xTerm, xVar)
            sharer.shareIntTerm(yTerm, yVar)
            cc.separate(fx, fy)

            val session = startedSession(0, cc, lira, sharer)
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `non-convex integer domain with EUF disequality should split to distinct integer model`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val xTerm = cc.addConstant(sort = 1)
            val yTerm = cc.addConstant(sort = 1)
            val fx = cc.addApplication(f, intArrayOf(xTerm), sort = 2)
            val fy = cc.addApplication(f, intArrayOf(yTerm), sort = 2)

            // 0 <= x <= 1, 0 <= y <= 1, f(x) != f(y) forces {x, y} = {0, 1}.
            val xVar = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            val yVar = lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(1))
            sharer.shareIntTerm(xTerm, xVar)
            sharer.shareIntTerm(yTerm, yVar)
            cc.separate(fx, fy)

            val session = startedSession(0, cc, lira, sharer)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(0))
            val xv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(xVar))))
            val yv = assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(yVar))))
            assertNotEquals(xv, yv)
            assertTrue(xv == bigIntOf(0) || xv == bigIntOf(1))
            assertTrue(yv == bigIntOf(0) || yv == bigIntOf(1))
        }
    }

    @Test
    fun `multi-step Nelson-Oppen equality ping-pong across real and EUF should refute contradiction`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val f = cc.addFunctionSymbol()
            val g = cc.addFunctionSymbol()
            val x1 = cc.addConstant(sort = 1)
            val x2 = cc.addConstant(sort = 1)
            val y1 = cc.addConstant(sort = 1)
            val y2 = cc.addConstant(sort = 1)
            val fx1 = cc.addApplication(f, intArrayOf(x1), sort = 1)
            val fx2 = cc.addApplication(f, intArrayOf(x2), sort = 1)
            val gy1 = cc.addApplication(g, intArrayOf(y1), sort = 2)
            val gy2 = cc.addApplication(g, intArrayOf(y2), sort = 2)

            val vx1 = lira.addRealVariable()
            val vx2 = lira.addRealVariable()
            val vy1 = lira.addRealVariable()
            val vy2 = lira.addRealVariable()
            sharer.shareRealTerm(x1, vx1)
            sharer.shareRealTerm(x2, vx2)
            sharer.shareRealTerm(y1, vy1)
            sharer.shareRealTerm(y2, vy2)

            // LRA forces x1 = x2; EUF derives f(x1) = f(x2), so y1 = y2; LRA sees y1 = y2;
            // EUF derives g(y1) = g(y2), contradicting g(y1) != g(y2).
            assertTrue(
                lira.addRow(listOf(realTerm(vx1, 1), realTerm(vx2, -1)), LinearOp.LE, BigFraction.ZERO),
            )
            assertTrue(
                lira.addRow(listOf(realTerm(vx2, 1), realTerm(vx1, -1)), LinearOp.LE, BigFraction.ZERO),
            )
            assertTrue(cc.addUnconditionalEquality(fx1, y1))
            assertTrue(cc.addUnconditionalEquality(fx2, y2))
            cc.separate(gy1, gy2)

            val session = startedSession(0, cc, lira, sharer)
            assertIs<SearchResult.Exhausted>(session.solve(0))
        }
    }

    @Test
    fun `equality sharing should produce identical verdicts under every component ordering`() {
        val orders = listOf<
            (CongruenceClosureComponent, IncrementalLiraComponent, EqualitySharingComponent) -> List<SearchComponent>,
            >(
            { cc, lira, sharer -> listOf(cc, lira, sharer) },
            { cc, lira, sharer -> listOf(lira, sharer, cc) },
            { cc, lira, sharer -> listOf(sharer, cc, lira) },
        )

        for (order in orders) {
            IncrementalLiraComponent().use { lira ->
                val cc = CongruenceClosureComponent()
                val sharer = EqualitySharingComponent(cc, lira)

                val f = cc.addFunctionSymbol()
                val x = cc.addConstant(sort = 1)
                val y = cc.addConstant(sort = 1)
                val fx = cc.addApplication(f, intArrayOf(x), sort = 2)
                val fy = cc.addApplication(f, intArrayOf(y), sort = 2)

                val vx = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
                val vy = lira.addRealVariable(lower = BigFraction.ZERO, upper = BigFraction.ONE)
                sharer.shareRealTerm(x, vx)
                sharer.shareRealTerm(y, vy)
                // b0: x = y (guarded via LIRA), and f(x) != f(y). Forces b0 = false and x != y.
                assertTrue(
                    lira.addGuardedRow(
                        Lit.make(0, true),
                        listOf(realTerm(vx, 1), realTerm(vy, -1)),
                        LinearOp.EQ,
                        BigFraction.ZERO,
                        reified = false,
                    ),
                )
                cc.separate(fx, fy)

                val session = SearchSession(order(cc, lira, sharer), atoms = SearchAtomRegistry(1))
                assertIs<ComponentResult.Consistent>(session.initialize())
                val sat = assertIs<SearchResult.Satisfied>(session.solve(1))
                assertEquals(false, session.boolValue(0))
                val xVal = assertNotNull(sat.model.valueOf(SearchExactRealValue(SourceRealId(vx))))
                val yVal = assertNotNull(sat.model.valueOf(SearchExactRealValue(SourceRealId(vy))))
                assertNotEquals(xVal, yVal)
            }
        }
    }

    @Test
    fun `shared merge contradicting already false shared equality literal should explain with false literals`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val a = cc.addConstant(sort = 1)
            val b = cc.addConstant(sort = 1)
            val va = lira.addIntVariable()
            val vb = lira.addIntVariable()
            sharer.shareIntTerm(a, va)
            sharer.shareIntTerm(b, vb)

            // Non-reified watch b0 -> (a = b) so CC does not conflict directly when shared eqLit is false.
            assertTrue(cc.addEqualityLiteral(Lit.make(0, true), a, b, reified = false))

            val session = startedSession(1, cc, lira, sharer)
            val sharedLit = assertNotNull(sharer.equalityLiteral(session, a, b))

            // Assert sharedLit = false at level 1, then push b0 = true at level 2.
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(sharedLit xor 1)))
            val conflict = assertIs<ComponentResult.Conflict>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            val clause = assertNotNull(conflict.explanation?.literals)
            for (lit in clause) {
                val positive = (lit and 1) == 0
                assertEquals(!positive, session.boolValue(lit ushr 1))
            }
        }
    }

    @Test
    fun `arrangement check should batch multiple CC disequalities into distinct integer values`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)

            val terms = IntArray(4) { cc.addConstant(sort = 1) }
            val vars = IntArray(4) { lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(3)) }
            for (i in terms.indices) sharer.shareIntTerm(terms[i], vars[i])
            for (i in terms.indices) {
                for (j in i + 1 until terms.size) {
                    cc.separate(terms[i], terms[j])
                }
            }

            val session = startedSession(0, cc, lira, sharer)
            val sat = assertIs<SearchResult.Satisfied>(session.solve(0))
            val values = vars.map { assertNotNull(sat.model.valueOf(SearchExactIntValue(SourceIntId(it)))) }
            assertEquals(4, values.toSet().size)
        }
    }

    @Test
    fun `arrangement check should allocate at most one split literal when multiple terms collide`() {
        IncrementalLiraComponent().use { lira ->
            val cc = CongruenceClosureComponent()
            val sharer = EqualitySharingComponent(cc, lira)
            val terms = IntArray(4) { cc.addConstant(sort = 1) }
            val vars = IntArray(4) { lira.addIntVariable(lower = bigIntOf(0), upper = bigIntOf(3)) }
            for (i in terms.indices) sharer.shareIntTerm(terms[i], vars[i])

            val atoms = SearchAtomRegistry(0)
            val session = SearchSession(listOf(cc, lira, sharer), atoms = atoms)
            assertIs<ComponentResult.Consistent>(session.initialize())
            assertIs<ComponentCheck.Feasible>(sharer.check(session))
            assertEquals(1, atoms.booleanCount)
            assertNotNull(sharer.nextBranch(session))
        }
    }
}
