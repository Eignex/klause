package com.eignex.klause.theory.smt

import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class SmtTermSessionTest {
    @Test
    fun `push and pop should retract scoped assertions while retaining learned clauses`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            val y = smt.declareConst("y", SmtTermSort.Int)
            val f = smt.declareFun("f", listOf(SmtTermSort.Int), SmtTermSort.Int)

            smt.assertFormula(smt.ge(x, smt.intConst(0)))
            smt.assertFormula(smt.le(x, smt.intConst(1)))
            smt.assertFormula(smt.ge(y, smt.intConst(0)))
            smt.assertFormula(smt.le(y, smt.intConst(1)))
            smt.assertFormula(smt.distinct(listOf(smt.apply(f, listOf(x)), smt.apply(f, listOf(y)))))

            smt.push()
            smt.assertFormula(smt.eq(x, y))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            val retainedAfterUnsat = smt.learnedClauseCount
            smt.pop()

            assertEquals(0, smt.scopeDepth)
            assertTrue(smt.learnedClauseCount >= retainedAfterUnsat)

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertNotEquals(sat.model.intValue(x), sat.model.intValue(y))
        }
    }

    @Test
    fun `checkSat with named assertions and assumptions should return exact unsat core and assumptions`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            val y = smt.declareConst("y", SmtTermSort.Int)
            val z = smt.declareConst("z", SmtTermSort.Int)

            smt.assertFormula(smt.ge(x, smt.intConst(10)), name = "lower_x")
            smt.assertFormula(smt.eq(y, smt.intConst(42)), name = "unrelated_y")
            smt.assertFormula(smt.le(z, smt.intConst(100)), name = "unrelated_z")

            val a0 = smt.ge(y, smt.intConst(0))
            val a1 = smt.le(x, smt.intConst(5))
            val result = smt.checkSat(assumptions = listOf(a0, a1))
            val unsat = assertIs<SmtTermCheckResult.Unsatisfiable>(result)
            assertEquals(listOf("lower_x"), unsat.unsatCore)
            assertEquals(listOf(1), unsat.unsatAssumptionIndices)

            // Without the conflicting assumption, the session remains satisfiable.
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(assumptions = listOf(a0)))
            assertTrue(sat.model.intValue(x) >= bigIntOf(10))
            assertEquals(bigIntOf(42), sat.model.intValue(y))
        }
    }

    @Test
    fun `combined EUF LIRA and extensional arrays should decide mixed ground constraints`() {
        SmtTermSession().use { smt ->
            val arrSort = SmtTermSort.Array(SmtTermSort.Int, SmtTermSort.Real)
            val a = smt.declareConst("a", arrSort)
            val i = smt.declareConst("i", SmtTermSort.Int)
            val j = smt.declareConst("j", SmtTermSort.Int)
            val r = smt.declareConst("r", SmtTermSort.Real)

            val updated = smt.store(a, i, r)
            smt.assertFormula(smt.eq(j, smt.add(listOf(i, smt.intConst(1)))))
            smt.assertFormula(smt.gt(r, smt.realConst(BigFraction.of(1L, 2L))))
            smt.assertFormula(smt.lt(r, smt.realConst(1L)))
            smt.assertFormula(smt.eq(smt.select(a, j), smt.toReal(i)))

            smt.push()
            smt.assertFormula(smt.not(smt.eq(smt.select(updated, j), smt.toReal(i))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            val rv = sat.model.realValue(r)
            assertTrue(rv > BigFraction.of(1L, 2L) && rv < BigFraction.ONE)
            assertEquals(sat.model.intValue(i) + BIG_ONE, sat.model.intValue(j))
        }
    }

    @Test
    fun `boolean domain cardinality should refute three distinct boolean uninterpreted function outputs`() {
        SmtTermSession().use { smt ->
            val f = smt.declareFun("f", listOf(SmtTermSort.Bool), SmtTermSort.Int)
            val b1 = smt.declareConst("b1", SmtTermSort.Bool)
            val b2 = smt.declareConst("b2", SmtTermSort.Bool)
            val b3 = smt.declareConst("b3", SmtTermSort.Bool)

            smt.assertFormula(
                smt.distinct(
                    listOf(
                        smt.apply(f, listOf(b1)),
                        smt.apply(f, listOf(b2)),
                        smt.apply(f, listOf(b3)),
                    ),
                ),
            )
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `non-boolean ite should respect condition polarity across scopes`() {
        SmtTermSession().use { smt ->
            val c = smt.declareConst("c", SmtTermSort.Bool)
            val x = smt.declareConst("x", SmtTermSort.Int)
            val chosen = smt.ite(c, smt.intConst(7), smt.intConst(11))
            smt.assertFormula(smt.eq(x, chosen))

            val satTrue = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(assumptions = listOf(c)))
            assertEquals(bigIntOf(7), satTrue.model.intValue(x))

            val satFalse = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(assumptions = listOf(smt.not(c))))
            assertEquals(bigIntOf(11), satFalse.model.intValue(x))
            assertFalse(satFalse.model.boolValue(c))
        }
    }

    @Test
    fun `work limit should return unknown cleanly without corrupting subsequent queries`() {
        var charged = 0L
        val meter = ExecutionControl(
            cancellationPredicate = { false },
            accounting = WorkMeter { charged += it },
        )
        SmtTermSession(meter).use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            smt.assertFormula(smt.ge(x, smt.intConst(0)))
            val limited = smt.checkSat(workLimit = 1L)
            assertIs<SmtTermCheckResult.Unknown>(limited)
            assertTrue(charged > 0L)

            val unlimited = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertTrue(unlimited.model.intValue(x) >= BIG_ZERO)
        }
    }

    @Test
    fun `node budget should limit incremental search and report unknown when exhausted`() {
        SmtTermSession().use { smt ->
            // 4 pigeons in 3 holes requires branching decisions before refutation.
            val vars = Array(4) { p -> Array(3) { h -> smt.declareConst("p_${p}_$h", SmtTermSort.Bool) } }
            for (p in 0 until 4) smt.assertFormula(smt.or(vars[p].toList()))
            for (h in 0 until 3) {
                for (a in 0 until 4) {
                    for (b in a + 1 until 4) {
                        smt.assertFormula(smt.or(listOf(smt.not(vars[a][h]), smt.not(vars[b][h]))))
                    }
                }
            }
            val budget = NodeBudget(1L)
            val stopped = assertIs<SmtTermCheckResult.Unknown>(smt.checkSat(nodeBudget = budget))
            assertEquals("node limit", stopped.reason)
            assertTrue(budget.exhausted())
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `tableau GMI cut in term session should refute guarded fractional integer system with minimal core`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            val y = smt.declareConst("y", SmtTermSort.Int)
            val z = smt.declareConst("z", SmtTermSort.Int)
            val u = smt.declareConst("u", SmtTermSort.Int)
            val first = smt.add(
                listOf(
                    smt.mul(bigIntOf(4), x),
                    y,
                    smt.mul(bigIntOf(-5), z),
                ),
            )
            val second = smt.add(
                listOf(
                    smt.mul(bigIntOf(4), x),
                    smt.mul(bigIntOf(-1), y),
                    smt.mul(bigIntOf(-3), z),
                ),
            )
            smt.assertFormula(smt.eq(u, smt.intConst(7)), name = "unrelated")
            smt.assertFormula(smt.le(first, smt.intConst(2)), name = "upper_first")
            smt.assertFormula(smt.ge(second, smt.intConst(1)), name = "lower_second")
            smt.assertFormula(smt.le(second, smt.intConst(2)), name = "upper_second")

            val guard = smt.ge(first, smt.intConst(1))
            val unsat = assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat(assumptions = listOf(guard)))
            assertEquals(listOf(0), unsat.unsatAssumptionIndices)
            assertFalse("unrelated" in unsat.unsatCore)
        }
    }

    @Test
    fun `cancelled assertFormula should not drop clause on subsequent checkSat`() {
        var stop = false
        SmtTermSession(ExecutionControl(Cancellation { stop })).use { smt ->
            val p = smt.declareConst("p", SmtTermSort.Bool)
            smt.assertFormula(p)
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())

            stop = true
            smt.assertFormula(smt.not(p))
            assertIs<SmtTermCheckResult.Unknown>(smt.checkSat())

            stop = false
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `cancelled pop should not drop scope deactivation on subsequent checkSat`() {
        var stop = false
        SmtTermSession(ExecutionControl(Cancellation { stop })).use { smt ->
            val p = smt.declareConst("p", SmtTermSort.Bool)
            smt.push()
            smt.assertFormula(p)
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())

            stop = true
            smt.pop()
            assertIs<SmtTermCheckResult.Unknown>(smt.checkSat())

            stop = false
            smt.assertFormula(smt.not(p))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertFalse(sat.model.boolValue(p))
        }
    }

    @Test
    fun `heuristic branching and restarts should decide combinatorial EUF coloring across push and pop`() {
        SmtTermSession().use { smt ->
            val u = SmtTermSort.Uninterpreted("Color")
            val colors = List(3) { i -> smt.declareConst("c$i", u) }
            smt.assertFormula(smt.distinct(colors))

            val vertices = List(4) { i -> smt.declareConst("v$i", u) }
            for (v in vertices) {
                smt.assertFormula(smt.or(colors.map { c -> smt.eq(v, c) }))
            }
            val edges = listOf(0 to 1, 1 to 2, 2 to 0, 0 to 3, 1 to 3)
            for ((a, b) in edges) {
                smt.assertFormula(smt.not(smt.eq(vertices[a], vertices[b])))
            }

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            for ((a, b) in edges) {
                assertFalse(sat.model.representative(vertices[a]) == sat.model.representative(vertices[b]))
            }

            // Adding the last edge of K4 makes 3-coloring unsatisfiable.
            smt.push()
            smt.assertFormula(smt.not(smt.eq(vertices[2], vertices[3])))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            val satAgain = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            for ((a, b) in edges) {
                assertFalse(satAgain.model.representative(vertices[a]) == satAgain.model.representative(vertices[b]))
            }
        }
    }

    @Test
    fun `extensional arrays should enforce upward read-over-write across equated stores`() {
        SmtTermSession().use { smt ->
            val idxSort = SmtTermSort.Uninterpreted("Index")
            val elemSort = SmtTermSort.Uninterpreted("Element")
            val arrSort = SmtTermSort.Array(idxSort, elemSort)
            val a1 = smt.declareConst("a1", arrSort)
            val a2 = smt.declareConst("a2", arrSort)
            val i1 = smt.declareConst("i1", idxSort)
            val v1 = smt.declareConst("v1", elemSort)

            smt.assertFormula(smt.eq(smt.store(a1, i1, v1), smt.store(a2, i1, v1)))
            smt.assertFormula(smt.distinct(listOf(a1, a2)))

            // Since store(a1, i1, v1) = store(a2, i1, v1) and a1 != a2, a1 and a2 must differ at i1.
            smt.push()
            smt.assertFormula(smt.eq(smt.select(a1, i1), smt.select(a2, i1)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertNotEquals(
                sat.model.representative(smt.select(a1, i1)),
                sat.model.representative(smt.select(a2, i1)),
            )
        }
    }

    @Test
    fun `extensional model equality should equate redundant store without array disequality or sharing`() {
        SmtTermSession().use { smt ->
            val arrSort = SmtTermSort.Array(SmtTermSort.Int, SmtTermSort.Int)
            val a = smt.declareConst("a", arrSort)
            val i = smt.declareConst("i", SmtTermSort.Int)
            val redundant = smt.store(a, i, smt.select(a, i))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertTrue(sat.model.areEqual(a, redundant))
            assertEquals(sat.model.value(a), sat.model.value(redundant))
        }
    }

    @Test
    fun `extensional model equality should equate commuting stores and distinguish disequal arrays`() {
        SmtTermSession().use { smt ->
            val arrSort = SmtTermSort.Array(SmtTermSort.Int, SmtTermSort.Int)
            val a = smt.declareConst("a", arrSort)
            val b = smt.declareConst("b", arrSort)
            val i = smt.declareConst("i", SmtTermSort.Int)
            val j = smt.declareConst("j", SmtTermSort.Int)
            smt.assertFormula(smt.distinct(listOf(i, j)))
            smt.assertFormula(smt.distinct(listOf(a, b)))
            val c1 = smt.store(smt.store(a, i, smt.intConst(1)), j, smt.intConst(2))
            val c2 = smt.store(smt.store(a, j, smt.intConst(2)), i, smt.intConst(1))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertTrue(sat.model.areEqual(c1, c2))
            assertEquals(sat.model.value(c1), sat.model.value(c2))
            assertFalse(sat.model.areEqual(a, b))
            assertNotEquals(sat.model.value(a), sat.model.value(b))
        }
    }

    @Test
    fun `distinct over many repeated integer terms should return false without integer overflow`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)

            smt.push()
            smt.assertFormula(smt.distinct(List(46_342) { x }))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            smt.assertFormula(smt.distinct(List(46_342) { smt.intConst(0) }))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `linear addition over many distinct variables should scale linearly and respect cancellation`() {
        var limit = 0L
        var work = 0L
        val control = ExecutionControl(
            Cancellation { limit > 0L && work >= limit },
            WorkMeter { if (limit > 0L) work += it },
        )
        SmtTermSession(control).use { smt ->
            val vars = List(1_000) { i -> smt.declareConst("x$i", SmtTermSort.Int) }

            limit = 5_000L
            work = 0L
            val forward = smt.add(vars)
            val reverse = smt.add(vars.asReversed())
            limit = 0L

            smt.push()
            smt.assertFormula(smt.not(smt.eq(forward, reverse)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            val cancelled = smt.add(listOf(vars[0], smt.neg(vars[0]), smt.intConst(7)))
            smt.assertFormula(smt.not(smt.eq(cancelled, smt.intConst(7))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())

            limit = 500L
            work = 0L
            assertFailsWith<CancellationException> { smt.add(vars) }
        }
    }

    @Test
    fun `incremental declarations between checkSat calls should batch columns across push and pop`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Real)
            smt.assertFormula(smt.ge(x, smt.realConst(1)))
            val first = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertTrue(first.model.realValue(x) >= BigFraction.ONE)

            smt.push()
            val reals = List(32) { i -> smt.declareConst("r$i", SmtTermSort.Real) }
            val ints = List(32) { i -> smt.declareConst("k$i", SmtTermSort.Int) }
            for (i in reals.indices) {
                smt.assertFormula(smt.ge(reals[i], smt.realConst(i.toLong())))
                smt.assertFormula(smt.le(reals[i], smt.realConst(i + 1L)))
                smt.assertFormula(smt.eq(ints[i], smt.intConst(i.toLong())))
            }
            smt.assertFormula(smt.ge(smt.add(listOf(reals.first(), reals.last())), smt.realConst(31)))
            val second = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertEquals(BIG_ZERO, second.model.intValue(ints.first()))
            assertEquals(bigIntOf(31), second.model.intValue(ints.last()))
            smt.pop()

            val postPop = List(32) { i -> smt.declareConst("p$i", SmtTermSort.Real) }
            smt.assertFormula(smt.ge(postPop.last(), smt.realConst(5)))
            smt.assertFormula(smt.lt(postPop.last(), smt.realConst(5)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `root clauses and distinct over uninterpreted and datatype sorts preserve soundness across push and pop`() {
        SmtTermSession().use { smt ->
            val u = SmtTermSort.Uninterpreted("U")
            val color = SmtTermSort.Datatype("Color")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = color,
                        constructors = listOf(
                            SmtDatatypeConstructor("red"),
                            SmtDatatypeConstructor("green"),
                            SmtDatatypeConstructor("blue"),
                        ),
                    ),
                ),
            )
            val cs = List(5) { i -> smt.declareConst("u$i", u) }
            val c = smt.declareConst("c", color)
            val red = smt.construct(color, 0, emptyList())
            val green = smt.construct(color, 1, emptyList())
            val blue = smt.construct(color, 2, emptyList())

            // Direct constructor tester applications constant-fold cleanly.
            assertEquals(smt.boolConst(true), smt.isConstructor(red, 0))
            assertEquals(smt.boolConst(false), smt.isConstructor(green, 0))

            smt.assertRootDistinct(cs)
            smt.assertRootClause(listOf(smt.isConstructor(c, 0), smt.isConstructor(c, 2)))
            smt.assertFormula(smt.not(smt.eq(c, red)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            val distinctVals = cs.map { sat.model.value(it) }.toSet()
            assertEquals(5, distinctVals.size)
            assertEquals("blue", sat.model.datatypeValue(c).constructor)

            smt.push()
            smt.assertFormula(smt.eq(cs[1], cs[4]))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            smt.push()
            smt.assertFormula(smt.or(listOf(smt.eq(c, red), smt.eq(c, green))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertEquals(blue, smt.construct(color, 2, emptyList()))
        }
    }

    @Test
    fun `root distinctness conflict on already equated constants should persist across repeated queries`() {
        SmtTermSession().use { smt ->
            val u = SmtTermSort.Uninterpreted("U")
            val a = smt.declareConst("a", u)
            val b = smt.declareConst("b", u)
            val c = smt.declareConst("c", u)

            smt.assertFormula(smt.eq(a, b))
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())

            smt.assertRootDistinct(listOf(a, b, c))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `learned clause reduction bounds retained clauses across restarts and push pop`() {
        fun assertPigeonhole(smt: SmtTermSession, pigeons: Int, holes: Int): List<List<SmtTerm>> {
            val vars = List(pigeons) { p -> List(holes) { h -> smt.declareConst("p_${p}_$h", SmtTermSort.Bool) } }
            for (p in 0 until pigeons) smt.assertFormula(smt.or(vars[p]))
            for (h in 0 until holes) {
                for (p1 in 0 until pigeons) {
                    for (p2 in p1 + 1 until pigeons) {
                        smt.assertFormula(smt.or(listOf(smt.not(vars[p1][h]), smt.not(vars[p2][h]))))
                    }
                }
            }
            return vars
        }

        fun runPigeonhole(limit: Int): Int = SmtTermSession(
            ExecutionControl.Never,
            recorder = null,
            learnedClauseLimit = limit,
        ).use { smt ->
            val guard = smt.declareConst("g", SmtTermSort.Bool)
            smt.assertFormula(guard)
            smt.push()
            assertPigeonhole(smt, pigeons = 7, holes = 6)
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            assertTrue(smt.lastCheckRestarts > 0L)
            val retained = smt.learnedClauseCount
            smt.pop()

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertEquals(true, sat.model.boolValue(guard))
            retained
        }

        val uncappedRetained = runPigeonhole(limit = 100_000)
        val cappedRetained = runPigeonhole(limit = 4)

        assertTrue(cappedRetained < uncappedRetained)
    }

    @Test
    fun `repeated checkSat on a root-unsatisfiable EUF session should remain unsatisfiable`() {
        SmtTermSession().use { smt ->
            val sort = SmtTermSort.Uninterpreted("U")
            val f = smt.declareFun("f", listOf(sort), sort)
            val u = smt.declareConst("u", sort)
            val v = smt.declareConst("v", sort)
            val w = smt.declareConst("w", sort)
            val fw = smt.apply(f, listOf(w))

            smt.assertFormula(smt.not(smt.eq(smt.apply(f, listOf(v)), smt.apply(f, listOf(u)))))
            smt.assertFormula(smt.eq(v, fw))
            smt.assertFormula(smt.eq(u, fw))

            repeat(3) {
                assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            }
            smt.push()
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())

            smt.reset()
            val fresh = smt.declareConst("fresh", SmtTermSort.Bool)
            smt.assertFormula(fresh)
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `repeated checkSat on root-unsatisfiable Boolean clauses should remain unsatisfiable`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Bool)
            val y = smt.declareConst("y", SmtTermSort.Bool)
            smt.assertFormula(smt.or(listOf(x, y)))
            smt.assertFormula(smt.or(listOf(x, smt.not(y))))
            smt.assertFormula(smt.or(listOf(smt.not(x), y)))
            smt.assertFormula(smt.or(listOf(smt.not(x), smt.not(y))))

            repeat(4) {
                assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            }
        }
    }

    @Test
    fun `EUF refutation inside a pushed scope should remain unsatisfiable until popped and then succeed`() {
        SmtTermSession().use { smt ->
            val sort = SmtTermSort.Uninterpreted("U")
            val f = smt.declareFun("f", listOf(sort), sort)
            val u = smt.declareConst("u", sort)
            val v = smt.declareConst("v", sort)
            val w = smt.declareConst("w", sort)
            val fw = smt.apply(f, listOf(w))

            smt.push()
            smt.assertFormula(smt.not(smt.eq(smt.apply(f, listOf(v)), smt.apply(f, listOf(u)))))
            smt.assertFormula(smt.eq(v, fw))
            smt.assertFormula(smt.eq(u, fw))
            repeat(3) {
                assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            }
            smt.pop()
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `Boolean clause refutation inside a pushed scope should remain unsatisfiable until popped and then succeed`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Bool)
            val y = smt.declareConst("y", SmtTermSort.Bool)

            smt.push()
            smt.assertFormula(smt.or(listOf(x, y)))
            smt.assertFormula(smt.or(listOf(x, smt.not(y))))
            smt.assertFormula(smt.or(listOf(smt.not(x), y)))
            smt.assertFormula(smt.or(listOf(smt.not(x), smt.not(y))))
            repeat(4) {
                assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            }
            smt.pop()
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
        }
    }
}
