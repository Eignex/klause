package com.eignex.klause.theory.smt

import com.eignex.klause.backtrack.NodeBudget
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
import kotlin.test.assertSame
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
    fun `algebraic datatypes should support constructors selectors testers acyclicity and model synthesis`() {
        SmtTermSession().use { smt ->
            val natSort = SmtTermSort.Datatype("Nat")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = natSort,
                        constructors = listOf(
                            SmtDatatypeConstructor("zero"),
                            SmtDatatypeConstructor("succ", listOf(SmtDatatypeField("pred", natSort))),
                        ),
                    ),
                ),
            )
            val zero = smt.construct(natSort, 0)
            val x = smt.declareConst("x", natSort)
            val y = smt.declareConst("y", natSort)
            val succX = smt.construct(natSort, 1, listOf(x))

            smt.assertFormula(smt.eq(y, succX))
            smt.assertFormula(smt.not(smt.eq(x, zero)))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            val xVal = sat.model.datatypeValue(x)
            val yVal = sat.model.datatypeValue(y)
            assertEquals("succ", xVal.constructor)
            assertEquals("succ", yVal.constructor)
            assertEquals(listOf(xVal), yVal.arguments)

            // Acyclicity refutes x = succ(x) under a temporary assumption without corrupting base state.
            val unsat = assertIs<SmtTermCheckResult.Unsatisfiable>(
                smt.checkSat(assumptions = listOf(smt.eq(x, succX))),
            )
            assertEquals(listOf(0), unsat.unsatAssumptionIndices)

            // Selector projection and tester consistency under push/pop.
            smt.push()
            smt.assertFormula(smt.not(smt.eq(smt.selectField(y, 1, 0), x)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat(assumptions = listOf(smt.isConstructor(y, 1))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat(assumptions = listOf(smt.isConstructor(y, 0))))
        }
    }

    @Test
    fun `algebraic datatypes should share fields with linear arithmetic and arrays`() {
        SmtTermSession().use { smt ->
            val optInt = SmtTermSort.Datatype("Option", listOf(SmtTermSort.Int))
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = optInt,
                        constructors = listOf(
                            SmtDatatypeConstructor("none"),
                            SmtDatatypeConstructor("some", listOf(SmtDatatypeField("val", SmtTermSort.Int))),
                        ),
                    ),
                ),
            )
            val arrSort = SmtTermSort.Array(SmtTermSort.Int, optInt)
            val a = smt.declareConst("a", arrSort)
            val i = smt.declareConst("i", SmtTermSort.Int)
            val v = smt.declareConst("v", SmtTermSort.Int)
            val updated = smt.store(a, i, smt.construct(optInt, 1, listOf(v)))
            val read = smt.select(updated, i)
            smt.assertFormula(smt.eq(v, smt.intConst(42)))
            smt.assertFormula(smt.isConstructor(read, 1))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            val dtVal = sat.model.datatypeValue(read)
            assertEquals("some", dtVal.constructor)
            assertEquals(listOf(SmtTermValue.Int(bigIntOf(42))), dtVal.arguments)

            val wrong = assertIs<SmtTermCheckResult.Unsatisfiable>(
                smt.checkSat(assumptions = listOf(smt.not(smt.eq(smt.selectField(read, 1, 0), smt.intConst(42))))),
            )
            assertEquals(listOf(0), wrong.unsatAssumptionIndices)
        }
    }

    @Test
    fun `mutually recursive cycle model synthesis should keep distinct constants distinct`() {
        SmtTermSession().use { smt ->
            val sortA = SmtTermSort.Datatype("A")
            val sortB = SmtTermSort.Datatype("B")
            val sortC = SmtTermSort.Datatype("C")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = sortA,
                        constructors = listOf(
                            SmtDatatypeConstructor("a0"),
                            SmtDatatypeConstructor("ab", listOf(SmtDatatypeField("toB", sortB))),
                        ),
                    ),
                    SmtDatatypeDeclaration(
                        sort = sortB,
                        constructors = listOf(
                            SmtDatatypeConstructor("b0"),
                            SmtDatatypeConstructor("bc", listOf(SmtDatatypeField("toC", sortC))),
                        ),
                    ),
                    SmtDatatypeDeclaration(
                        sort = sortC,
                        constructors = listOf(
                            SmtDatatypeConstructor("c0"),
                            SmtDatatypeConstructor("ca", listOf(SmtDatatypeField("toA", sortA))),
                        ),
                    ),
                ),
            )
            val a1 = smt.declareConst("a1", sortA)
            val a2 = smt.declareConst("a2", sortA)
            val a3 = smt.declareConst("a3", sortA)
            smt.assertFormula(smt.distinct(listOf(a1, a2, a3)))
            smt.assertFormula(smt.isConstructor(a1, 1))
            smt.assertFormula(smt.isConstructor(a2, 1))
            smt.assertFormula(smt.isConstructor(a3, 1))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            val values = setOf(sat.model.datatypeValue(a1), sat.model.datatypeValue(a2), sat.model.datatypeValue(a3))
            assertEquals(3, values.size)
        }
    }

    @Test
    fun `interrupted exhaustiveness emission should not skip exhaustiveness on a later checkSat`() {
        SmtTermSession().use { smt ->
            val color = SmtTermSort.Datatype("Color")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = color,
                        constructors = listOf(
                            SmtDatatypeConstructor("red"),
                            SmtDatatypeConstructor("green"),
                        ),
                    ),
                ),
            )
            val c = smt.declareConst("c", color)
            smt.assertFormula(smt.not(smt.isConstructor(c, 0)))
            smt.assertFormula(smt.not(smt.isConstructor(c, 1)))

            // Sweep tiny work limits so cancellation interrupts right inside ensureExhaustiveness/addLemma.
            for (limit in 1L..12L) {
                val res = smt.checkSat(workLimit = limit)
                if (res is SmtTermCheckResult.Unsatisfiable) break
                assertIs<SmtTermCheckResult.Unknown>(res)
            }
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `mutually recursive model synthesis should account for unequal base tree depths`() {
        SmtTermSession().use { smt ->
            val sortA = SmtTermSort.Datatype("A")
            val sortB = SmtTermSort.Datatype("B")
            val sortC = SmtTermSort.Datatype("C")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = sortA,
                        constructors = listOf(
                            SmtDatatypeConstructor("a"),
                            SmtDatatypeConstructor("ab", listOf(SmtDatatypeField("toB", sortB))),
                        ),
                    ),
                    SmtDatatypeDeclaration(
                        sort = sortB,
                        constructors = listOf(
                            SmtDatatypeConstructor("bc", listOf(SmtDatatypeField("toC", sortC))),
                        ),
                    ),
                    SmtDatatypeDeclaration(
                        sort = sortC,
                        constructors = listOf(
                            SmtDatatypeConstructor("ca", listOf(SmtDatatypeField("toA", sortA))),
                        ),
                    ),
                ),
            )
            val x = smt.declareConst("x", sortA)
            val z = smt.declareConst("z", sortC)
            val caX = smt.construct(sortC, 0, listOf(x))
            smt.assertFormula(smt.isConstructor(x, 1))
            smt.assertFormula(smt.distinct(listOf(caX, z)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            assertNotEquals(sat.model.datatypeValue(caX), sat.model.datatypeValue(z))
        }
    }

    @Test
    fun `interrupted boolean selector registration should retry on subsequent checkSat`() {
        SmtTermSession().use { smt ->
            val box = SmtTermSort.Datatype("Box")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = box,
                        constructors = listOf(
                            SmtDatatypeConstructor("box", listOf(SmtDatatypeField("field", SmtTermSort.Bool))),
                        ),
                    ),
                ),
            )
            val b1 = smt.declareConst("b1", box)
            val b2 = smt.declareConst("b2", box)
            val b3 = smt.declareConst("b3", box)
            smt.assertFormula(smt.distinct(listOf(b1, b2, b3)))

            for (limit in 1L..25L) {
                val res = smt.checkSat(workLimit = limit)
                if (res is SmtTermCheckResult.Unsatisfiable) break
                assertIs<SmtTermCheckResult.Unknown>(res)
            }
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
    fun `datatype occurs check should reject cycles through array fields`() {
        SmtTermSession().use { smt ->
            val d = SmtTermSort.Datatype("D")
            val arrSort = SmtTermSort.Array(SmtTermSort.Bool, d)
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = d,
                        constructors = listOf(
                            SmtDatatypeConstructor("leaf"),
                            SmtDatatypeConstructor("node", listOf(SmtDatatypeField("children", arrSort))),
                        ),
                    ),
                ),
            )
            val a = smt.declareConst("a", arrSort)
            val read = smt.select(a, smt.boolConst(true))
            val node = smt.construct(d, 1, listOf(a))

            smt.push()
            smt.assertFormula(smt.eq(read, node))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
            smt.pop()

            smt.assertFormula(smt.eq(read, smt.construct(d, 0, emptyList())))
            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `datatype occurs check should reject cycles through nested array fields`() {
        SmtTermSession().use { smt ->
            val d = SmtTermSort.Datatype("D")
            val innerArr = SmtTermSort.Array(SmtTermSort.Bool, d)
            val outerArr = SmtTermSort.Array(SmtTermSort.Bool, innerArr)
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = d,
                        constructors = listOf(
                            SmtDatatypeConstructor("leaf"),
                            SmtDatatypeConstructor("node", listOf(SmtDatatypeField("grid", outerArr))),
                        ),
                    ),
                ),
            )
            val a = smt.declareConst("a", outerArr)
            val inner = smt.select(a, smt.boolConst(true))
            val leafRead = smt.select(inner, smt.boolConst(false))
            val node = smt.construct(d, 1, listOf(a))

            smt.assertFormula(smt.eq(leafRead, node))
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    @Test
    fun `recursive datatype model construction should share witness spines across unrestricted classes`() {
        SmtTermSession().use { smt ->
            val nat = SmtTermSort.Datatype("Nat")
            smt.declareDatatypes(
                listOf(
                    SmtDatatypeDeclaration(
                        sort = nat,
                        constructors = listOf(
                            SmtDatatypeConstructor("zero"),
                            SmtDatatypeConstructor("succ", listOf(SmtDatatypeField("pred", nat))),
                        ),
                    ),
                ),
            )
            val vars = List(100) { i -> smt.declareConst("x$i", nat) }
            for (v in vars) smt.assertFormula(smt.isConstructor(v, 1))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            val predsWithDepth = vars.map { v ->
                val value = assertIs<SmtTermValue.Datatype>(sat.model.value(v))
                assertEquals("succ", value.constructor)
                val pred = assertIs<SmtTermValue.Datatype>(value.arguments.single())
                var depth = 0
                var cursor = pred
                while (cursor.constructor == "succ") {
                    depth++
                    cursor = assertIs<SmtTermValue.Datatype>(cursor.arguments.single())
                }
                assertEquals("zero", cursor.constructor)
                pred to depth
            }.sortedBy { it.second }

            for (i in 1 until predsWithDepth.size) {
                val (prev, prevDepth) = predsWithDepth[i - 1]
                val (curr, currDepth) = predsWithDepth[i]
                assertTrue(currDepth > prevDepth)
                var cursor = curr
                repeat(currDepth - prevDepth) {
                    cursor = assertIs<SmtTermValue.Datatype>(cursor.arguments.single())
                }
                assertSame(prev, cursor)
            }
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
    fun `root clauses and distinct over uninterpreted and datatype sorts should preserve soundness across push and pop`() {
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
    fun `boolean junctions xor and ite should fold constants and complements soundly`() {
        SmtTermSession().use { smt ->
            val p = smt.declareConst("p", SmtTermSort.Bool)
            val t = smt.boolConst(true)
            val f = smt.boolConst(false)

            val checks = listOf(
                Triple(smt.and(listOf(t, p)), true, false),
                Triple(smt.and(listOf(f, p)), false, false),
                Triple(smt.and(listOf(p, smt.not(p))), false, false),
                Triple(smt.and(listOf(t, t)), true, true),
                Triple(smt.or(listOf(t, p)), true, true),
                Triple(smt.or(listOf(f, p)), true, false),
                Triple(smt.or(listOf(p, smt.not(p))), true, true),
                Triple(smt.or(listOf(f, f)), false, false),
                Triple(smt.xor(f, p), true, false),
                Triple(smt.xor(t, p), false, true),
                Triple(smt.xor(p, p), false, false),
                Triple(smt.xor(p, smt.not(p)), true, true),
                Triple(smt.ite(p, t, f), true, false),
                Triple(smt.ite(p, f, t), false, true),
                Triple(smt.ite(t, p, f), true, false),
                Triple(smt.ite(f, p, f), false, false),
            )

            smt.push()
            smt.assertFormula(p)
            val satTrue = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            for ((term, expectedWhenTrue, _) in checks) {
                assertEquals(expectedWhenTrue, satTrue.model.boolValue(term))
            }
            smt.pop()

            smt.push()
            smt.assertFormula(smt.not(p))
            val satFalse = assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
            for ((term, _, expectedWhenFalse) in checks) {
                assertEquals(expectedWhenFalse, satFalse.model.boolValue(term))
            }
            smt.pop()
        }
    }
}
