package com.eignex.klause.theory.smt

import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SmtTermSessionDatatypeTest {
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
}
