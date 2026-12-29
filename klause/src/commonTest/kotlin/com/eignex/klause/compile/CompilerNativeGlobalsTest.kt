package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.IntLit
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.allDifferent
import com.eignex.klause.schema.allDifferentOpt
import com.eignex.klause.schema.disjunctive
import com.eignex.klause.schema.disjunctiveOpt
import com.eignex.klause.schema.gcc
import com.eignex.klause.schema.gccOpt
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.implies
import com.eignex.klause.schema.not
import com.eignex.klause.schema.notTable
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.table
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerNativeGlobalsTest {
    @Test
    fun `shifted positions should retain a native distinct relation even with aliases`() {
        class S : VariableSchema() {
            val x by intVar(0, 1)
            val y by intVar(0, 1)
            val rule by constraint { allDifferent(x, x + 1, y + 1) }
        }
        val source = S().compile().problem

        assertTrue(assertIs<AllDifferent>(source.factors.single()).isAffine)
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(listOf(0L to 1L), samples.map { it.intValue(0) to it.intValue(1) }.toList())
    }

    @Test
    fun `reified shifted distinctness should detect equality in either polarity`() {
        class S : VariableSchema() {
            val x by intVar(0, 1)
            val y by intVar(1, 1)
            val b by boolVar()
            val rule by constraint { b iff allDifferent(x + 1, y) }
        }
        val source = S().compile().problem

        assertTrue(source.factors.filterIsInstance<AllDifferent>().single().isAffine)
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(setOf(0L to false, 1L to true), samples.map { it.intValue(0) to it.boolValue(0) }.toSet())
    }

    @Test
    fun `aliased shifted positions should collide only when both are present`() {
        class S : VariableSchema() {
            val x by intVar(0, 0)
            val p by boolVar()
            val q by boolVar()
            val rule by constraint {
                val shifted = x + 1
                allDifferentOpt(listOf(shifted, shifted), listOf(p, q))
            }
        }
        val source = S().compile().problem
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))

        assertTrue(source.factors.any { it is AllDifferent })
        val presences = samples.map { it.boolValue(0) to it.boolValue(1) }.toSet()
        assertEquals(setOf(false to false, false to true, true to false), presences)
    }

    @Test
    fun `mandatory counts should retain multiplicity and allow uncovered values`() {
        class S : VariableSchema() {
            val x by intVar(1, 2)
            val y by intVar(1, 3)
            val rule by constraint { gcc(listOf(x, x, y), mapOf(1 to 2..2, 2 to 0..0)) }
        }
        val source = S().compile().problem

        assertFalse(assertIs<GlobalCardinality>(source.factors.single()).closed)
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(listOf(1L to 3L), samples.map { it.intValue(0) to it.intValue(1) }.toList())
    }

    @Test
    fun `a reified count should accept a repeated affine term beyond signed word range`() {
        class S : VariableSchema() {
            val x by intVar(Long.MAX_VALUE, Long.MAX_VALUE)
            val b by boolVar()
            val rule by constraint {
                val outside = x + 1
                b iff gcc(listOf(outside, outside), mapOf(1 to 0..0))
            }
        }
        val source = S().compile().problem
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))

        assertTrue(samples.single().boolValue(0))
    }

    @Test
    fun `an absent uncovered item should not violate a closed cover`() =
        assertOptionalCount(0L, firstPresent = true, secondPresent = false, holds = true)

    @Test
    fun `an absent matching item should not contribute to a lower bound`() =
        assertOptionalCount(0L, firstPresent = false, secondPresent = false, holds = false)

    @Test
    fun `a present uncovered item should violate a closed cover even when counts hold`() =
        assertOptionalCount(0L, firstPresent = true, secondPresent = true, holds = false)

    @Test
    fun `a covered item can still miss a required count`() =
        assertOptionalCount(1L, firstPresent = true, secondPresent = false, holds = false)

    private fun assertOptionalCount(value: Long, firstPresent: Boolean, secondPresent: Boolean, holds: Boolean) {
        class S : VariableSchema() {
            val x by intVar(0, 1)
            val y by intVar(3, 3)
            val p by boolVar()
            val q by boolVar()
            val b by boolVar()
            val rule by constraint {
                b iff gccOpt(listOf(x + 1, y), mapOf(1 to 1..1, 2 to 0..1), listOf(p, q), closed = true)
            }
        }
        val source = S().compile().problem
        val baked = source.bake()

        assertTrue(source.factors.filterIsInstance<GlobalCardinality>().single().countVars != null)
        assertFalse(source.factors.any { it is Element })
        val inputs = mapOf(0 to firstPresent, 1 to secondPresent)
        assertIs<SolveResult.Sat>(solveUnder(baked, mapOf(0 to value), inputs + (2 to holds)))
        assertIs<SolveResult.Unsat>(solveUnder(baked, mapOf(0 to value), inputs + (2 to !holds)))
    }

    @Test
    fun `allowed rows should filter inconsistent aliases and constants before reification`() =
        assertFilteredTable(negative = false)

    @Test
    fun `conflicts should filter inconsistent aliases and constants before reification`() =
        assertFilteredTable(negative = true)

    private fun assertFilteredTable(negative: Boolean) {
        class S : VariableSchema() {
            val x by intVar(0, 1)
            val b by boolVar()
            val rule by constraint {
                val vars = listOf(x, x, IntLit(2))
                val rows = listOf(listOf(0, 0, 2), listOf(1, 0, 2), listOf(1, 1, 3))
                b iff (if (negative) notTable(vars, rows) else table(vars, rows))
            }
        }
        val source = S().compile().problem
        val body = source.factors.filterIsInstance<Reified>().single().body

        if (negative) assertIs<ConflictTable>(body) else assertIs<Table>(body)
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        val results = samples.map { it.intValue(0) to it.boolValue(0) }.toSet()
        assertEquals(setOf(0L to !negative, 1L to negative), results)
    }

    @Test
    fun `negating an asserted table should select the conflict relation`() {
        class S : VariableSchema() {
            val x by intVar(0, 1)
            val rule by constraint { !table(listOf(x), listOf(listOf(0))) }
        }

        assertIs<ConflictTable>(S().compile().problem.factors.single())
    }

    @Test
    fun `an impossible unary schedule should exclude its shared guard`() {
        class S : VariableSchema() {
            val a by intVar(0, 2)
            val c by intVar(0, 2)
            val d by intVar(0, 2)
            val e by intVar(0, 2)
            val b by boolVar()
            val rule by constraint { b implies disjunctive(listOf(a, c, d, e), listOf(1, 1, 1, 1)) }
        }
        val source = S().compile().problem
        val unary = assertIs<Cumulative>(source.factors.single())

        assertTrue(unary.unary)
        assertEquals(listOf(Lit.make(0, true)), unary.presents.distinct())
        val baked = source.bake()
        assertIs<SolveResult.Unsat>(solveUnder(baked, bools = mapOf(0 to true)))
        assertIs<SolveResult.Sat>(solveUnder(baked, bools = mapOf(0 to false)))
    }

    @Test
    fun `only overlapping present tasks of positive duration should witness a false unary relation`() {
        class S : VariableSchema() {
            val x by intVar(0, 0)
            val y by intVar(1, 2)
            val p by boolVar()
            val b by boolVar()
            val rule by constraint {
                b iff disjunctiveOpt(listOf(x, y, x), listOf(2, 1, 0), listOf(p, p, !p))
            }
        }
        val source = S().compile().problem
        val baked = source.bake()

        assertTrue(source.factors.filterIsInstance<Cumulative>().single().unary)
        val samples = BacktrackSolver(baked).enumerate(BacktrackParams(randomSeed = 0L))
        val schedules = samples.map { Triple(it.intValue(1), it.boolValue(0), it.boolValue(1)) }.toSet()
        assertEquals(
            setOf(Triple(1L, true, false), Triple(1L, false, true), Triple(2L, true, true), Triple(2L, false, true)),
            schedules,
        )
    }

    @Test
    fun `several overlaps should give a single false schedule assignment`() {
        class S : VariableSchema() {
            val x by intVar(0, 0)
            val b by boolVar()
            val rule by constraint { b iff disjunctive(listOf(x, x, x), listOf(1, 1, 1)) }
        }
        val source = S().compile().problem
        val samples = BacktrackSolver(source.bake()).enumerate(BacktrackParams(randomSeed = 0L))

        assertTrue(source.factors.filterIsInstance<Cumulative>().single().unary)
        assertFalse(samples.single().boolValue(0))
    }
}
