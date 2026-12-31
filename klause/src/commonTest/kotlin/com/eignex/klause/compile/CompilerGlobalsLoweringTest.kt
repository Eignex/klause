package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.engine.FloatLpStatus
import com.eignex.klause.lp.engine.solveLp
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.costRegular
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class CompilerGlobalsLoweringTest {
    @Test
    fun `cost regular should follow one based initial and accepting states across transitions`() {
        val compiled = object : VariableSchema() {
            val x by intVar(min = 1, max = 2)
            val c by intVar(min = 0, max = 10)
            val r by constraint {
                costRegular(listOf(x), 2, 2, listOf(2, 1, 0, 0), listOf(4, 7, 0, 0), 1, listOf(2), c)
            }
        }.compile()

        val sat = assertIs<SolveResult.Sat>(solveUnder(compiled.problem.bake()))
        assertEquals(1L, sat.assignment.intValue(compiled.intVarIdByName.getValue("x")))
        assertEquals(4L, sat.assignment.intValue(compiled.intVarIdByName.getValue("c")))
    }

    @Test
    fun `cost regular should reject a wrapped negative symbol for a large offset`() {
        val compiled = object : VariableSchema() {
            val x by intVar(min = -2147483647L, max = -2147483647L)
            val c by intVar(min = 5, max = 5)
            val r by constraint {
                costRegular(
                    listOf(x), 2, 3, listOf(0, 0, 2, 0, 0, 2), listOf(0, 0, 5, 0, 0, 5), 1, listOf(2), c,
                    Int.MAX_VALUE,
                )
            }
        }.compile()
        assertIs<SolveResult.Unsat>(solveUnder(compiled.problem.bake()))
    }

    @Test
    fun `cost regular should accept the widened symbol above signed int range`() {
        val compiled = object : VariableSchema() {
            val x by intVar(min = 2147483649L, max = 2147483649L)
            val c by intVar(min = 5, max = 5)
            val r by constraint {
                costRegular(
                    listOf(x), 2, 3, listOf(0, 0, 2, 0, 0, 2), listOf(0, 0, 5, 0, 0, 5), 1, listOf(2), c,
                    Int.MAX_VALUE,
                )
            }
        }.compile()
        assertIs<SolveResult.Sat>(solveUnder(compiled.problem.bake()))
    }

    @Test
    fun `empty cost regular should accept zero variable or literal cost when initial is accepting`() {
        val cases = listOf(
            "varZero" to mapOf(
                "c" to IntSpec(0, 0),
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(1), IntRef("c")),
                ),
            ),
            "litZero" to mapOf(
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(1), IntLit(0)),
                ),
            ),
        )
        for ((label, entries) in cases) {
            assertIs<SolveResult.Sat>(solveUnder(SchemaDef<SchemaEntry>(entries).compile().problem.bake()), label)
        }
    }

    @Test
    fun `empty cost regular should reject a nonzero cost when initial is accepting`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "c" to IntSpec(1, 1),
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(1), IntRef("c")),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Unsat>(solveUnder(compiled.problem.bake()))
    }

    @Test
    fun `empty cost regular should reject an empty sequence when initial is not accepting`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "c" to IntSpec(0, 0),
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(2), IntRef("c")),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Unsat>(solveUnder(compiled.problem.bake()))
    }

    @Test
    fun `shared transitions should keep distinct path costs through a problem round trip`() {
        val compiled = object : VariableSchema() {
            val x by intVar(1, 2)
            val c by intVar(-10, 10)
            val rule by constraint {
                costRegular(listOf(x, x), 2, 2, listOf(2, 1, 1, 0), listOf(-3, 2, 1, 0), 1, listOf(1), c)
            }
        }.compile().problem
        val codecs = FactorCodecs.builtin
        val problem = compiled.withFactors(
            Array(compiled.factors.size) {
                codecs.decodeFromJsonElement(codecs.encodeToJsonElement(compiled.factors[it]))
            },
        )
        val samples = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(setOf(1L to -2L, 2L to 4L), samples.map { it.intValue(0) to it.intValue(1) }.toSet())
    }

    @Test
    fun `the flow hull should charge each traversal of a shared arc`() {
        val problem = object : VariableSchema() {
            val x by intVar(1, 2)
            val y by intVar(1, 2)
            val c by intVar(0, 100)
            val rule by constraint {
                costRegular(listOf(x, y), 1, 2, listOf(1, 1), listOf(5, 1), 1, listOf(1), c)
            }
        }.compile().problem
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 1))
        val hull = CpToLpRelaxation(problem, objective, mddHull = true).build(PropagationSession(problem))
        val result = solveLp(hull.model)

        assertEquals(FloatLpStatus.OPTIMAL, result.status)
        assertEquals(2.0, result.objectiveValue, 1e-7)
    }

    @Test
    fun `local search should follow shared transitions from the current state at each position`() {
        val problem = object : VariableSchema() {
            val x by intVar(1, 1)
            val c by intVar(-2, -2)
            val rule by constraint { costRegular(listOf(x, x), 2, 1, listOf(2, 1), listOf(-3, 1), 1, listOf(1), c) }
        }.compile().problem

        val result = LocalSearchSolver(problem.bake()).solve(LocalSearchParams(maxFlips = 10L, randomSeed = 1L))
        assertIs<SolveResult.Sat>(result)
    }
}
