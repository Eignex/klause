package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.engine.FloatLpStatus
import com.eignex.klause.lp.engine.solveLp
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.costRegular
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs

class CompilerGlobalsLoweringCostTest {
    @Test
    fun `a longer word should reuse the same weighted transition records`() {
        class S(length: Int) : VariableSchema() {
            val x by intVar(1, 2)
            val c by intVar(-100, 100)
            val rule by constraint {
                costRegular(List(length) { x }, 1, 2, listOf(1, 1), listOf(-2, 3), 1, listOf(1), c)
            }
        }
        val single = assertIs<Mdd>(S(1).compile().problem.factors.single())
        val repeated = assertIs<Mdd>(S(8).compile().problem.factors.single())

        assertContentEquals(single.transitions, repeated.transitions)
    }

    @Test
    fun `shared transitions should keep distinct path costs through a problem round trip`() {
        class S : VariableSchema() {
            val x by intVar(1, 2)
            val c by intVar(-10, 10)
            val rule by constraint {
                costRegular(listOf(x, x), 2, 2, listOf(2, 1, 1, 0), listOf(-3, 2, 1, 0), 1, listOf(1), c)
            }
        }
        val compiled = S().compile().problem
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
        class S : VariableSchema() {
            val x by intVar(1, 2)
            val y by intVar(1, 2)
            val c by intVar(0, 100)
            val rule by constraint {
                costRegular(listOf(x, y), 1, 2, listOf(1, 1), listOf(5, 1), 1, listOf(1), c)
            }
        }
        val problem = S().compile().problem
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 1))
        val hull = CpToLpRelaxation(problem, objective, mddHull = true).build(PropagationSession(problem))
        val result = solveLp(hull.model)

        assertEquals(FloatLpStatus.OPTIMAL, result.status)
        assertEquals(2.0, result.objectiveValue, 1e-7)
    }

    @Test
    fun `local search should follow shared transitions from the current state at each position`() {
        class S : VariableSchema() {
            val x by intVar(1, 1)
            val c by intVar(-2, -2)
            val rule by constraint { costRegular(listOf(x, x), 2, 1, listOf(2, 1), listOf(-3, 1), 1, listOf(1), c) }
        }
        val problem = S().compile().problem

        val result = LocalSearchSolver(problem.bake()).solve(LocalSearchParams(maxFlips = 10L, randomSeed = 1L))

        assertIs<SolveResult.Sat>(result)
    }
}
