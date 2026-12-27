package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.SchemaDef
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.costRegular
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class CompilerGlobalsLoweringTest {

    @Test
    fun `cost regular should use one based initial and accepting state numbers`() {
        class SelfLoop : VariableSchema() {
            val x by intVar(min = 1, max = 1)
            val c by intVar(min = 5, max = 5)
            val r by constraint {
                costRegular(listOf(x), 1, 1, listOf(1), listOf(5), 1, listOf(1), c)
            }
        }
        val selfLoop = SelfLoop().compile()
        assertIs<SolveResult.Sat>(
            BacktrackSolver(selfLoop.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )

        class TwoState : VariableSchema() {
            val x by intVar(min = 1, max = 2)
            val c by intVar(min = 0, max = 10)
            val r by constraint {
                // State 1 -> 2 on symbol 1 (cost 4), state 1 -> 1 on symbol 2 (cost 7); accept state 2 only.
                costRegular(listOf(x), 2, 2, listOf(2, 1, 0, 0), listOf(4, 7, 0, 0), 1, listOf(2), c)
            }
        }
        val twoState = TwoState().compile()
        val sat = assertIs<SolveResult.Sat>(
            BacktrackSolver(twoState.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, sat.assignment.intValue(twoState.intVarOf("x")))
        assertEquals(4L, sat.assignment.intValue(twoState.intVarOf("c")))

        class ZeroInitial : VariableSchema() {
            val x by intVar(min = 1, max = 1)
            val c by intVar(min = 5, max = 5)
            val r by constraint {
                costRegular(listOf(x), 1, 1, listOf(1), listOf(5), 0, listOf(1), c)
            }
        }
        assertFailsWith<IllegalArgumentException> { ZeroInitial().compile() }
    }

    @Test
    fun `cost regular symbol offset should not wrap into a negative accepting label`() {
        class WrappedNegative : VariableSchema() {
            val x by intVar(min = -2147483647L, max = -2147483647L)
            val c by intVar(min = 5, max = 5)
            val r by constraint {
                costRegular(
                    listOf(x),
                    2,
                    3,
                    listOf(0, 0, 2, 0, 0, 2),
                    listOf(0, 0, 5, 0, 0, 5),
                    1,
                    listOf(2),
                    c,
                    Int.MAX_VALUE,
                )
            }
        }
        val wrapped = WrappedNegative().compile()
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(wrapped.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )

        class WidePositive : VariableSchema() {
            val x by intVar(min = 2147483649L, max = 2147483649L)
            val c by intVar(min = 5, max = 5)
            val r by constraint {
                costRegular(
                    listOf(x),
                    2,
                    3,
                    listOf(0, 0, 2, 0, 0, 2),
                    listOf(0, 0, 5, 0, 0, 5),
                    1,
                    listOf(2),
                    c,
                    Int.MAX_VALUE,
                )
            }
        }
        val wide = WidePositive().compile()
        assertIs<SolveResult.Sat>(
            BacktrackSolver(wide.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
    }

    @Test
    fun `empty cost regular should accept zero variable or literal cost when initial is accepting`() {
        val varZero = SchemaDef<SchemaEntry>(
            mapOf(
                "c" to IntSpec(0, 0),
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(1), IntRef("c")),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Sat>(
            BacktrackSolver(varZero.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )

        val litZero = SchemaDef<SchemaEntry>(
            mapOf(
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(1), IntLit(0)),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Sat>(
            BacktrackSolver(litZero.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )

        val varNonZero = SchemaDef<SchemaEntry>(
            mapOf(
                "c" to IntSpec(1, 1),
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(1), IntRef("c")),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(varNonZero.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )

        val nonAccepting = SchemaDef<SchemaEntry>(
            mapOf(
                "c" to IntSpec(0, 0),
                "r" to NamedConstraint(
                    CostRegularExpr(emptyList(), 2, 1, listOf(1, 2), listOf(5, 5), 1, listOf(2), IntRef("c")),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(nonAccepting.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
    }
}
