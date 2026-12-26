package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.MultipleSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.model.Or
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.model.SetCard
import com.eignex.klause.model.SetEq
import com.eignex.klause.model.SetIn
import com.eignex.klause.model.SetLiteral
import com.eignex.klause.model.SetNominalIn
import com.eignex.klause.model.SetNominalLiteral
import com.eignex.klause.model.SetRef
import com.eignex.klause.model.SetSpec
import com.eignex.klause.model.SetUnion
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.IntSetHandle
import com.eignex.klause.schema.NominalSetHandle
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs

class CompilerSetLoweringTest {
    @Test
    fun `unsorted and duplicated JSON int set universe matches singleton literal`() {
        val json = """
            {
              "entries": {
                "s": {"set": [2, 1, 2]},
                "eq": {"constraint": {"setEq": [{"ref": "s"}, {"elements": [1]}]}}
              }
            }
        """.trimIndent()
        val compiled = JsonSchema.parse(json).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(setOf(1), compiled.decode(IntSetHandle("s", listOf(1, 2)), sample))
    }

    @Test
    fun `nominal sets with different label orders compare by label identity`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "a" to MultipleSpec(listOf("red", "blue")),
                "b" to MultipleSpec(listOf("blue", "red")),
                "same" to NamedConstraint(SetEq(SetRef("a"), SetRef("b"))),
                "hasRed" to NamedConstraint(SetNominalIn("red", SetRef("a"))),
                "noBlue" to NamedConstraint(Not(SetNominalIn("blue", SetRef("a")))),
            ),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(setOf("red"), compiled.decode(NominalSetHandle("a", listOf("red", "blue")), sample))
        assertEquals(setOf("red"), compiled.decode(NominalSetHandle("b", listOf("blue", "red")), sample))
    }

    @Test
    fun `nominal sets with overlapping universes and duplicate labels support literals and unions`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "a" to MultipleSpec(listOf("red", "blue")),
                "b" to MultipleSpec(listOf("blue", "green", "blue")),
                "unionEq" to NamedConstraint(
                    SetEq(SetUnion(SetRef("a"), SetRef("b")), SetNominalLiteral(listOf("red", "green"))),
                ),
                "hasGreen" to NamedConstraint(SetNominalIn("green", SetUnion(SetRef("a"), SetRef("b")))),
                "sizeB" to NamedConstraint(IntCompare(SetCard(SetRef("b")), IntCmpOp.EQ, IntLit(1))),
            ),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(setOf("red"), compiled.decode(NominalSetHandle("a", listOf("red", "blue")), sample))
        assertEquals(setOf("green"), compiled.decode(NominalSetHandle("b", listOf("blue", "green")), sample))
    }

    @Test
    fun `comparing an integer set with a nominal set is rejected`() {
        val definition = SchemaDef<SchemaEntry>(
            mapOf(
                "ints" to SetSpec(listOf(0, 1)),
                "labels" to MultipleSpec(listOf("red", "blue")),
                "bad" to NamedConstraint(SetEq(SetRef("ints"), SetRef("labels"))),
            ),
        )

        assertFailsWith<IllegalArgumentException> { definition.compile() }
    }

    @Test
    fun `a set indicator should not alias a declared Boolean`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2)),
                "__set_ind_0" to BoolSpec,
                "chosen" to NamedConstraint(Or(listOf(SetEq(SetRef("s"), SetLiteral(listOf(1)))))),
                "off" to NamedConstraint(Not(BoolRef("__set_ind_0"))),
            ),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(setOf(1), compiled.decode(IntSetHandle("s", listOf(1, 2)), sample))
    }

    @Test
    fun `out of universe set membership constraints should compile to unsat`() {
        val cases = listOf(
            "int" to SchemaDef<SchemaEntry>(
                mapOf(
                    "s" to SetSpec(listOf(1, 2)),
                    "missing" to NamedConstraint(SetIn(IntLit(99), SetRef("s"))),
                ),
            ),
            "nominal" to SchemaDef<SchemaEntry>(
                mapOf(
                    "m" to MultipleSpec(listOf("red", "blue")),
                    "missing" to NamedConstraint(SetNominalIn("green", SetNominalLiteral(listOf("red")))),
                ),
            ),
        )
        for ((label, definition) in cases) {
            val compiled = definition.compile()

            val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0))

            assertIs<SolveResult.Unsat>(result, label)
        }
    }
}
