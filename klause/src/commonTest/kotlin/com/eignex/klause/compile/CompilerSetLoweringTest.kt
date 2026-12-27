package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.model.BoolRef
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.IntSum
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

    @Test
    fun `top-level set membership should emit compact Element and Table factors`() {
        val contiguous = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2, 3)),
                "x" to IntSpec(0, 4),
                "inS" to NamedConstraint(SetIn(IntRef("x"), SetRef("s"))),
                "card" to NamedConstraint(IntCompare(SetCard(SetRef("s")), IntCmpOp.EQ, IntLit(1))),
            ),
        ).compile()
        assertEquals(1, contiguous.problem.factors.filterIsInstance<Element>().size)
        assertEquals(0, contiguous.problem.factors.filterIsInstance<Table>().size)
        // 1 declared x + 3 shared 0/1 indicator channels + 1 const(1) + 1 card aux = 6 int vars.
        assertEquals(6, contiguous.problem.numIntVars)
        val contiguousSamples = BacktrackSolver(contiguous.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(1L to setOf(1), 2L to setOf(2), 3L to setOf(3)),
            contiguousSamples.map {
                it.intValue(contiguous.intVarIdByName.getValue("x")) to
                    contiguous.decode(IntSetHandle("s", listOf(1, 2, 3)), it)
            }.toSet(),
        )

        val sparse = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(10, 30)),
                "x" to IntSpec(0, 40),
                "inS" to NamedConstraint(SetIn(IntRef("x"), SetRef("s"))),
                "card" to NamedConstraint(IntCompare(SetCard(SetRef("s")), IntCmpOp.EQ, IntLit(1))),
            ),
        ).compile()
        assertEquals(1, sparse.problem.factors.filterIsInstance<Element>().size)
        assertEquals(1, sparse.problem.factors.filterIsInstance<Table>().size)
        val sparseSamples = BacktrackSolver(sparse.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(10L to setOf(10), 30L to setOf(30)),
            sparseSamples.map {
                it.intValue(sparse.intVarIdByName.getValue("x")) to
                    sparse.decode(IntSetHandle("s", listOf(10, 30)), it)
            }.toSet(),
        )

        val literalSparse = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, 5),
                "inLit" to NamedConstraint(SetIn(IntRef("x"), SetLiteral(listOf(1, 4)))),
            ),
        ).compile()
        assertIs<Table>(literalSparse.problem.factors.single())
        val litSamples = BacktrackSolver(literalSparse.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(setOf(1L, 4L), litSamples.map { it.intValue(0) }.toSet())
    }

    @Test
    fun `reified set membership should stay exact inside and outside the set universe`() {
        val outside = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2)),
                "x" to IntSpec(0, 3),
                "notInS" to NamedConstraint(Not(SetIn(IntRef("x"), SetRef("s")))),
            ),
        ).compile()
        val xId = outside.intVarIdByName.getValue("x")
        val handle = IntSetHandle("s", listOf(1, 2))
        val outsideSamples = BacktrackSolver(outside.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val pairs = outsideSamples.map { it.intValue(xId) to outside.decode(handle, it) }.toSet()
        // 4 sets * 2 outside values (0, 3) + 2 sets without 1 + 2 sets without 2 = 12 valid (x, S) pairs.
        assertEquals(12, pairs.size)
        assertEquals(pairs.size, outsideSamples.size)
        for ((xVal, sVal) in pairs) assertEquals(false, xVal.toInt() in sVal)

        val covered = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2)),
                "x" to IntSpec(1, 2),
                "b" to BoolSpec,
                "rel" to NamedConstraint(Iff(BoolRef("b"), SetIn(IntRef("x"), SetRef("s")))),
            ),
        ).compile()
        assertEquals(1, covered.problem.factors.filterIsInstance<Element>().size)
        val coveredSamples = BacktrackSolver(covered.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(8, coveredSamples.size)
        val bId = covered.boolVarIdByName.getValue("b")
        val cxId = covered.intVarIdByName.getValue("x")
        for (sample in coveredSamples) {
            val sVal = covered.decode(handle, sample)
            assertEquals(sample.intValue(cxId).toInt() in sVal, sample.boolValue(bId))
        }
    }

    @Test
    fun `set membership over wide affine expressions should preserve comparison lowering`() {
        val sum = IntSum(listOf(IntRef("x"), IntRef("y")))
        val literal = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE),
                "y" to IntSpec(0, Int.MAX_VALUE),
                "inLit" to NamedConstraint(SetIn(sum, SetLiteral(listOf(1)))),
            ),
        ).compile()
        val litSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(literal.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, litSat.assignment.intValue(0) + litSat.assignment.intValue(1))

        val setVar = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE),
                "y" to IntSpec(0, Int.MAX_VALUE),
                "s" to SetSpec(listOf(1, 2)),
                "inS" to NamedConstraint(SetIn(sum, SetRef("s"))),
                "notLit" to NamedConstraint(Not(SetIn(sum, SetLiteral(listOf(2))))),
            ),
        ).compile()
        val setSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(setVar.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, setSat.assignment.intValue(0) + setSat.assignment.intValue(1))
        assertEquals(true, 1 in setVar.decode(IntSetHandle("s", listOf(1, 2)), setSat.assignment))
    }
}
