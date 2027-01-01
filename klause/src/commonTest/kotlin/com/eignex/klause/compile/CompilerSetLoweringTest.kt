package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Cardinality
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
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.card
import com.eignex.klause.schema.eq
import com.eignex.klause.schema.gt
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.inSet
import com.eignex.klause.schema.intersect
import com.eignex.klause.schema.lt
import com.eignex.klause.schema.ne
import com.eignex.klause.schema.plus
import com.eignex.klause.schema.setOfInts
import com.eignex.klause.schema.union
import com.eignex.skema.SchemaDef
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerSetLoweringTest {
    @Test
    fun `unsorted and duplicated JSON int set universe matches singleton literal`() {
        val json = """{"entries":{"s":{"set":[2,1,2]},"eq":{"constraint":{"setEq":[{"ref":"s"},{"elements":[1]}]}}}}"""
        val compiled = JsonSchema.parse(json).compile()
        val sample = assertIs<SolveResult.Sat>(solveUnder(compiled.problem.bake())).assignment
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
        val sample = assertIs<SolveResult.Sat>(solveUnder(compiled.problem.bake())).assignment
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
        val sample = assertIs<SolveResult.Sat>(solveUnder(compiled.problem.bake())).assignment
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
        val sample = assertIs<SolveResult.Sat>(solveUnder(compiled.problem.bake())).assignment
        assertEquals(setOf(1), compiled.decode(IntSetHandle("s", listOf(1, 2)), sample))
    }

    @Test
    fun `out of universe set membership constraints should compile to unsat`() {
        val cases = listOf(
            "int" to mapOf("s" to SetSpec(listOf(1, 2)), "missing" to NamedConstraint(SetIn(IntLit(99), SetRef("s")))),
            "nominal" to mapOf(
                "m" to MultipleSpec(listOf("red", "blue")),
                "missing" to NamedConstraint(SetNominalIn("green", SetNominalLiteral(listOf("red")))),
            ),
        )
        for ((label, entries) in cases) {
            assertIs<SolveResult.Unsat>(solveUnder(SchemaDef<SchemaEntry>(entries).compile().problem.bake()), label)
        }
    }

    @Test
    fun `top-level set membership should emit compact Element and Table factors`() {
        val contiguous = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2, 3)), "x" to IntSpec(0, 4),
                "inS" to NamedConstraint(SetIn(IntRef("x"), SetRef("s"))),
                "card" to NamedConstraint(IntCompare(SetCard(SetRef("s")), IntCmpOp.EQ, IntLit(1))),
            ),
        ).compile()
        assertEquals(1, contiguous.problem.factors.filterIsInstance<Element>().size)
        assertEquals(0, contiguous.problem.factors.filterIsInstance<Table>().size)
        assertTrue(contiguous.problem.factors.any { it is Cardinality })
        val xId = contiguous.intVarIdByName.getValue("x")
        val samples = BacktrackSolver(contiguous.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(1L to setOf(1), 2L to setOf(2), 3L to setOf(3)),
            samples.map {
                it.intValue(xId) to contiguous.decode(IntSetHandle("s", listOf(1, 2, 3)), it)
            }.toSet(),
        )
    }

    @Test
    fun `sparse set membership should emit Element and Table factors`() {
        val sparse = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(10, 30)), "x" to IntSpec(0, 40),
                "inS" to NamedConstraint(SetIn(IntRef("x"), SetRef("s"))),
                "card" to NamedConstraint(IntCompare(SetCard(SetRef("s")), IntCmpOp.EQ, IntLit(1))),
            ),
        ).compile()
        assertEquals(1, sparse.problem.factors.filterIsInstance<Element>().size)
        assertEquals(1, sparse.problem.factors.filterIsInstance<Table>().size)
        val xId = sparse.intVarIdByName.getValue("x")
        val samples = BacktrackSolver(sparse.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(10L to setOf(10), 30L to setOf(30)),
            samples.map {
                it.intValue(xId) to sparse.decode(IntSetHandle("s", listOf(10, 30)), it)
            }.toSet(),
        )
    }

    @Test
    fun `literal sparse set membership should emit a single Table factor`() {
        val literalSparse = SchemaDef<SchemaEntry>(
            mapOf("x" to IntSpec(0, 5), "inLit" to NamedConstraint(SetIn(IntRef("x"), SetLiteral(listOf(1, 4))))),
        ).compile()
        assertIs<Table>(literalSparse.problem.factors.single())
        val samples = BacktrackSolver(literalSparse.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(setOf(1L, 4L), samples.map { it.intValue(0) }.toSet())
    }

    @Test
    fun `negated literal membership keeps gaps between consecutive runs`() {
        val members = SetLiteral(listOf(7, 1, 0, 7, 3, 4))
        val problem = SchemaDef<SchemaEntry>(
            mapOf("x" to IntSpec(0, 7), "outside" to NamedConstraint(Not(SetIn(IntRef("x"), members)))),
        ).compile().problem

        val samples = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
        assertEquals(setOf(2L, 5L, 6L), samples.map { it.intValue(0) }.toSet())
    }

    @Test
    fun `negated set membership should stay exact outside the set universe`() {
        val outside = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2)), "x" to IntSpec(0, 3),
                "notInS" to NamedConstraint(Not(SetIn(IntRef("x"), SetRef("s")))),
            ),
        ).compile()
        val xId = outside.intVarIdByName.getValue("x")
        val handle = IntSetHandle("s", listOf(1, 2))
        val samples = BacktrackSolver(outside.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        val pairs = samples.map { it.intValue(xId) to outside.decode(handle, it) }.toSet()
        assertEquals(12, pairs.size)
        assertEquals(pairs.size, samples.size)
        for ((xVal, sVal) in pairs) assertEquals(false, xVal.toInt() in sVal)
    }

    @Test
    fun `reified set membership should stay exact inside the set universe`() {
        val covered = SchemaDef<SchemaEntry>(
            mapOf(
                "s" to SetSpec(listOf(1, 2)), "x" to IntSpec(1, 2), "b" to BoolSpec,
                "rel" to NamedConstraint(Iff(BoolRef("b"), SetIn(IntRef("x"), SetRef("s")))),
            ),
        ).compile()
        assertEquals(1, covered.problem.factors.filterIsInstance<Element>().size)
        val samples = BacktrackSolver(covered.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(8, samples.size)
        val bId = covered.boolVarIdByName.getValue("b")
        val cxId = covered.intVarIdByName.getValue("x")
        val handle = IntSetHandle("s", listOf(1, 2))
        for (sample in samples) {
            assertEquals(sample.intValue(cxId).toInt() in covered.decode(handle, sample), sample.boolValue(bId))
        }
    }

    @Test
    fun `set membership over wide affine expressions should preserve comparison lowering`() {
        val sum = IntSum(listOf(IntRef("x"), IntRef("y")))
        val literal = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE), "y" to IntSpec(0, Int.MAX_VALUE),
                "inLit" to NamedConstraint(SetIn(sum, SetLiteral(listOf(1)))),
            ),
        ).compile()
        val litSat = assertIs<SolveResult.Sat>(solveUnder(literal.problem.bake()))
        assertEquals(1L, litSat.assignment.intValue(0) + litSat.assignment.intValue(1))

        val setVar = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE), "y" to IntSpec(0, Int.MAX_VALUE), "s" to SetSpec(listOf(1, 2)),
                "inS" to NamedConstraint(SetIn(sum, SetRef("s"))),
                "notLit" to NamedConstraint(Not(SetIn(sum, SetLiteral(listOf(2))))),
            ),
        ).compile()
        val setSat = assertIs<SolveResult.Sat>(solveUnder(setVar.problem.bake()))
        assertEquals(1L, setSat.assignment.intValue(0) + setSat.assignment.intValue(1))
        assertTrue(1 in setVar.decode(IntSetHandle("s", listOf(1, 2)), setSat.assignment))
    }

    @Test
    fun `nominal intersection defines only labels common to all operands`() {
        val schema = object : VariableSchema() {
            val a by multiple("red", "blue")
            val b by multiple("blue", "red")
            val c by multiple("green", "blue")
            val common by constraint { "blue" inSet (a intersect b intersect c) }
        }
        val compiled = schema.compile()
        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(7, compiled.problem.numBoolVars)
        assertEquals(8, samples.size)
        for (sample in samples) {
            for (set in listOf(schema.a, schema.b, schema.c)) assertTrue("blue" in compiled.decode(set, sample))
        }
    }

    @Test
    fun `shared union defines each overlapping label once across uses`() {
        val problem = object : VariableSchema() {
            val a by multiple("red", "blue")
            val b by multiple("blue", "green")
            val both = a union b
            val blue by constraint { "blue" inSet (both union both) }
            val two by constraint { card(both) eq 2 }
        }.compile().problem
        assertEquals(5, problem.numBoolVars)
        assertEquals(6, BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).count())
    }

    @Test
    fun `reified count disequality complements equality in both directions`() {
        val schema = object : VariableSchema() {
            val s by setVar(1..2)
            val b by boolVar()
            val different by constraint { b iff (1 ne card(s)) }
        }
        val compiled = schema.compile()
        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertTrue(compiled.problem.factors.any { it is ReifiedCardinality })
        assertEquals(4, samples.size)
        val bId = compiled.boolVarIdByName.getValue("b")
        for (sample in samples) {
            assertEquals(compiled.decode(schema.s, sample).size != 1, sample.boolValue(bId))
        }
    }

    @Test
    fun `a variable count needs only the declared integer and a mixed row`() {
        val schema = object : VariableSchema() {
            val s by setVar(1..2)
            val x by intVar(0, 2)
            val count by constraint { card(s) eq x }
        }
        val compiled = schema.compile()
        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertIs<Linear>(compiled.problem.factors.single())
        assertEquals(1, compiled.problem.numIntVars)
        assertEquals(4, samples.size)
        for (sample in samples) assertEquals(compiled.decode(schema.s, sample).size.toLong(), sample.intValue(0))
    }

    @Test
    fun `reversed strict affine count preserves both truth values without channels`() {
        val schema = object : VariableSchema() {
            val s by setVar(1..2)
            val x by intVar(0, 1)
            val b by boolVar()
            val smaller by constraint { b iff (x + 1 lt card(s)) }
        }
        val compiled = schema.compile()
        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(1, compiled.problem.numIntVars)
        assertEquals(8, samples.size)
        val bId = compiled.boolVarIdByName.getValue("b")
        for (sample in samples) {
            assertEquals(sample.intValue(0) + 1 < compiled.decode(schema.s, sample).size, sample.boolValue(bId))
        }
    }

    @Test
    fun `cardinalities on both sides cancel shared membership`() {
        val problem = object : VariableSchema() {
            val a by setVar(1..1)
            val b by setVar(2..2)
            val more by constraint { card(a union b) ne card(a) }
        }.compile().problem
        assertEquals(0, problem.numIntVars)
        assertEquals(2, BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).count())
    }

    @Test
    fun `an empty count cannot differ from zero`() {
        val problem = object : VariableSchema() {
            val impossible by constraint { card(setOfInts()) ne 0 }
        }.compile().problem
        assertEquals(0, problem.numIntVars)
        assertIs<SolveResult.Unsat>(solveUnder(problem.bake()))
    }

    @Test
    fun `strict count bounds beyond integer endpoints are impossible`() {
        for (high in listOf(false, true)) {
            val problem = object : VariableSchema() {
                val s by setVar(1..1)
                val impossible by constraint { if (high) card(s) gt Int.MAX_VALUE else card(s) lt Int.MIN_VALUE }
            }.compile().problem
            assertEquals(0, problem.numIntVars)
            assertIs<SolveResult.Unsat>(solveUnder(problem.bake()))
        }
    }
}
