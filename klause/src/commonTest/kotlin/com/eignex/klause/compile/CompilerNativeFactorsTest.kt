package com.eignex.klause.compile

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.factor.codec.MissingFactorCodecException
import com.eignex.klause.factor.codec.factorCodec
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.model.CostMddExpr
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.FactorConstraint
import com.eignex.klause.model.Iff
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntDomainSpec
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntRef
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.LexExpr
import com.eignex.klause.model.MddExpr
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.Not
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.model.TableConstraint
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.schema.VariableSchema
import com.eignex.klause.schema.cumulative
import com.eignex.klause.schema.factor
import com.eignex.klause.schema.iff
import com.eignex.klause.schema.lexLeq
import com.eignex.klause.schema.lexLt
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.skema.SchemaDef
import kotlinx.serialization.Serializable
import kotlinx.serialization.json.JsonObject
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CompilerNativeFactorsTest {
    @Test
    fun `integer declarations should keep long endpoints open sides and sparse values`() {
        class S : VariableSchema() {
            val wide by intVar(-5_000_000_000L, 5_000_000_000L)
            val open by openIntVar(min = 0)
            val sparse by intVar(listOf(1L, 3L, 1_000_000_000_000_000L))
        }
        val compiled = S().compile()
        val problem = compiled.problem
        val (wide, open, sparse) = listOf("wide", "open", "sparse").map { compiled.intVarIdByName.getValue(it) }

        assertEquals(-5_000_000_000L to 5_000_000_000L, problem.intBounds.lower(wide) to problem.intBounds.upper(wide))
        assertTrue(problem.intBounds.lower(open) == 0L && problem.intBounds.isOpenUpper(open))
        val values = requireNotNull(problem.intDomainOrNull(sparse))
        assertTrue(3L in values && 1_000_000_000_000_000L in values)
        assertFalse(2L in values)
    }

    @Test
    fun `a top-level lexicographic order should post one native factor`() {
        class S : VariableSchema() {
            val x by intVar(0, 3)
            val y by intVar(0, 3)
            val z by intVar(0, 3)
            val weak by constraint { lexLeq(listOf(x, y), listOf(y, z)) }
            val strict by constraint { lexLt(listOf(x), listOf(z)) }
        }

        val factors = S().compile().problem.factors

        assertEquals(listOf(false, true), factors.map { (it as LexLess).strict })
    }

    @Test
    fun `a reified lexicographic order should keep both truth values`() {
        class S : VariableSchema() {
            val b by boolVar()
            val x by intVar(0, 1)
            val y by intVar(0, 1)
            val relation by constraint { b iff lexLt(listOf(x), listOf(y)) }
        }
        val compiled = S().compile()
        val choice = compiled.boolVarIdByName.getValue("b")
        val (x, y) = listOf("x", "y").map { compiled.intVarIdByName.getValue(it) }

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertEquals(4, samples.map { it.intValue(x) to it.intValue(y) }.toSet().size)
        assertTrue(samples.all { it.boolValue(choice) == (it.intValue(x) < it.intValue(y)) })
    }

    @Test
    fun `a variable cumulative should name its duration demand and capacity columns`() {
        class S : VariableSchema() {
            val start by intVar(0, 9)
            val duration by intVar(1, 4)
            val demand by intVar(0, 2)
            val capacity by intVar(1, 3)
            val schedule by constraint { cumulative(listOf(start), listOf(duration), listOf(demand), capacity) }
        }
        val compiled = S().compile()

        val factor = compiled.problem.factors.single() as Cumulative

        val ids = compiled.intVarIdByName
        assertEquals(listOf(ids.getValue("duration")), factor.durationVars.toList())
        assertEquals(listOf(ids.getValue("demand")), factor.resourceVars.toList())
        assertEquals(ids.getValue("capacity"), factor.capacityVar)
        assertEquals(listOf(4L, 2L, 3L), listOf(factor.durations[0], factor.resources[0], factor.capacity))
    }

    @Test
    fun `a factor constraint with an unbound local id should fail to compile`() {
        class S : VariableSchema() {
            val x by intVar(0, 3)
            val order by constraint { factor(ValuePrecedeChain(longArrayOf(1, 2), intArrayOf(0, 1)), ints = listOf(x)) }
        }

        assertFailsWith<IllegalArgumentException> { S().compile() }
    }

    @Test
    fun `a factor constraint with an unknown key should fail to compile`() {
        class S : VariableSchema() {
            val x by intVar(0, 3)
            val marker by constraint {
                FactorConstraint(JsonObject(mapOf("marker" to JsonObject(emptyMap()))), ints = listOf("x"))
            }
        }

        assertFailsWith<MissingFactorCodecException> { S().compile() }
    }

    @Test
    fun `a custom codec passed to compilation should post its factor`() {
        val codecs = FactorCodecs.builtin + markerCodec
        class S : VariableSchema() {
            val x by intVar(0, 3)
            val y by intVar(0, 3)
            val marker by constraint { factor(Marker(0), ints = listOf(y), codecs = codecs) }
        }
        val compiled = S().compile(factorCodecs = codecs)

        val marker = compiled.problem.factors.single() as Marker

        assertEquals(compiled.intVarIdByName.getValue("y"), marker.x)
    }

    @Test
    fun `a symmetry factor should preserve generators bound to higher columns`() {
        class S : VariableSchema() {
            val unusedInt by intVar(0, 1)
            val x by intVar(0, 1)
            val y by intVar(0, 1)
            val unusedBool by boolVar()
            val b by boolVar()
            val c by boolVar()
            val symmetry by constraint {
                factor(
                    SymmetryHandling(listOf(intArrayOf(1, 0) to intArrayOf(1, 0))),
                    ints = listOf(x, y),
                    bools = listOf(b, c),
                )
            }
        }

        val factor = S().compile().problem.factors.single() as SymmetryHandling

        assertEquals(listOf(0, 2, 1), factor.generators.single().first.toList())
        assertEquals(listOf(0, 2, 1), factor.generators.single().second.toList())
    }

    @Test
    fun `fixed symmetry coordinates omitted from native bindings should compile`() {
        class S : VariableSchema() {
            val x by intVar(0, 1)
            val y by intVar(0, 1)
            val b by boolVar()
            val c by boolVar()
            val symmetry by constraint {
                factor(
                    SymmetryHandling(
                        listOf(intArrayOf(1, 0, 2) to intArrayOf(1, 0, 2)), intArrayOf(3, 4, 0, 1, 2, 5),
                    ),
                    ints = listOf(x, y), bools = listOf(b, c),
                )
            }
        }

        val compiled = S().compile()

        assertEquals(10, BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).count())
    }

    @Test
    fun `an absent wide integer should retain its declared value`() {
        val definition = JsonSchema.parse(
            """{"entries":{
                "x":{"intDomain":{"lower":5000000000,"upper":5000000000}},
                "p":{"presence":"x"},
                "absent":{"constraint":{"notRef":"p"}}
            }}""",
        )
        val compiled = definition.compile()

        val sample = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertFalse(sample.boolValue(compiled.boolVarIdByName.getValue("p")))
        assertEquals(5_000_000_000L, sample.intValue(compiled.intVarIdByName.getValue("x")))
    }

    @Test
    fun `an absent sparse integer should pin to a declared value`() {
        val definition = JsonSchema.parse(
            """{"entries":{
                "x":{"intDomain":{"lower":-2,"upper":3,"values":[[-2,-2],[3,3]]}},
                "p":{"presence":"x"},
                "absent":{"constraint":{"notRef":"p"}}
            }}""",
        )
        val compiled = definition.compile()

        val sample = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).single()

        assertFalse(sample.boolValue(compiled.boolVarIdByName.getValue("p")))
        assertEquals(3L, sample.intValue(compiled.intVarIdByName.getValue("x")))
    }

    @Test
    fun `top-level positive and negative table constraints should emit native table factors`() {
        val pos = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(1, 3),
                "y" to IntSpec(1, 3),
                "t" to NamedConstraint(
                    TableConstraint(
                        terms = listOf(IntRef("x"), IntLit(2), IntRef("x"), IntRef("y")),
                        tuples = listOf(
                            listOf(1, 2, 1, 3),
                            listOf(1, 9, 1, 2),
                            listOf(2, 2, 3, 1),
                            listOf(3, 2, 3, 1),
                        ),
                        negative = false,
                    ),
                ),
            ),
        ).compile()
        val posTable = assertIs<Table>(pos.problem.factors.single())
        assertEquals(2, posTable.arity)
        assertEquals(2, posTable.numTuples)
        val posSamples = BacktrackSolver(pos.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(1L to 3L, 3L to 1L),
            posSamples.map { it.intValue(0) to it.intValue(1) }.toSet(),
        )

        val neg = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(1, 2),
                "y" to IntSpec(1, 2),
                "t" to NamedConstraint(
                    TableConstraint(
                        terms = listOf(IntRef("x"), IntLit(5), IntRef("y")),
                        tuples = listOf(listOf(1, 5, 1), listOf(2, 9, 2), listOf(2, 5, 2)),
                        negative = true,
                    ),
                ),
            ),
        ).compile()
        val negTable = assertIs<ConflictTable>(neg.problem.factors.single())
        assertEquals(2, negTable.arity)
        assertEquals(2, negTable.numTuples)
        val negSamples = BacktrackSolver(neg.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(1L to 2L, 2L to 1L),
            negSamples.map { it.intValue(0) to it.intValue(1) }.toSet(),
        )
    }

    @Test
    fun `a table constraint over a wide affine term should enforce its tuple`() {
        val wideAffine = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE),
                "y" to IntSpec(0, Int.MAX_VALUE),
                "t" to NamedConstraint(
                    TableConstraint(
                        terms = listOf(IntSum(listOf(IntRef("x"), IntRef("y")))),
                        tuples = listOf(listOf(1)),
                        negative = false,
                    ),
                ),
            ),
        ).compile()
        val wideSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(wideAffine.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, wideSat.assignment.intValue(0) + wideSat.assignment.intValue(1))
    }

    @Test
    fun `a negative table constraint over an open integer should solve in the exact open theory`() {
        val openNeg = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntDomainSpec(),
                "t" to NamedConstraint(
                    TableConstraint(
                        terms = listOf(IntRef("x")),
                        tuples = listOf(listOf(1)),
                        negative = true,
                    ),
                ),
            ),
        ).compile()
        assertEquals(ProblemPipeline.EXACT_LIRA, openNeg.problem.componentPlan().theoryPipeline)
        val openSat = assertIs<OpenTheoryResult.Sat>(
            BacktrackSolver.source(openNeg.problem).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertTrue(openSat.assignment.intValue(0) != "1")
    }

    @Test
    fun `a table constraint over a doubly negated term should accept the Int minimum in its domain`() {
        val doubleNeg = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(Int.MIN_VALUE, 0),
                "t" to NamedConstraint(
                    TableConstraint(
                        terms = listOf(IntScale(-1, IntScale(-1, IntRef("x")))),
                        tuples = listOf(listOf(0)),
                        negative = false,
                    ),
                ),
            ),
        ).compile()
        val doubleNegSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(doubleNeg.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(0L, doubleNegSat.assignment.intValue(0))
    }

    @Test
    fun `a table constraint over a sum should accept constants that add up to the Int minimum`() {
        val minConst = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, 1),
                "t" to NamedConstraint(
                    TableConstraint(
                        terms = listOf(IntSum(listOf(IntRef("x"), IntLit(-2147483647), IntLit(-1)))),
                        tuples = listOf(listOf(-2147483647)),
                        negative = false,
                    ),
                ),
            ),
        ).compile()
        val minConstSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(minConst.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, minConstSat.assignment.intValue(0))
    }

    @Test
    fun `top-level iff should lower each operand once into two binary clauses`() {
        val compiled = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, 2),
                "y" to IntSpec(0, 2),
                "eq" to NamedConstraint(
                    Iff(
                        IntCompare(IntSum(listOf(IntRef("x"), IntRef("y"))), IntCmpOp.EQ, IntLit(2)),
                        IntCompare(IntRef("x"), IntCmpOp.EQ, IntRef("y")),
                    ),
                ),
            ),
        ).compile()

        val reifiedRows = compiled.problem.factors.filterIsInstance<Linear>()
        val clauses = compiled.problem.factors.filterIsInstance<Clause>()
        assertEquals(2, reifiedRows.size)
        assertEquals(2, clauses.size)
        assertEquals(2, compiled.problem.numBoolVars)
        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(0L to 1L, 1L to 0L, 1L to 1L, 1L to 2L, 2L to 1L),
            samples.map { it.intValue(0) to it.intValue(1) }.toSet(),
        )
    }

    @Test
    fun `mdd should emit one native Mdd factor without aux tables`() {
        val mdd = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, 1),
                "y" to IntSpec(0, 1),
                "m" to NamedConstraint(
                    MddExpr(
                        seq = listOf(IntRef("x"), IntRef("y")),
                        numStatesPerLayer = listOf(1, 2, 1),
                        layerStarts = listOf(0, 6, 12),
                        transitions = listOf(0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0),
                        initial = 0,
                        accepting = listOf(0),
                    ),
                ),
            ),
        ).compile()
        assertIs<Mdd>(mdd.problem.factors.single())
        assertEquals(2, mdd.problem.numIntVars)
        val mddSamples = BacktrackSolver(mdd.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(setOf(0L to 1L, 1L to 0L), mddSamples.map { it.intValue(0) to it.intValue(1) }.toSet())
    }

    @Test
    fun `cost mdd should emit one native Mdd factor without aux tables`() {
        val costMdd = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, 1),
                "y" to IntSpec(0, 1),
                "c" to IntSpec(0, 5),
                "m" to NamedConstraint(
                    CostMddExpr(
                        seq = listOf(IntRef("x"), IntRef("y")),
                        numStatesPerLayer = listOf(1, 1, 1),
                        layerStarts = listOf(0, 8, 16),
                        transitions = listOf(0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 3),
                        initial = 0,
                        accepting = listOf(0),
                        cost = IntRef("c"),
                    ),
                ),
            ),
        ).compile()
        assertIs<Mdd>(costMdd.problem.factors.single())
        assertEquals(3, costMdd.problem.numIntVars)
        val costMddSamples = BacktrackSolver(costMdd.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(listOf(0L, 0L, 2L), listOf(0L, 1L, 4L), listOf(1L, 0L, 3L), listOf(1L, 1L, 5L)),
            costMddSamples.map { listOf(it.intValue(0), it.intValue(1), it.intValue(2)) }.toSet(),
        )
    }

    @Test
    fun `cost regular should emit one native Mdd factor without aux tables`() {
        val costReg = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(1, 2),
                "y" to IntSpec(1, 2),
                "c" to IntSpec(0, 6),
                "r" to NamedConstraint(
                    CostRegularExpr(
                        seq = listOf(IntRef("x"), IntRef("y")),
                        numStates = 1,
                        numSymbols = 2,
                        transitions = listOf(1, 1),
                        weights = listOf(1, 3),
                        initial = 1,
                        accepting = listOf(1),
                        cost = IntRef("c"),
                    ),
                ),
            ),
        ).compile()
        assertIs<Mdd>(costReg.problem.factors.single())
        assertEquals(3, costReg.problem.numIntVars)
        val costRegSamples = BacktrackSolver(costReg.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(listOf(1L, 1L, 2L), listOf(1L, 2L, 4L), listOf(2L, 1L, 4L), listOf(2L, 2L, 6L)),
            costRegSamples.map { listOf(it.intValue(0), it.intValue(1), it.intValue(2)) }.toSet(),
        )
    }

    @Test
    fun `non-deterministic cost mdd should reject unattainable intermediate path costs`() {
        val fixedUnsat = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(1, 1),
                "c" to IntSpec(1, 1),
                "m" to NamedConstraint(
                    CostMddExpr(
                        seq = listOf(IntRef("x")),
                        numStatesPerLayer = listOf(1, 1),
                        layerStarts = listOf(0, 8),
                        transitions = listOf(0, 1, 0, 0, 0, 1, 0, 2),
                        initial = 0,
                        accepting = listOf(0),
                        cost = IntRef("c"),
                    ),
                ),
            ),
        ).compile()
        assertIs<SolveResult.Unsat>(
            BacktrackSolver(fixedUnsat.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        val lsUnsat = LocalSearchSolver(fixedUnsat.problem.bake())
            .solve(LocalSearchParams(maxFlips = 50, randomSeed = 0L))
        assertTrue(lsUnsat !is SolveResult.Sat)
    }

    @Test
    fun `non-deterministic cost mdd should admit exactly the attainable path costs`() {
        val branched = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, 1),
                "c" to IntSpec(0, 2),
                "m" to NamedConstraint(
                    CostMddExpr(
                        seq = listOf(IntRef("x")),
                        numStatesPerLayer = listOf(1, 1),
                        layerStarts = listOf(0, 8),
                        transitions = listOf(0, 1, 0, 0, 0, 1, 0, 2),
                        initial = 0,
                        accepting = listOf(0),
                        cost = IntRef("c"),
                    ),
                ),
            ),
        ).compile()
        val samples = BacktrackSolver(branched.problem.bake())
            .enumerate(BacktrackParams(randomSeed = 0L)).toList()
        assertEquals(
            setOf(1L to 0L, 1L to 2L),
            samples.map { it.intValue(0) to it.intValue(1) }.toSet(),
        )

        val lsSat = assertIs<SolveResult.Sat>(
            LocalSearchSolver(branched.problem.bake()).solve(LocalSearchParams(maxFlips = 200, randomSeed = 0L)),
        )
        assertEquals(1L, lsSat.assignment.intValue(0))
        assertTrue(lsSat.assignment.intValue(1) in setOf(0L, 2L))
    }

    @Test
    fun `non-deterministic cost mdd should reach a fixed cost among exponentially many path costs`() {
        val layers = 30
        val entries = LinkedHashMap<String, SchemaEntry>()
        val seqRefs = List(layers) { i ->
            entries["x$i"] = IntSpec(1, 1)
            IntRef("x$i")
        }
        entries["c"] = IntSpec(0, 0)
        val transitions = buildList {
            for (i in 0 until layers) {
                addAll(listOf(0, 1, 0, 0))
                addAll(listOf(0, 1, 0, 1 shl i))
            }
        }
        entries["m"] = NamedConstraint(
            CostMddExpr(
                seq = seqRefs,
                numStatesPerLayer = List(layers + 1) { 1 },
                layerStarts = List(layers + 1) { it * 8 },
                transitions = transitions,
                initial = 0,
                accepting = listOf(0),
                cost = IntRef("c"),
            ),
        )
        val deepCompiled = SchemaDef(entries).compile()
        assertIs<SolveResult.Sat>(
            BacktrackSolver(deepCompiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertIs<SolveResult.Sat>(
            LocalSearchSolver(deepCompiled.problem.bake()).solve(LocalSearchParams(maxFlips = 20, randomSeed = 0L)),
        )
    }

    @Test
    fun `mdd and weighted mdd should support wide affine sequence and cost expressions`() {
        val sum = IntSum(listOf(IntRef("x"), IntRef("y")))
        val mdd = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE),
                "y" to IntSpec(0, Int.MAX_VALUE),
                "m" to NamedConstraint(
                    MddExpr(
                        seq = listOf(sum),
                        numStatesPerLayer = listOf(1, 1),
                        layerStarts = listOf(0, 3),
                        transitions = listOf(0, 1, 0),
                        initial = 0,
                        accepting = listOf(0),
                    ),
                ),
            ),
        ).compile()
        val mddSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(mdd.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, mddSat.assignment.intValue(0) + mddSat.assignment.intValue(1))

        val costSum = IntSum(listOf(IntRef("a"), IntRef("b")))
        val costMdd = SchemaDef<SchemaEntry>(
            mapOf(
                "x" to IntSpec(0, Int.MAX_VALUE),
                "y" to IntSpec(0, Int.MAX_VALUE),
                "a" to IntSpec(0, Int.MAX_VALUE),
                "b" to IntSpec(0, Int.MAX_VALUE),
                "m" to NamedConstraint(
                    CostMddExpr(
                        seq = listOf(sum),
                        numStatesPerLayer = listOf(1, 1),
                        layerStarts = listOf(0, 4),
                        transitions = listOf(0, 1, 0, 5),
                        initial = 0,
                        accepting = listOf(0),
                        cost = costSum,
                    ),
                ),
            ),
        ).compile()
        val costSat = assertIs<SolveResult.Sat>(
            BacktrackSolver(costMdd.problem.bake()).solve(BacktrackParams(randomSeed = 0L)),
        )
        assertEquals(1L, costSat.assignment.intValue(0) + costSat.assignment.intValue(1))
        assertEquals(5L, costSat.assignment.intValue(2) + costSat.assignment.intValue(3))
    }

    @Test
    fun `reifying a long lexicographic comparison should not overflow the stack`() {
        val xs = List(5000) { IntRef("x") }
        val compiled = SchemaDef<SchemaEntry>(
            mapOf("x" to IntSpec(0, 1), "c" to NamedConstraint(Not(LexExpr(xs, xs)))),
        ).compile()

        val result = BacktrackSolver(compiled.problem.bake()).solve(BacktrackParams(randomSeed = 0L))

        assertIs<SolveResult.Unsat>(result)
    }
}

private class Marker(val x: Int) : Factor {
    override val variables: VarList = IntVars(intArrayOf(x))

    override fun remap(mapping: VarRemap): Factor = Marker(mapping.int(x))

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.LINEAR) { int(x) }
}

@Serializable
private class MarkerPayload(val x: Int)

private val markerCodec = factorCodec<Marker, MarkerPayload>("marker", { MarkerPayload(it.x) }, { Marker(it.x) })
