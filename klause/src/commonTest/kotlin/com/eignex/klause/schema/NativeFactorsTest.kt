package com.eignex.klause.schema

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.compile.compile
import com.eignex.klause.factor.codec.factorCodecSamples
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.formats.json.JsonSchema
import com.eignex.klause.ir.Factor
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.BoolSpec
import com.eignex.klause.model.FloatSpec
import com.eignex.klause.model.IntSpec
import com.eignex.klause.model.NamedConstraint
import com.eignex.klause.model.SchemaEntry
import com.eignex.klause.propagation.bake
import com.eignex.skema.SchemaDef
import com.eignex.skema.SchemaJson
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals

class NativeFactorsTest {
    private val bools = List(6) { BoolHandle("b$it") }
    private val ints = List(6) { IntHandle("i$it", -10, 10) }
    private val reals = List(4) { FloatHandle("r$it", -5.0, 5.0) }
    private val serializer = SchemaDef.serializer(SchemaEntry.serializer())

    private fun definition(constraints: List<BoolExpr>): SchemaDef<SchemaEntry> = SchemaDef(
        buildMap<String, SchemaEntry> {
            bools.forEach { put(it.name, BoolSpec) }
            ints.forEach { put(it.name, IntSpec(-10, 10)) }
            reals.forEach { put(it.name, FloatSpec(-5.0, 5.0)) }
            constraints.forEachIndexed { i, constraint -> put("c$i", NamedConstraint(constraint)) }
        },
    )

    private fun ratio(num: Long, den: Long) = BigFraction.of(bigIntOf(num), bigIntOf(den))

    private fun compiledFactors(vararg constraints: BoolExpr): List<Factor> =
        definition(constraints.toList()).compile().problem.factors.toList()

    @Test
    fun `every built-in factor should pass through schema JSON and compilation with its kind and payload`() {
        val samples = factorCodecSamples().map { it.second }
        val schema = definition(samples.map { factor(it, bools, ints, reals) })

        val parsed = JsonSchema.parse(SchemaJson.encodeToString(serializer, schema))
        val problem = parsed.compile().problem

        assertEquals(schema, parsed)
        assertEquals(samples.map { it::class }, problem.factors.map { it::class })
        assertEquals(samples.map { it.structuralKey() }, problem.factors.map { it.structuralKey() })
    }

    @Test
    fun `a bound name should map the factor local ids to the compiled columns`() {
        val factor = compiledFactors(valuePrecede(1, 2, listOf(ints[4], ints[2]))).single() as ValuePrecedeChain

        assertEquals(listOf(4, 2), factor.xs.toList())
    }

    @Test
    fun `a constant distinct count should restrict the number of distinct values`() {
        class S : VariableSchema() {
            val x by intVar(1, 3)
            val y by intVar(1, 3)
            val z by intVar(1, 3)
            val count by constraint { nValue(2, listOf(x, y, z)) }
        }
        val definition = S().definition()
        val parsed = JsonSchema.parse(SchemaJson.encodeToString(serializer, definition))
        val compiled = parsed.compile()
        val ids = listOf("x", "y", "z").map { compiled.intVarIdByName.getValue(it) }

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertEquals(definition, parsed)
        assertEquals(18, samples.size)
        samples.forEach { sample -> assertEquals(2, ids.map { sample.intValue(it) }.distinct().size) }
    }

    @Test
    fun `a variable distinct count should exclude the requested values`() {
        class S : VariableSchema() {
            val n by intVar(0, 2)
            val x by intVar(0, 2)
            val y by intVar(0, 2)
            val count by constraint { nValue(n, listOf(x, y), except = setOf(0L)) }
        }
        val definition = S().definition()
        val parsed = JsonSchema.parse(SchemaJson.encodeToString(serializer, definition))
        val compiled = parsed.compile()
        val n = compiled.intVarIdByName.getValue("n")
        val ids = listOf("x", "y").map { compiled.intVarIdByName.getValue(it) }

        val samples = BacktrackSolver(compiled.problem.bake()).enumerate(BacktrackParams(randomSeed = 0L)).toList()

        assertEquals(definition, parsed)
        assertEquals(9, samples.size)
        samples.forEach { sample ->
            val count = ids.map { sample.intValue(it) }.filter { it != 0L }.distinct().size
            assertEquals(count.toLong(), sample.intValue(n))
        }
    }

    @Test
    fun `an exact distinct operand should keep its rational coefficients`() {
        val operands = listOf(
            AffineOperand(ints = listOf(ints[0] to ratio(1, 3))),
            AffineOperand(reals = listOf(reals[1] to ratio(-7, 2)), constant = ratio(1, 5)),
        )

        val factor = compiledFactors(distinct(operands)).single() as AllDifferent

        assertEquals(listOf(listOf(ratio(1, 3)), listOf(ratio(-7, 2))), factor.operands.map { it.coefficients })
        assertEquals(ratio(1, 5), factor.operands[1].constant)
    }
}
