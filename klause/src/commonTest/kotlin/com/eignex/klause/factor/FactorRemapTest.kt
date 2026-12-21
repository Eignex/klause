package com.eignex.klause.factor

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.global.Sort
import com.eignex.klause.factor.global.SymmetricAllDifferent
import com.eignex.klause.factor.global.ValuePrecede
import com.eignex.klause.factor.objective.MutableObjectiveBound
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals

class FactorRemapTest {

    private val intMap = IntArray(64) { it + 100 }
    private val boolMap = IntArray(64) { it + 50 }
    private val mapping = VarRemap(boolMap, intMap)

    private fun pos(v: Int) = Lit.make(v, true)
    private fun neg(v: Int) = Lit.make(v, false)

    @Test
    fun `literal scopes should keep extras first and fold both polarities in encounter order`() {
        val literals = intArrayOf(neg(6), pos(4), neg(2), pos(6), pos(1))

        assertEquals(listOf(4, 3, 6, 2, 1), literals.litVars(4, 3, 4).toList())
        assertEquals(listOf(4, 3, 6, 2, 1), literals.litVars(4, 3, 4, 3).toList())
    }

    @Test
    fun `clause scope views should agree on distinct Boolean variables in source order`() {
        val clause: Factor = Clause(intArrayOf(neg(6), pos(4), pos(6), neg(2)))

        assertEquals(listOf(6, 4, 2), clause.boolVars.toList())
        assertEquals(clause.variables.boolVars.toList(), clause.boolVars.toList())
        assertEquals(emptyList(), clause.intVars.toList())
    }

    private fun assertVarsShifted(name: String, f: Factor) {
        val out = f.remap(mapping)
        assertEquals(f.intVars.map { mapping.int(it) }.toSet(), out.intVars.toSet(), "$name int vars")
        assertEquals(f.boolVars.map { mapping.bool(it) }.toSet(), out.boolVars.toSet(), "$name bool vars")
    }

    @Test
    fun `every factor should remap all of its variables`() {
        val factors: List<Pair<String, Factor>> = listOf(
            "Linear" to Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
            "Clause" to Clause(intArrayOf(pos(0), neg(1))),
            "Cardinality" to Cardinality(intArrayOf(pos(0), pos(1)), 1, 2),
            "Xor" to Xor(intArrayOf(pos(0), pos(1)), 1),
            "PseudoBoolean" to PseudoBoolean(longArrayOf(1, 2), intArrayOf(pos(0), pos(1)), PbOp.LE, 2L),
            "Linear(reified)" to Linear.reified(Lit.make(2, true), intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
            "ReifiedCardinality" to ReifiedCardinality(2, intArrayOf(pos(0), pos(1)), 1, 2),
            "ReifiedPseudoBoolean" to
                ReifiedPseudoBoolean(2, longArrayOf(1, 1), intArrayOf(pos(0), pos(1)), PbOp.LE, 2L),
            "AllDifferent" to AllDifferent(intArrayOf(0, 1, 2), 0, 3),
            "AllDifferent(opt)" to AllDifferent(intArrayOf(0, 1), 0, 2, intArrayOf(pos(3), pos(4))),
            "Element(vars)" to Element(0, 1, longArrayOf(2, 3), arrIsVars = true, indexOffset = 1),
            "Element(const)" to Element(0, 1, longArrayOf(5, 6), arrIsVars = false, indexOffset = 1),
            "Product" to Product(0, 1, 2),
            "Table" to Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1)),
            "ArrayMinMax" to ArrayMinMax(0, intArrayOf(1, 2), max = true),
            "Sort" to Sort(intArrayOf(0, 1), intArrayOf(2, 3)),
            "LexLess" to LexLess(intArrayOf(0, 1), intArrayOf(2, 3), strict = true),
            "Inverse" to Inverse(intArrayOf(0, 1), intArrayOf(2, 3), fOffset = 0, gOffset = 0),
            "SymmetricAllDifferent" to SymmetricAllDifferent(intArrayOf(0, 1, 2)),
            "NValue" to NValue(0, intArrayOf(1, 2, 3)),
            "Circuit" to Circuit(intArrayOf(1, 2, 0)),
            "Subcircuit" to Circuit(intArrayOf(0, 1, 2), subcircuit = true),
            "Cumulative" to Cumulative(intArrayOf(0, 1), longArrayOf(2, 2), longArrayOf(1, 1), 3L),
            "Cumulative(vars)" to Cumulative(
                intArrayOf(0, 1),
                longArrayOf(2, 2),
                longArrayOf(1, 1),
                3L,
                durationVars = intArrayOf(2, 3),
                resourceVars = intArrayOf(4, 5),
                capacityVar = 6,
            ),
            "Disjunctive" to Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 2)),
            "Diffn" to Diffn(intArrayOf(0, 1), intArrayOf(2, 3), longArrayOf(1, 1), longArrayOf(1, 1)),
            "Diffn(vars)" to Diffn(
                intArrayOf(0, 1),
                intArrayOf(2, 3),
                longArrayOf(1, 1),
                longArrayOf(1, 1),
                widthVars = intArrayOf(4, 5),
                heightVars = intArrayOf(6, 7),
            ),
            "GlobalCardinality(lohi)" to GlobalCardinality(
                intArrayOf(0, 1, 2),
                longArrayOf(0, 1),
                countLow = intArrayOf(0, 0),
                countHigh = intArrayOf(3, 3),
            ),
            "GlobalCardinality(counts)" to
                GlobalCardinality(intArrayOf(0, 1, 2), longArrayOf(0, 1), countVars = intArrayOf(3, 4)),
            "Regular" to Regular(intArrayOf(0, 1), 2, 2, longArrayOf(1, 2, 2, 1), 1, intArrayOf(2)),
            "GaussianXor" to GaussianXor(
                listOf(Xor(intArrayOf(pos(0), pos(1)), 1), Xor(intArrayOf(pos(1), pos(2)), 0)),
            ),
        )
        for ((name, f) in factors) assertVarsShifted(name, f)
    }

    @Test
    fun `cumulative capacityVar sentinel should survive while a real one remaps`() {
        val constCap =
            Cumulative(intArrayOf(0), longArrayOf(2), longArrayOf(1), 3L).remap(mapping) as Cumulative
        assertEquals(-1, constCap.capacityVar)
        val varCap = Cumulative(intArrayOf(0), longArrayOf(2), longArrayOf(1), 3L, capacityVar = 6)
            .remap(mapping) as Cumulative
        assertEquals(106, varCap.capacityVar)
    }

    @Test
    fun `real columns should be renumbered by the same remap`() {
        val realMap = IntArray(64) { it + 20 }
        val withReals = VarRemap(boolMap, intMap, realMap)
        val row = Linear(
            intVars = intArrayOf(0),
            intCoeffs = doubleArrayOf(1.0),
            realVars = intArrayOf(3),
            realCoeffs = doubleArrayOf(2.0),
            op = LinearOp.LE,
            bound = 1.5,
        )

        val out = row.remap(withReals)

        assertEquals(listOf(100), out.vars.toList())
        assertEquals(listOf(23), out.realVars.toList())
    }

    private val permutation = IntArray(64) { (it * 45) % 64 }.let { VarRemap(it, it, it) }

    private val keyedFactors: List<Pair<String, Factor>> = listOf(
        "Linear(exact)" to Linear.exact(
            intArrayOf(Term.ofIntVar(5), Term.ofRealVar(3), Term.ofIntVar(0)),
            listOf(
                BigFraction.of(bigIntOf(3), bigIntOf(2)),
                BigFraction.of(parseBigInt("170141183460469231731687303715884105727"), BIG_ONE),
                BigFraction.ofLong(-4),
            ),
            LinearOp.GE,
            BigFraction.ONE,
            reification = Linear.Reification.EQUIVALENT,
            activatorLit = Lit.make(2, true),
        ),
        "Increasing" to Increasing(intArrayOf(3, 1, 5), strict = true),
        "Sort" to Sort(intArrayOf(4, 0, 2), intArrayOf(6, 1, 7)),
        "Inverse" to Inverse(intArrayOf(5, 0, 3), intArrayOf(2, 7, 4), fOffset = 1, gOffset = 0),
        "AllDifferent" to AllDifferent(intArrayOf(6, 2, 9), 0, 10),
        "AllDifferent(opt)" to AllDifferent(intArrayOf(6, 2), 0, 10, intArrayOf(pos(4), neg(1))),
        "ArrayMinMax" to ArrayMinMax(0, intArrayOf(7, 2, 5), max = true),
        "Product" to Product(8, 1, 4),
        "Linear(reified)" to
            Linear.reified(Lit.make(2, true), intArrayOf(3, -1, 2), intArrayOf(5, 0, 7), LinearOp.LE, 3),
        "Linear" to Linear(intArrayOf(3, -1, 2), intArrayOf(5, 0, 7), LinearOp.LE, 3),
        "Linear(wide)" to Linear(
            intArrayOf(5, 0, 7),
            arrayOf(
                parseBigInt("170141183460469231731687303715884105727"),
                bigIntOf(-3),
                bigIntOf(2),
            ),
            LinearOp.LE,
            parseBigInt("340282366920938463463374607431768211455"),
        ),
        "Linear(real)" to Linear(
            intVars = intArrayOf(5, 0),
            intCoeffs = doubleArrayOf(1.5, -2.0),
            realVars = intArrayOf(3, 6),
            realCoeffs = doubleArrayOf(0.25, 4.0),
            op = LinearOp.LE,
            bound = 7.5,
        ),
        "Linear(reifiedReal)" to Linear.reified(
            activatorLit = Lit.make(1, true),
            intVars = intArrayOf(5, 0),
            intCoeffs = doubleArrayOf(1.5, -2.0),
            realVars = intArrayOf(3, 6),
            realCoeffs = doubleArrayOf(0.25, 4.0),
            op = LinearOp.LE,
            bound = 7.5,
        ),
        "RealProduct" to Product.mixed(
            intOperand = 2,
            realOperand = 4,
            result = 9,
        ),
        "Cardinality" to Cardinality(intArrayOf(pos(4), neg(1), pos(6)), 1, 2),
        "Clause" to Clause(intArrayOf(pos(4), neg(1), pos(6))),
        "Binary Clause" to Clause(intArrayOf(pos(4), neg(1))),
        "Xor" to Xor(intArrayOf(pos(3), neg(5), pos(0)), 1),
        "PseudoBoolean" to PseudoBoolean(longArrayOf(2, 1, 3), intArrayOf(pos(4), neg(2), pos(7)), PbOp.LE, 2),
        "Regular" to Regular(
            intArrayOf(6, 2),
            numStates = 2,
            alphabetSize = 2,
            transitions = longArrayOf(1, 2, 2, 1),
            q0 = 1,
            accepting = intArrayOf(1),
        ),
        "Table" to Table(intArrayOf(3, 7), longArrayOf(0, 0, 1, 4, 2, 2)),
        "Circuit" to Circuit(intArrayOf(3, 1, 5)),
        "Subcircuit" to Circuit(intArrayOf(4, 2, 6), subcircuit = true),
        "LexLess" to LexLess(intArrayOf(1, 3), intArrayOf(5, 0), strict = true),
        "SymmetricAllDifferent" to SymmetricAllDifferent(intArrayOf(2, 4, 6), indexOffset = 0),
        "ValuePrecede" to ValuePrecede(2L, 5L, intArrayOf(1, 3, 0)),
        "ReifiedCardinality" to ReifiedCardinality(0, intArrayOf(pos(4), neg(1), pos(6)), 1, 2),
        "ReifiedPseudoBoolean" to
            ReifiedPseudoBoolean(0, longArrayOf(2, 1, 3), intArrayOf(pos(4), neg(2), pos(7)), PbOp.LE, 2),
        "Cumulative" to Cumulative(
            intArrayOf(1, 2),
            longArrayOf(3, 4),
            longArrayOf(1, 1),
            5,
            intArrayOf(pos(0), neg(6)),
            intArrayOf(7, 8),
            intArrayOf(9, 10),
            11,
        ),
        "Diffn" to Diffn(
            intArrayOf(1, 2),
            intArrayOf(3, 4),
            longArrayOf(5, 5),
            longArrayOf(6, 6),
            intArrayOf(7, 8),
            intArrayOf(9, 10),
            false,
        ),
        "Disjunctive" to Cumulative.unary(
            intArrayOf(1, 2),
            longArrayOf(3, 4),
            intArrayOf(pos(0), neg(5)),
            intArrayOf(6, 7),
        ),
        "Mdd" to Mdd(
            intArrayOf(1, 2),
            intArrayOf(1, 1, 1),
            intArrayOf(0, 4, 8),
            longArrayOf(0, 0, 0, 1, 0, 1, 0, 2),
            0,
            intArrayOf(0),
            4,
            11,
        ),
        "ObjectiveBound" to ObjectiveBoundFactor(
            intArrayOf(0, 3),
            longArrayOf(1, 1),
            intArrayOf(2, 4),
            longArrayOf(1, 1),
            MutableObjectiveBound(0L),
        ),
    )

    @Test
    fun `an exact row remapped onto one column should drop the cancelled term from its key`() {
        val row = Linear.exact(
            intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1), Term.ofIntVar(2)),
            listOf(BigFraction.ofLong(2), BigFraction.ofLong(-2), BigFraction.ofLong(5)),
            LinearOp.LE,
            BigFraction.ofLong(3),
        )
        val expected = Linear.exact(
            intArrayOf(Term.ofIntVar(0)),
            listOf(BigFraction.ofLong(5)),
            LinearOp.LE,
            BigFraction.ofLong(3),
        )
        val merge = VarRemap(IntArray(0), intArrayOf(1, 1, 0))

        val hash = row.remapStructuralHash(merge)

        assertEquals(expected.structuralKey(), row.remap(merge).structuralKey())
        assertEquals(row.remap(merge).structuralKey().hashCode(), hash)
    }

    @Test
    fun `remapStructuralHash should equal the remapped key hash for every factor`() {
        for ((name, f) in keyedFactors) {
            assertEquals(
                f.remap(permutation).structuralKey().hashCode(),
                f.remapStructuralHash(permutation),
                name,
            )
        }
    }
}
