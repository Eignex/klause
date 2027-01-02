package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.NativeSessionAssignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.real.RationalPolynomial
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtArrayValuesTest {
    @Test
    fun `Boolean array equality should match every finite truth table`() {
        var comparisons = 0
        val source = admitSmt("(declare-const b Bool)").copy(sourceChecks = listOf(SmtSourceCheck { values ->
            val sort = SmtSort.Array(SmtSort.Bool, SmtSort.Bool)
            for (left in 0..3) {
                for (right in 0..3) {
                    val a = SmtValue.Array(sort, SmtValue.Boolean(false), listOf(
                        SmtValue.Boolean(false) to SmtValue.Boolean(left and 1 != 0),
                        SmtValue.Boolean(true) to SmtValue.Boolean(left and 2 != 0)))
                    val b = SmtValue.Array(sort, SmtValue.Boolean(true), listOf(
                        SmtValue.Boolean(false) to SmtValue.Boolean(right and 1 != 0),
                        SmtValue.Boolean(true) to SmtValue.Boolean(right and 2 != 0)))
                    assertEquals(left == right, values.equal(a, b))
                    comparisons++
                }
            }
            true
        }))

        source.reconstructModel({ false }, { "0" }, { "0.0" })

        assertEquals(16, comparisons)
    }

    @Test
    fun `infinite index domains should retain differences outside finite updates`() {
        val source = admitSmt("(declare-const b Bool)").copy(sourceChecks = listOf(SmtSourceCheck { values ->
            val sort = SmtSort.Array(SmtSort.Int, SmtSort.Bool)
            val a = SmtValue.Array(sort, SmtValue.Boolean(false), emptyList())
            val b = SmtValue.Array(sort, SmtValue.Boolean(true),
                listOf(SmtValue.Integer("0") to SmtValue.Boolean(false)))
            values.equal(a, b) == false
        }))

        val model = source.reconstructModel({ false }, { "0" }, { "0.0" })

        assertEquals(1, model.values.size)
    }

    @Test
    fun `unknown free sort cardinality should withhold differing default equality`() {
        val source = admitSmt("(declare-const b Bool)").copy(sourceChecks = listOf(SmtSourceCheck { values ->
            val indexSort = SmtSort.Uninterpreted("U")
            val sort = SmtSort.Array(indexSort, SmtSort.Bool)
            val a = SmtValue.Array(sort, SmtValue.Boolean(false), emptyList())
            val b = SmtValue.Array(sort, SmtValue.Boolean(true), listOf(
                SmtValue.Uninterpreted(indexSort, "u") to SmtValue.Boolean(false)))
            values.equal(a, b) == null
        }))

        val model = source.reconstructModel({ false }, { "0" }, { "0.0" })

        assertEquals(1, model.values.size)
    }

    @Test
    fun `real indexes should overwrite equal exact values with different spellings`() {
        val source = admitSmt("(declare-const x Real) (declare-const y Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values ->
                val sort = SmtSort.Array(SmtSort.Real, SmtSort.Bool)
                val array = SmtValue.Array(sort, SmtValue.Boolean(false), listOf(
                    values.value("x") to SmtValue.Boolean(false), values.value("y") to SmtValue.Boolean(true)))
                smtArraySelect(array, values.value("x"), values) == SmtValue.Boolean(true)
            }))

        val model = source.reconstructModel({ false }, { "0" }, { if (it == 0) "0.5" else "(/ 1.0 2.0)" })

        assertEquals(2, model.values.size)
    }

    @Test
    fun `native algebraic array indexes should compare by exact value`() {
        val arithmetic = AlgebraicArithmetic()
        val first = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val second = arithmetic.roots(RationalPolynomial.of(-4, 0, 0, 0, 1)).last()
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0, 2.0),
            algebraicReals = listOf(first, second))
        val source = admitSmt("(declare-const x Real) (declare-const y Real)").copy(
            sourceChecks = listOf(SmtSourceCheck { values ->
                val sort = SmtSort.Array(SmtSort.Real, SmtSort.Bool)
                val array = SmtValue.Array(sort, SmtValue.Boolean(false),
                    listOf(values.value("x") to SmtValue.Boolean(true)))
                smtArraySelect(array, values.value("y"), values) == SmtValue.Boolean(true)
            }))

        val model = source.reconstructModel(sample)

        assertTrue(model.values[0].second != model.values[1].second)
    }

    @Test
    fun `array indexes should compare extensionally despite redundant updates`() {
        val source = admitSmt("(declare-const b Bool)").copy(sourceChecks = listOf(SmtSourceCheck { values ->
            val indexSort = SmtSort.Array(SmtSort.Bool, SmtSort.Bool)
            val a = SmtValue.Array(indexSort, SmtValue.Boolean(false), emptyList())
            val b = SmtValue.Array(indexSort, SmtValue.Boolean(false), listOf(
                SmtValue.Boolean(true) to SmtValue.Boolean(false)))
            val array = SmtValue.Array(SmtSort.Array(indexSort, SmtSort.Bool), SmtValue.Boolean(false),
                listOf(a to SmtValue.Boolean(true)))
            smtArraySelect(array, b, values) == SmtValue.Boolean(true)
        }))

        val model = source.reconstructModel({ false }, { "0" }, { "0.0" })

        assertEquals(1, model.values.size)
    }

    @Test
    fun `unobserved array ranks should instantiate typed total polymorphic models`() {
        val source = admitSmt("(declare-sort-parameter A) (declare-const a A) " +
            "(declare-fun f (A) A) (assert (= (f a) a))")
        val family = source.originalSource!!.polymorphicModel!!
        val sort = SmtSort.Array(SmtSort.Bool, SmtSort.Bool)
        val assignment = source.satisfyingAssignment() as NativeSessionAssignment
        val values = (assignment.payload as SmtSessionWitness).values(ExecutionControl.Never)

        val constant = family.instantiate("a", emptyList(), sort, values)
        val function = family.instantiate("f", listOf(sort), sort, values) as SmtValue.Function
        val images = function.entries.map { it.first.single() }

        assertEquals(false, values.equal(images[0], images[1]))
        assertTrue(images.all { it is SmtValue.Array })
        assertTrue(constant is SmtValue.Array)
    }

    @Test
    fun `shared store versions should preserve independent branches and order`() {
        val sort = SmtSort.Array(SmtSort.Int, SmtSort.Int)
        val base = SmtValue.Array(sort, SmtValue.Integer("0"), smtArrayEntries(ArrayList()))
        var branchPoint = base
        for (i in 0 until 8) {
            branchPoint = smtArrayStore(
                branchPoint,
                SmtValue.Integer(i.toString()),
                SmtValue.Integer((i + 10).toString()),
            )
        }
        var trunk = branchPoint
        for (i in 8 until 16) {
            trunk = smtArrayStore(trunk, SmtValue.Integer(i.toString()), SmtValue.Integer((i + 10).toString()))
        }
        val branchA = smtArrayStore(
            smtArrayStore(branchPoint, SmtValue.Integer("8"), SmtValue.Integer("100")),
            SmtValue.Integer("9"),
            SmtValue.Integer("101"),
        )
        val branchB = smtArrayStore(
            smtArrayStore(branchPoint, SmtValue.Integer("8"), SmtValue.Integer("200")),
            SmtValue.Integer("10"),
            SmtValue.Integer("202"),
        )

        val source = admitSmt("(declare-const b Bool)")
        withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            assertEquals(16, trunk.entries.size)
            assertEquals(10, branchA.entries.size)
            assertEquals(10, branchB.entries.size)
            assertEquals(SmtValue.Integer("18"), smtArraySelect(trunk, SmtValue.Integer("8"), values))
            assertEquals(SmtValue.Integer("100"), smtArraySelect(branchA, SmtValue.Integer("8"), values))
            assertEquals(SmtValue.Integer("200"), smtArraySelect(branchB, SmtValue.Integer("8"), values))
            assertEquals(SmtValue.Integer("17"), branchA.entries[7].second)
            assertEquals(SmtValue.Integer("101"), branchA.entries.asReversed().first().second)
            assertEquals(SmtValue.Integer("202"), branchB.entries.asReversed().first().second)
        }
    }

    @Test
    fun `incremental store comparison should decide matching and mismatched single updates`() {
        val sort = SmtSort.Array(SmtSort.BitVector(8), SmtSort.BitVector(8))
        val zero = SmtValue.BitVector("00000000")
        val one = SmtValue.BitVector("00000001")
        val two = SmtValue.BitVector("00000010")
        val base = SmtValue.Array(sort, zero, smtArrayEntries(ArrayList()))
        val stored = smtArrayStore(base, zero, one)
        val cases = listOf(
            Triple(zero, one, true),
            Triple(zero, two, false),
            Triple(one, one, false),
        )

        val source = admitSmt("(declare-const b Bool)")
        withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            for ((index, element, expected) in cases) {
                assertEquals(expected, values.equal(stored, smtArrayStore(base, index, element)))
            }
        }
    }

    @Test
    fun `shared prefix array equality should ignore shadowed writes`() {
        val sort = SmtSort.Array(SmtSort.BitVector(8), SmtSort.BitVector(8))
        val zero = SmtValue.BitVector("00000000")
        val one = SmtValue.BitVector("00000001")
        val two = SmtValue.BitVector("00000010")
        val base = SmtValue.Array(sort, zero, smtArrayEntries(ArrayList()))
        val overwritten = smtArrayStore(smtArrayStore(base, zero, one), zero, two)
        val direct = smtArrayStore(base, zero, two)

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(overwritten, direct)
        }

        assertEquals(true, equal)
    }

    @Test
    fun `shared prefix array equality should ignore redundant writes matching the base`() {
        val sort = SmtSort.Array(SmtSort.BitVector(8), SmtSort.BitVector(8))
        val zero = SmtValue.BitVector("00000000")
        val one = SmtValue.BitVector("00000001")
        val base = SmtValue.Array(sort, zero, smtArrayEntries(ArrayList()))
        val s1 = smtArrayStore(base, zero, one)
        val redundant = smtArrayStore(s1, one, zero)

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(redundant, s1)
        }

        assertEquals(true, equal)
    }

    @Test
    fun `finite bitvector arrays with differing defaults should differ before all indexes are covered`() {
        val sort = SmtSort.Array(SmtSort.BitVector(2), SmtSort.Bool)
        val keys = listOf("00", "01", "10").map(SmtValue::BitVector)
        var left = SmtValue.Array(sort, SmtValue.Boolean(false), smtArrayEntries(ArrayList()))
        var right = SmtValue.Array(sort, SmtValue.Boolean(true), smtArrayEntries(ArrayList()))
        for (i in keys.indices) {
            left = smtArrayStore(left, keys[i], SmtValue.Boolean(i % 2 == 0))
            right = smtArrayStore(right, keys[i], SmtValue.Boolean(i % 2 == 0))
        }

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(left, right)
        }

        assertEquals(false, equal)
    }

    @Test
    fun `finite bitvector arrays with differing defaults should match once all indexes are covered`() {
        val sort = SmtSort.Array(SmtSort.BitVector(2), SmtSort.Bool)
        val keys = listOf("00", "01", "10", "11").map(SmtValue::BitVector)
        var left = SmtValue.Array(sort, SmtValue.Boolean(false), smtArrayEntries(ArrayList()))
        var right = SmtValue.Array(sort, SmtValue.Boolean(true), smtArrayEntries(ArrayList()))
        for (i in keys.indices) {
            left = smtArrayStore(left, keys[i], SmtValue.Boolean(i % 2 == 0))
            right = smtArrayStore(right, keys[i], SmtValue.Boolean(i % 2 == 0))
        }

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(left, right)
        }

        assertEquals(true, equal)
    }

    @Test
    fun `incremental store comparison should withhold undecided element equality`() {
        val indexSort = SmtSort.Uninterpreted("U")
        val elemSort = SmtSort.Array(indexSort, SmtSort.Bool)
        val outerSort = SmtSort.Array(SmtSort.Int, elemSort)
        val u0 = SmtValue.Uninterpreted(indexSort, "u0")
        val arrA = SmtValue.Array(elemSort, SmtValue.Boolean(false), listOf(u0 to SmtValue.Boolean(false)))
        val arrB = SmtValue.Array(elemSort, SmtValue.Boolean(true), listOf(u0 to SmtValue.Boolean(false)))
        val base = SmtValue.Array(outerSort, arrA, smtArrayEntries(ArrayList()))
        val withUndecided = smtArrayStore(base, SmtValue.Integer("0"), arrB)
        val expected = smtArrayStore(base, SmtValue.Integer("0"), arrA)

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(withUndecided, expected)
        }

        assertNull(equal)
    }

    @Test
    fun `shared prefix array equality should withhold undecided suffix element equality`() {
        val indexSort = SmtSort.Uninterpreted("U")
        val elemSort = SmtSort.Array(indexSort, SmtSort.Bool)
        val outerSort = SmtSort.Array(SmtSort.Int, elemSort)
        val u0 = SmtValue.Uninterpreted(indexSort, "u0")
        val arrA = SmtValue.Array(elemSort, SmtValue.Boolean(false), listOf(u0 to SmtValue.Boolean(false)))
        val arrB = SmtValue.Array(elemSort, SmtValue.Boolean(true), listOf(u0 to SmtValue.Boolean(false)))
        val base = SmtValue.Array(outerSort, arrA, smtArrayEntries(ArrayList()))
        val withUndecided = smtArrayStore(base, SmtValue.Integer("0"), arrB)

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(withUndecided, base)
        }

        assertNull(equal)
    }

    @Test
    fun `shared prefix array equality should return false when another suffix key provably differs`() {
        val indexSort = SmtSort.Uninterpreted("U")
        val elemSort = SmtSort.Array(indexSort, SmtSort.Bool)
        val outerSort = SmtSort.Array(SmtSort.Int, elemSort)
        val u0 = SmtValue.Uninterpreted(indexSort, "u0")
        val arrA = SmtValue.Array(elemSort, SmtValue.Boolean(false), listOf(u0 to SmtValue.Boolean(false)))
        val arrB = SmtValue.Array(elemSort, SmtValue.Boolean(true), listOf(u0 to SmtValue.Boolean(false)))
        val arrC = SmtValue.Array(elemSort, SmtValue.Boolean(false), listOf(u0 to SmtValue.Boolean(true)))
        val base = SmtValue.Array(outerSort, arrA, smtArrayEntries(ArrayList()))
        val withDifferent = smtArrayStore(
            smtArrayStore(base, SmtValue.Integer("0"), arrB),
            SmtValue.Integer("1"),
            arrC,
        )

        val source = admitSmt("(declare-const b Bool)")
        val equal = withSmtModelValues(source, { false }, { "0" }, { "0.0" }, ExecutionControl.Never) { values, _ ->
            values.equal(withDifferent, base)
        }

        assertEquals(false, equal)
    }

    @Test
    fun `incremental store validation over distinct 8-bit stores should stay linear`() {
        fun validateChain(length: Int): Pair<Int, Long> {
            val sort = SmtSort.Array(SmtSort.BitVector(8), SmtSort.BitVector(8))
            val zero = SmtValue.BitVector("00000000")
            val versions = ArrayList<SmtValue.Array>(length + 1)
            versions.add(SmtValue.Array(sort, zero, smtArrayEntries(ArrayList())))
            val keys = List(length) { i -> SmtValue.BitVector(i.toString(2).padStart(8, '0')) }
            for (i in 0 until length) {
                versions.add(smtArrayStore(versions.last(), keys[i], zero))
            }
            var equalCalls = 0
            var work = 0L
            val source = admitSmt("(declare-const b Bool)")
            val control = ExecutionControl(accounting = WorkMeter { work += it })
            withSmtModelValues(source, { false }, { "0" }, { "0.0" }, control) { baseValues, _ ->
                val counting = object : SmtModelValues by baseValues {
                    override fun equal(left: SmtValue, right: SmtValue): Boolean? {
                        equalCalls++
                        return baseValues.equal(left, right)
                    }
                }
                for (i in 0 until length) {
                    val expected = smtArrayStore(versions[i], keys[i], zero)
                    assertEquals(true, smtArraysEqual(versions[i + 1], expected, counting))
                }
                assertEquals(true, smtArraysEqual(versions.last(), versions.first(), counting))
            }
            return equalCalls to work
        }

        val (calls16, work16) = validateChain(16)
        val (calls64, work64) = validateChain(64)

        assertEquals(0, calls16)
        assertEquals(0, calls64)
        assertTrue(work64 < work16 * 8, "expected linear validation work, got $work16 -> $work64")
    }
}
