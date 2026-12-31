package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IncrementalBitVectorOpComponentTest {
    @Test
    fun `a commutative operation should retain both operands when the caller reuses its buffers`() {
        SmtTermSession().use { s ->
            val left = s.bvLiterals(s.bvConst("0011")).copyOf()
            val right = s.bvLiterals(s.bvConst("0101")).copyOf()
            val sum = s.registerLazyBvOp(LazyBvOpKind.ADD, left, right)

            left.fill(0)
            right.fill(0)
            val reversed = s.registerLazyBvOp(
                LazyBvOpKind.ADD, s.bvLiterals(s.bvConst("0101")), s.bvLiterals(s.bvConst("0011")),
            )
            val word = s.bvFromLiterals(sum)
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertContentEquals(sum, reversed)
            assertEquals("1000", sat.model.bitVectorValue(word))
        }
    }

    @Test
    fun `a root comparison treats the top bit of a full operand word as unsigned`() {
        SmtTermSession().use { s ->
            val zero = s.bvLiterals(s.bvConst("0".repeat(64)))
            val high = s.bvLiterals(s.bvConst("1" + "0".repeat(63)))
            val less = s.boolTermOf(s.registerLazyBvOp(LazyBvOpKind.ULT, zero, high).single())
            s.assertFormula(s.not(less))
            val a = s.declareConst("a", SmtTermSort.Bool)
            val b = s.declareConst("b", SmtTermSort.Bool)
            s.assertFormula(s.or(listOf(a, b)))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }

    @Test
    fun `a shift reads complemented completed words across a zero word and a partial top word`() {
        SmtTermSession().use { s ->
            val value = "101" + "0".repeat(64) + "1" + "0".repeat(61) + "11"
            val ones = s.bvLiterals(s.bvConst("1".repeat(value.length)))
            val inverted = s.registerLazyBvOp(LazyBvOpKind.XOR, s.bvLiterals(s.bvConst(value)), ones)
            val input = inverted.map { it xor 1 }.toIntArray()
            val one = s.bvLiterals(s.bvConst("0".repeat(value.length - 1) + "1"))
            val shifted = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.LSHR, input, one))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals("0" + value.dropLast(1), sat.model.bitVectorValue(shifted))
        }
    }

    @Test
    fun `a root check should read a high result bit after skipping free lower bits`() {
        SmtTermSession().use { s ->
            val input = s.bvConst("01" + "0".repeat(64))
            val negated = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.NEG, s.bvLiterals(input)))
            s.assertFormula(s.not(s.bvBits(negated)[65]))
            val a = s.declareConst("a", SmtTermSort.Bool)
            val b = s.declareConst("b", SmtTermSort.Bool)
            s.assertFormula(s.or(listOf(a, b)))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }

    @Test
    fun `a lazy result should preserve the sign bit and the next word independently`() {
        SmtTermSession().use { s ->
            val input = s.bvConst("01" + "0".repeat(63))
            val negated = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.NEG, s.bvLiterals(input)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals("11" + "0".repeat(63), sat.model.bitVectorValue(negated))
        }
    }

    @Test
    fun `a chain of lazy words completes signed literals without guessing the free bits`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.BitVector(8))
            val inverted = s.bvLiterals(x).map { it xor 1 }.toIntArray()
            val sum = s.registerLazyBvOp(LazyBvOpKind.ADD, s.bvLiterals(x), inverted)
            val sumTerm = s.bvFromLiterals(sum)
            val word = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.XOR, sum, inverted))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals(sat.model.bitVectorValue(x), sat.model.bitVectorValue(word))
            assertEquals("11111111", sat.model.bitVectorValue(sumTerm))
        }
    }

    @Test
    fun `a lazy word that reads a contradicted one keeps exact semantics`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.BitVector(8))
            val y = s.declareConst("y", SmtTermSort.BitVector(8))
            val sumBits = s.registerLazyBvOp(LazyBvOpKind.ADD, s.bvLiterals(x), s.bvLiterals(y))
            val sum = s.bvFromLiterals(sumBits)
            val negated = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.NEG, sumBits))
            s.assertRootBitVectorEqual(x, s.bvConst("00000001"))
            s.assertFormula(s.not(s.bvBits(sum)[0]))
            s.assertFormula(s.bvBits(negated)[1])

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())

            val values = listOf(y, sum, negated).map { sat.model.bitVectorValue(it).toInt(2) }
            assertEquals((1 + values[0]) % 256, values[1])
            assertEquals((256 - values[1]) % 256, values[2])
        }
    }

    @Test
    fun `a forced low bit conflict refutes a lazy word before unrelated choices`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.BitVector(32))
            val neg = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.NEG, s.bvLiterals(x)))
            s.assertFormula(s.bvBits(x).first())
            s.assertFormula(s.not(s.bvBits(neg).first()))
            val a = s.declareConst("a", SmtTermSort.Bool)
            val b = s.declareConst("b", SmtTermSort.Bool)
            s.assertFormula(s.or(listOf(a, b)))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }

    @Test
    fun `congruence checks use the completed value of a lazy argument`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(8)
            val x = s.declareConst("x", sort)
            val bits = s.bvLiterals(x)
            val inverted = bits.map { it xor 1 }.toIntArray()
            val sum = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.ADD, bits, inverted))
            val f = s.declareFun("f", listOf(sort), SmtTermSort.Uninterpreted("U"))
            val left = s.apply(f, listOf(sum))
            val right = s.apply(f, listOf(s.bvConst("00000000")))
            s.assertFormula(s.not(s.eq(left, right)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals("11111111", sat.model.bitVectorValue(sum))
        }
    }

    @Test
    fun `lazy 80-bit multiplication and division check exact witnesses and refute mismatches`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(80)
            val a = s.declareConst("a", sort)
            val b = s.declareConst("b", sort)
            val prod = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(a), s.bvLiterals(b)))
            val quot = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.UDIV, s.bvLiterals(a), s.bvLiterals(b)))
            val rem = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.UREM, s.bvLiterals(a), s.bvLiterals(b)))

            val valA = "0".repeat(74) + "100101"
            val valB = "0".repeat(76) + "0101"
            s.assertRootBitVectorEqual(a, s.bvConst(valA))
            s.assertRootBitVectorEqual(b, s.bvConst(valB))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0".repeat(72) + "10111001", sat.model.bitVectorValue(prod))
            assertEquals("0".repeat(77) + "111", sat.model.bitVectorValue(quot))
            assertEquals("0".repeat(78) + "10", sat.model.bitVectorValue(rem))

            s.push(1)
            s.assertFormula(s.distinct(listOf(prod, s.bvConst("0".repeat(72) + "10111001"))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)
        }
    }

    @Test
    fun `lazy bitvector ops match SMT-LIB signed division remainder modulo and overflow edge cases`() {
        val width = 32
        val modulus = BIG_ONE shl width
        val minSigned = BIG_ONE shl (width - 1)
        val minusOne = modulus - BIG_ONE
        val nine = bigIntOf(9L)
        val negSeven = modulus - bigIntOf(7L)
        val three = bigIntOf(3L)

        assertEquals(minusOne, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UDIV, nine, BIG_ZERO, width))
        assertEquals(nine, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UREM, nine, BIG_ZERO, width))
        assertEquals(minusOne, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIV, nine, BIG_ZERO, width))
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIV, minusOne, BIG_ZERO, width),
        )
        assertEquals(
            minSigned,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIV, minSigned, minusOne, width),
        )
        assertEquals(
            minusOne,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SREM, negSeven, three, width),
        )
        assertEquals(
            bigIntOf(2L),
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SMOD, negSeven, three, width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UMULO, minSigned, bigIntOf(2L), width),
        )
        assertEquals(
            BIG_ZERO,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UMULO, three, bigIntOf(5L), width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SMULO, minSigned, minusOne, width),
        )
    }

    @Test
    fun `lazy bitvector multiplication refutes impossible parity and solves constrained small factors`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(32)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val prod = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(x), s.bvLiterals(y)))

            s.push(1)
            val even = s.not(s.bvBits(x)[0])
            s.assertFormula(even)
            s.assertFormula(s.eq(prod, s.bvConst("0".repeat(29) + "111")))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("0".repeat(29) + "101")))
            s.assertFormula(s.eq(prod, s.bvConst("0".repeat(28) + "1111")))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0".repeat(30) + "11", sat.model.bitVectorValue(y))
            s.pop(1)
        }
    }

    @Test
    fun `interrupted lazy blast resumes cleanly and solves on follow-up query`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(32)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val prod = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(x), s.bvLiterals(y)))

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("0".repeat(29) + "101")))
            s.assertFormula(s.eq(prod, s.bvConst("0".repeat(21) + "10100000101")))

            var polls = 0
            val interrupted = s.checkSat(queryCancellation = ExecutionControl(Cancellation { ++polls > 1_000 }))
            assertIs<SmtTermCheckResult.Unknown>(interrupted)

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("0".repeat(23) + "100000001", sat.model.bitVectorValue(y))
            s.pop(1)
        }
    }

    @Test
    fun `lazy shifts bitwise comparisons and word ite match exact semantics and refute mismatches`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(8)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val cond = s.declareConst("c", SmtTermSort.Bool)

            val shl = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.SHL, s.bvLiterals(x), s.bvLiterals(y)))
            val lshr = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.LSHR, s.bvLiterals(x), s.bvLiterals(y)))
            val ashr = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.ASHR, s.bvLiterals(x), s.bvLiterals(y)))
            val add = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.ADD, s.bvLiterals(x), s.bvLiterals(y)))
            val sub = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.SUB, s.bvLiterals(x), s.bvLiterals(y)))
            val neg = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.NEG, s.bvLiterals(x)))
            val andTerm = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.AND, s.bvLiterals(x), s.bvLiterals(y)))
            val orTerm = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.OR, s.bvLiterals(x), s.bvLiterals(y)))
            val xorTerm = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.XOR, s.bvLiterals(x), s.bvLiterals(y)))
            val iteTerm = s.bvFromLiterals(
                s.registerLazyBvOp(LazyBvOpKind.ITE, s.bvLiterals(x), s.bvLiterals(y), s.boolLiteralOf(cond)),
            )
            val ult = s.boolTermOf(s.registerLazyBvOp(LazyBvOpKind.ULT, s.bvLiterals(y), s.bvLiterals(x))[0])
            val slt = s.boolTermOf(s.registerLazyBvOp(LazyBvOpKind.SLT, s.bvLiterals(x), s.bvLiterals(y))[0])
            val redor = s.boolTermOf(s.registerLazyBvOp(LazyBvOpKind.REDOR, s.bvLiterals(x))[0])
            val redand = s.boolTermOf(s.registerLazyBvOp(LazyBvOpKind.REDAND, s.bvLiterals(x))[0])

            s.assertRootBitVectorEqual(x, s.bvConst("10110100"))
            s.assertRootBitVectorEqual(y, s.bvConst("00000010"))
            s.assertFormula(cond)
            s.assertFormula(ult)
            s.assertFormula(slt)
            s.assertFormula(redor)
            s.assertFormula(s.not(redand))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals("11010000", sat.model.bitVectorValue(shl))
            assertEquals("00101101", sat.model.bitVectorValue(lshr))
            assertEquals("11101101", sat.model.bitVectorValue(ashr))
            assertEquals("10110110", sat.model.bitVectorValue(add))
            assertEquals("10110010", sat.model.bitVectorValue(sub))
            assertEquals("01001100", sat.model.bitVectorValue(neg))
            assertEquals("00000000", sat.model.bitVectorValue(andTerm))
            assertEquals("10110110", sat.model.bitVectorValue(orTerm))
            assertEquals("10110110", sat.model.bitVectorValue(xorTerm))
            assertEquals("10110100", sat.model.bitVectorValue(iteTerm))

            s.push(1)
            s.assertFormula(s.distinct(listOf(ashr, s.bvConst("11101101"))))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)
        }
    }

    @Test
    fun `lazy overflow predicates and oversized shifts evaluate exact SMT-LIB edge cases`() {
        val width = 8
        val minSigned = bigIntOf(128L)
        val minusOne = bigIntOf(255L)
        val ten = bigIntOf(10L)

        assertEquals(BIG_ZERO, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SHL, minSigned, ten, width))
        assertEquals(BIG_ZERO, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.LSHR, minSigned, ten, width))
        assertEquals(minusOne, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.ASHR, minSigned, ten, width))
        assertEquals(BIG_ZERO, IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.ASHR, ten, ten, width))
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.NEGO, minSigned, BIG_ZERO, width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.UADDO, minusOne, BIG_ONE, width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SADDO, minSigned, minSigned, width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SSUBO, minSigned, BIG_ONE, width),
        )
        assertEquals(
            BIG_ONE,
            IncrementalBitVectorOpComponent.evaluateExact(LazyBvOpKind.SDIVO, minSigned, minusOne, width),
        )
    }

    @Test
    fun `multi violation leaf checks should bound lazy blast funding per check and keep exact semantics`() {
        SmtTermSession().use { s ->
            val wide = SmtTermSort.BitVector(64)
            val a = s.declareConst("a", wide)
            val factors = List(12) { s.declareConst("b$it", wide) }
            val products = factors.map { b ->
                s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.MUL, s.bvLiterals(a), s.bvLiterals(b)))
            }
            // Constrain in a pushed scope so root literals stay non-constant and each 64-bit MUL keeps its full
            // estimated circuit size while `a in 0..7` and `b_k = 1` force 8 leaf conflicts with bit 3 always zero.
            s.push()
            for (i in 3 until 64) s.assertFormula(s.not(s.bvBits(a)[i]))
            for (b in factors) {
                s.assertFormula(s.bvBits(b)[0])
                for (i in 1 until 64) s.assertFormula(s.not(s.bvBits(b)[i]))
            }
            for (prod in products) s.assertFormula(s.bvBits(prod)[3])
            val before = s.permanentClauseCount

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            assertTrue(s.permanentClauseCount - before < SmtTuning.LAZY_BV_BLAST_CLAUSES_PER_CONFLICT)
            s.pop()
        }
    }

    @Test
    fun `cancelling on the final blast gate stops before remapping clauses and resumes cleanly`() {
        val width = 2_048
        val sourceBooleanCount = 1 + 3 * width
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        var allocatedGates = 0
        var cancelled = false
        lateinit var session: SearchSession
        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = { if (++allocatedGates == width) cancelled = true },
        )
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val result = component.registerOp(LazyBvOpKind.AND, lhs, rhs) { (nextVar++) shl 1 }
        session = SearchSession(
            listOf(component),
            cancellation = ExecutionControl(Cancellation { cancelled }),
            atoms = SearchAtomRegistry(sourceBooleanCount),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(rhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(result[0] xor 1)))
        repeat(SmtTuning.LAZY_BV_BLAST_THRESHOLD - 1) {
            assertIs<ComponentCheck.Infeasible>(component.check(session))
        }

        val interrupted = component.check(session)

        assertIs<ComponentCheck.Indeterminate>(interrupted)
        assertEquals(width, allocatedGates)
        assertEquals(0L, component.blastedClauseCount)
        assertEquals(0, session.learnedClauseCount)
        assertTrue(component.hasPendingClauses())

        cancelled = false
        assertIs<ComponentResult.Conflict>(component.flushPendingClauses(session))
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(component.flushPendingClauses(session))
        assertEquals(width, allocatedGates)
        assertTrue(component.blastedClauseCount > 0L)
        assertEquals(session.learnedClauseCount.toLong(), component.blastedClauseCount)
        assertFalse(component.hasPendingClauses())
    }

    @Test
    fun `cancelling mid remap checkpoints the batch and resumes without duplicating clauses`() {
        val width = 2_048
        val sourceBooleanCount = 1 + 3 * width
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        var allocatedGates = 0
        var workLimit = 1L
        var remapWork = 0L
        lateinit var session: SearchSession
        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = { allocatedGates++ },
        )
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val result = component.registerOp(LazyBvOpKind.AND, lhs, rhs) { (nextVar++) shl 1 }
        session = SearchSession(
            listOf(component),
            cancellation = ExecutionControl(
                Cancellation { remapWork >= workLimit },
                WorkMeter { units -> if (allocatedGates == width) remapWork += units },
            ),
            atoms = SearchAtomRegistry(sourceBooleanCount),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(rhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(result[0] xor 1)))
        repeat(SmtTuning.LAZY_BV_BLAST_THRESHOLD - 1) {
            assertIs<ComponentCheck.Infeasible>(component.check(session))
        }

        val interrupted = component.check(session)
        val queuedBeforeResume = component.blastedClauseCount

        assertIs<ComponentCheck.Indeterminate>(interrupted)
        assertEquals(width, allocatedGates)
        assertTrue(remapWork > 0L)
        assertTrue(queuedBeforeResume > 0L)
        assertEquals(0, session.learnedClauseCount)
        assertTrue(component.hasPendingClauses())

        workLimit = Long.MAX_VALUE
        assertIs<ComponentResult.Conflict>(component.flushPendingClauses(session))
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(component.flushPendingClauses(session))
        assertEquals(width, allocatedGates)
        assertTrue(queuedBeforeResume < component.blastedClauseCount)
        assertEquals(session.learnedClauseCount.toLong(), component.blastedClauseCount)
        assertFalse(component.hasPendingClauses())
    }

    @Test
    fun `cancelling atom exhaustion rollback resumes and fixes every allocated gate to false`() {
        val width = 2_048
        val atomLimit = 512
        val sourceBooleanCount = 1 + 3 * width
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        var allocatedGates = 0
        var workLimit = 1L
        var rollbackWork = 0L
        lateinit var session: SearchSession
        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = { allocatedGates++ },
        )
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val result = component.registerOp(LazyBvOpKind.AND, lhs, rhs) { (nextVar++) shl 1 }
        session = SearchSession(
            listOf(component),
            cancellation = ExecutionControl(
                Cancellation { rollbackWork >= workLimit },
                WorkMeter { units -> if (allocatedGates == atomLimit) rollbackWork += units },
            ),
            atoms = SearchAtomRegistry(sourceBooleanCount, maxAtoms = atomLimit),
        )
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(rhs[0])))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(result[0] xor 1)))
        repeat(SmtTuning.LAZY_BV_BLAST_THRESHOLD - 1) {
            assertIs<ComponentCheck.Infeasible>(component.check(session))
        }

        val firstInterrupt = component.check(session)
        val firstSliceWork = rollbackWork

        assertIs<ComponentCheck.Indeterminate>(firstInterrupt)
        assertEquals(atomLimit, allocatedGates)
        assertTrue(firstSliceWork > 0L)
        assertEquals(0L, component.blastedClauseCount)
        assertEquals(0, session.learnedClauseCount)
        assertTrue(component.hasPendingClauses())

        workLimit = firstSliceWork + 1L
        assertIs<ComponentResult.Indeterminate>(component.flushPendingClauses(session))
        assertTrue(rollbackWork > firstSliceWork)
        assertEquals(0, session.learnedClauseCount)
        assertTrue(component.hasPendingClauses())

        workLimit = Long.MAX_VALUE
        session.popTo(0)
        assertIs<ComponentResult.Consistent>(component.flushPendingClauses(session))
        for (i in 0 until atomLimit) {
            assertEquals(false, session.boolValue(sourceBooleanCount + i))
        }
        assertFalse(component.hasPendingClauses())
    }

    @Test
    fun `a rejected lazy leaf with assigned operands refutes without querying unrelated Booleans`() {
        val width = 4
        val sourceBooleanCount = 1_024
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        val queried = IntArrayList()
        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = {},
            unassignedBoolValue = { variable ->
                queried.add(variable)
                false
            },
        )
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 2 * width
        val result = component.registerOp(LazyBvOpKind.ADD, lhs, rhs) { (nextVar++) shl 1 }
        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(sourceBooleanCount))
        assertIs<ComponentResult.Consistent>(session.initialize())
        for (i in 0 until width) {
            val lhsLit = if (i == 0) lhs[i] else lhs[i] xor 1
            val rhsLit = if (i == 0) rhs[i] else rhs[i] xor 1
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lhsLit)))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(rhsLit)))
        }
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(result[0])))

        assertIs<ComponentCheck.Infeasible>(component.check(session))
        assertEquals(0, queried.size)
        for (lit in result) {
            assertEquals(-1, component.completedBoolValue(session, lit ushr 1))
        }
    }

    @Test
    fun `a rejected chained lazy leaf clears its filled free bits`() {
        val width = 4
        val sourceBooleanCount = 1_024
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        val one = IntArray(width) { (1 + 2 * width + it) shl 1 }
        val queried = IntArrayList()
        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = {},
            unassignedBoolValue = { variable ->
                queried.add(variable)
                false
            },
        )
        component.configure(trueLiteral = 0)
        var nextVar = 1 + 3 * width
        val xorResult = component.registerOp(LazyBvOpKind.XOR, lhs, rhs) { (nextVar++) shl 1 }
        val sumResult = component.registerOp(LazyBvOpKind.ADD, xorResult, one) { (nextVar++) shl 1 }
        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(sourceBooleanCount))
        assertIs<ComponentResult.Consistent>(session.initialize())
        for (i in 0 until width) {
            val lhsLit = if (i == 0 || i == 2) lhs[i] else lhs[i] xor 1
            val rhsLit = rhs[i] xor 1
            val oneLit = if (i == 0) one[i] else one[i] xor 1
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(lhsLit)))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(rhsLit)))
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(oneLit)))
        }
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(sumResult[0])))

        assertIs<ComponentCheck.Feasible>(component.check(session))

        assertEquals(0, queried.size)
        assertEquals(false, session.boolValue(xorResult[0] ushr 1))
        for (lit in xorResult) {
            assertEquals(-1, component.completedBoolValue(session, lit ushr 1))
        }
    }

    @Test
    fun `accepted models keep independent bitvector assignments across later checks`() {
        SmtTermSession().use { s ->
            val sort = SmtTermSort.BitVector(8)
            val x = s.declareConst("x", sort)
            val y = s.declareConst("y", sort)
            val sumBits = s.registerLazyBvOp(LazyBvOpKind.ADD, s.bvLiterals(x), s.bvLiterals(y))
            val sum = s.bvFromLiterals(sumBits)
            val neg = s.bvFromLiterals(s.registerLazyBvOp(LazyBvOpKind.NEG, sumBits))

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("00000011")))
            s.assertFormula(s.eq(y, s.bvConst("00000101")))
            val first = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            s.pop(1)

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("00000001")))
            s.assertFormula(s.eq(y, s.bvConst("00000001")))
            s.assertFormula(s.bvBits(sum)[0])
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)

            s.push(1)
            s.assertFormula(s.eq(x, s.bvConst("00001010")))
            s.assertFormula(s.eq(y, s.bvConst("00000100")))
            val second = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            s.pop(1)

            assertEquals("00001000", first.model.bitVectorValue(sum))
            assertEquals("11111000", first.model.bitVectorValue(neg))
            assertEquals("00001110", second.model.bitVectorValue(sum))
            assertEquals("11110010", second.model.bitVectorValue(neg))
        }
    }

    @Test
    fun `a lazy word ite reads an unassigned linear comparison consistently into the accepted model`() {
        SmtTermSession().use { s ->
            val a = s.declareConst("a", SmtTermSort.Int)
            val b = s.declareConst("b", SmtTermSort.Int)
            s.assertFormula(s.eq(a, s.intConst(1L)))
            s.assertFormula(s.eq(b, s.intConst(5L)))
            val cond = s.lt(a, b)
            val high = s.bvLiterals(s.bvConst("10101010"))
            val low = s.bvLiterals(s.bvConst("01010101"))
            val chosen = s.bvFromLiterals(
                s.registerLazyBvOp(LazyBvOpKind.ITE, high, low, s.boolLiteralOf(cond)),
            )

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertEquals(true, sat.model.boolValue(cond))
            assertEquals("10101010", sat.model.bitVectorValue(chosen))
        }
    }

    @Test
    fun `sparse gapped and reversed result variable ids preserve bit order across chained lazy leaves`() {
        val width = 4
        val lhs = IntArray(width) { (1 + it) shl 1 }
        val rhs = IntArray(width) { (1 + width + it) shl 1 }
        val one = IntArray(width) { (1 + 2 * width + it) shl 1 }
        val component = IncrementalBitVectorOpComponent(onBoolAllocated = {})
        component.configure(trueLiteral = 0)

        // Reverse and gap result variables for the first op, then feed a permuted slice into the second op
        // so leaf evaluation exercises bit-level producerEntry/bitOf lookups rather than whole-word matching.
        val xorVars = intArrayOf(510, 405, 220, 100)
        var xorCursor = 0
        val xorResult = component.registerOp(LazyBvOpKind.XOR, lhs, rhs) { xorVars[xorCursor++] shl 1 }
        val permuted = intArrayOf(xorResult[1], xorResult[0], xorResult[3], xorResult[2])
        val sumVars = intArrayOf(900, 600, 902, 750)
        var sumCursor = 0
        val sumResult = component.registerOp(LazyBvOpKind.ADD, permuted, one) { sumVars[sumCursor++] shl 1 }

        val session = SearchSession(listOf(component), atoms = SearchAtomRegistry(1_024))
        assertIs<ComponentResult.Consistent>(session.initialize())
        // lhs = 0b0101 (5), rhs = 0b0011 (3) -> xor = 0b0110 (6) -> permuted = 0b1001 (9) -> sum = 0b1010 (10).
        val lhsBits = booleanArrayOf(true, false, true, false)
        val rhsBits = booleanArrayOf(true, true, false, false)
        val oneBits = booleanArrayOf(true, false, false, false)
        for (i in 0 until width) {
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (lhsBits[i]) lhs[i] else lhs[i] xor 1)),
            )
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (rhsBits[i]) rhs[i] else rhs[i] xor 1)),
            )
            assertIs<ComponentResult.Consistent>(
                session.push(SearchDecision.Bool(if (oneBits[i]) one[i] else one[i] xor 1)),
            )
        }
        // Assign only bit 3 of sumResult to its expected value (1) so xorResult stays unassigned and lazy-evaluated.
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(sumResult[3])))
        assertIs<ComponentCheck.Feasible>(component.check(session))

        val expectedXor = intArrayOf(0, 1, 1, 0)
        val expectedSum = intArrayOf(0, 1, 0, 1)
        for (i in 0 until width) {
            assertEquals(expectedXor[i], component.completedBoolValue(session, xorVars[i]))
            assertEquals(expectedSum[i], component.completedBoolValue(session, sumVars[i]))
        }
        // Gap variables between allocated result bits must have no producer.
        assertEquals(-1, component.completedBoolValue(session, 101))
        assertEquals(-1, component.completedBoolValue(session, 404))
        assertEquals(-1, component.completedBoolValue(session, 901))

        val snapshot = BooleanArray(1_024)
        component.applyCompletedValues(session, snapshot)
        for (i in 0 until width) {
            assertEquals(expectedXor[i] == 1, snapshot[xorVars[i]])
        }
        // Bit 3 of sumResult was assigned on the trail, so applyCompletedValues overlays only unassigned bits.
        assertEquals(false, snapshot[sumVars[0]])
        assertEquals(true, snapshot[sumVars[1]])
        assertEquals(false, snapshot[sumVars[2]])
        assertEquals(false, snapshot[sumVars[3]])
    }
}
