package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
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
        val baseline = BlastHarness(width = width, isCancelled = { false })
        baseline.primeToBlastThreshold()
        assertIs<ComponentCheck.Feasible>(baseline.component.check(baseline.context))
        val baselineClauses = baseline.addedLemmas.map { it.toList() }
        assertTrue(baselineClauses.isNotEmpty())

        var cancelled = false
        val harness = BlastHarness(
            width = width,
            onGateAllocated = { count -> if (count == baseline.allocatedGates) cancelled = true },
            isCancelled = { cancelled },
        )
        harness.primeToBlastThreshold()

        val interrupted = harness.component.check(harness.context)

        assertIs<ComponentCheck.Indeterminate>(interrupted)
        assertEquals(baseline.allocatedGates, harness.allocatedGates)
        assertEquals(0L, harness.component.blastedClauseCount)
        assertEquals(0, harness.addedLemmas.size)
        assertTrue(harness.component.hasPendingClauses())

        cancelled = false
        val flushed = harness.component.flushPendingClauses(harness.context)

        assertIs<ComponentResult.Consistent>(flushed)
        assertEquals(baseline.allocatedGates, harness.allocatedGates)
        assertEquals(baselineClauses, harness.addedLemmas.map { it.toList() })
        assertEquals(baseline.component.blastedClauseCount, harness.component.blastedClauseCount)
        assertTrue(harness.addedLemmas.all { clause -> clause.all { it >= 0 } })
        assertFalse(harness.component.hasPendingClauses())
    }

    @Test
    fun `cancelling mid remap checkpoints the batch and resumes without duplicating clauses`() {
        val width = 2_048
        val baseline = BlastHarness(width = width, isCancelled = { false })
        baseline.primeToBlastThreshold()
        assertIs<ComponentCheck.Feasible>(baseline.component.check(baseline.context))
        val baselineClauses = baseline.addedLemmas.map { it.toList() }
        assertTrue(baselineClauses.isNotEmpty())

        var cancelDuringRemap = true
        var allGatesAllocated = false
        var remapWork = 0L
        val harness = BlastHarness(
            width = width,
            onGateAllocated = { count -> if (count == baseline.allocatedGates) allGatesAllocated = true },
            isCancelled = { cancelDuringRemap && remapWork > 0L },
            onWorkCharged = { units -> if (allGatesAllocated) remapWork += units },
        )
        harness.primeToBlastThreshold()

        val interrupted = harness.component.check(harness.context)

        assertIs<ComponentCheck.Indeterminate>(interrupted)
        assertEquals(baseline.allocatedGates, harness.allocatedGates)
        assertTrue(remapWork > 0L)
        assertTrue(harness.component.blastedClauseCount in 1L until baseline.component.blastedClauseCount)
        assertEquals(0, harness.addedLemmas.size)
        assertTrue(harness.component.hasPendingClauses())

        cancelDuringRemap = false
        val flushed = harness.component.flushPendingClauses(harness.context)

        assertIs<ComponentResult.Consistent>(flushed)
        assertEquals(baseline.allocatedGates, harness.allocatedGates)
        assertEquals(baselineClauses, harness.addedLemmas.map { it.toList() })
        assertEquals(baseline.component.blastedClauseCount, harness.component.blastedClauseCount)
        assertTrue(harness.addedLemmas.all { clause -> clause.all { it >= 0 } })
        assertFalse(harness.component.hasPendingClauses())
    }

    @Test
    fun `cancelling atom exhaustion rollback resumes without duplicating fixup clauses`() {
        val width = 2_048
        val atomLimit = 512
        var baselineExhausted = false
        var baselineRollbackWork = 0L
        val baseline = BlastHarness(
            width = width,
            maxAtoms = atomLimit,
            onGateAllocated = { count -> if (count == atomLimit) baselineExhausted = true },
            isCancelled = { false },
            onWorkCharged = { units -> if (baselineExhausted) baselineRollbackWork += units },
        )
        baseline.primeToBlastThreshold()
        assertIs<ComponentCheck.Infeasible>(baseline.component.check(baseline.context))
        assertIs<ComponentResult.Consistent>(baseline.component.flushPendingClauses(baseline.context))
        val baselineFixups = baseline.addedLemmas.map { it.toList() }
        assertTrue(baselineFixups.isNotEmpty())
        assertTrue(baselineRollbackWork > 0L)

        var cancelDuringRollback = true
        var atomsExhausted = false
        var rollbackWork = 0L
        val harness = BlastHarness(
            width = width,
            maxAtoms = atomLimit,
            onGateAllocated = { count -> if (count == atomLimit) atomsExhausted = true },
            isCancelled = { cancelDuringRollback && rollbackWork > 0L },
            onWorkCharged = { units -> if (atomsExhausted) rollbackWork += units },
        )
        harness.primeToBlastThreshold()

        val interrupted = harness.component.check(harness.context)

        assertIs<ComponentCheck.Indeterminate>(interrupted)
        assertEquals(baseline.allocatedGates, harness.allocatedGates)
        assertTrue(rollbackWork in 1L until baselineRollbackWork)
        assertEquals(0L, harness.component.blastedClauseCount)
        assertEquals(0, harness.addedLemmas.size)
        assertTrue(harness.component.hasPendingClauses())

        cancelDuringRollback = false
        val flushed = harness.component.flushPendingClauses(harness.context)

        assertIs<ComponentResult.Consistent>(flushed)
        assertEquals(baselineFixups, harness.addedLemmas.map { it.toList() })
        assertTrue(harness.addedLemmas.all { it.size == 1 && (it[0] and 1) == 1 })
        assertFalse(harness.component.hasPendingClauses())
    }

    private class BlastHarness(
        width: Int,
        maxAtoms: Int = Int.MAX_VALUE / 2,
        onGateAllocated: (Int) -> Unit = {},
        isCancelled: () -> Boolean,
        onWorkCharged: (Long) -> Unit = {},
    ) {
        val addedLemmas = ArrayList<IntArray>()
        var allocatedGates = 0
            private set

        private val sourceBooleanCount = 1 + 3 * width
        private val values = BooleanArray(sourceBooleanCount) { it <= 2 * width }

        val component = IncrementalBitVectorOpComponent(
            onBoolAllocated = {
                allocatedGates++
                onGateAllocated(allocatedGates)
            },
            completeBooleans = { values.copyOf() },
        ).apply {
            configure(trueLiteral = 0)
            val lhs = IntArray(width) { (1 + it) shl 1 }
            val rhs = IntArray(width) { (1 + width + it) shl 1 }
            var nextResultVar = 1 + 2 * width
            registerOp(LazyBvOpKind.AND, lhs, rhs) { (nextResultVar++) shl 1 }
        }

        private val session = SearchSession(
            components = emptyList(),
            cancellation = ExecutionControl(Cancellation { isCancelled() }, WorkMeter { onWorkCharged(it) }),
            atoms = SearchAtomRegistry(sourceBooleanCount, maxAtoms),
        )

        val context: SearchContext = object : SearchContext by session {
            override val decisionLevel: Int get() = 1

            override fun boolValue(variable: Int): Boolean? = if (variable < values.size) values[variable] else null

            override fun addLemma(lemma: SearchExplanation): ComponentResult {
                if (cancelled()) return ComponentResult.Indeterminate
                addedLemmas.add(lemma.literals.copyOf())
                return ComponentResult.Consistent
            }
        }

        fun primeToBlastThreshold() {
            repeat(SmtTuning.LAZY_BV_BLAST_THRESHOLD - 1) {
                assertIs<ComponentCheck.Infeasible>(component.check(context))
            }
        }
    }
}
