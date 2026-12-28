package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ParityGateFoldingTest {

    private fun xorClauses(vararg variables: Int, rhs: Int): List<Clause> =
        (0 until (1 shl variables.size)).filter { (it.countOneBits() and 1) != rhs }.map { bits ->
            Clause(IntArray(variables.size) { Lit.make(variables[it], ((bits ushr it) and 1) == 0) })
        }

    private fun camouflagedRow(v0: Int, v1: Int, g0: Int, g1: Int): List<Clause> = listOf(
        Clause(intArrayOf(Lit.make(v0, true), Lit.make(v1, true), Lit.make(g0, false), Lit.make(g1, false))),
        Clause(intArrayOf(Lit.make(v0, false), Lit.make(v1, false), Lit.make(g0, false), Lit.make(g1, false))),
        Clause(intArrayOf(Lit.make(v0, true), Lit.make(v1, false), Lit.make(g0, true), Lit.make(g1, true))),
        Clause(intArrayOf(Lit.make(v0, true), Lit.make(v1, false), Lit.make(g0, true), Lit.make(g1, false))),
        Clause(intArrayOf(Lit.make(v0, true), Lit.make(v1, false), Lit.make(g0, false), Lit.make(g1, true))),
        Clause(intArrayOf(Lit.make(v0, false), Lit.make(v1, true), Lit.make(g0, true), Lit.make(g1, true))),
        Clause(intArrayOf(Lit.make(v0, false), Lit.make(v1, true), Lit.make(g0, true), Lit.make(g1, false))),
        Clause(intArrayOf(Lit.make(v0, false), Lit.make(v1, true), Lit.make(g0, false), Lit.make(g1, true))),
    )

    private fun parityProblem(numBoolVars: Int, vararg groups: List<Clause>): BakedProblem =
        Problem(numBoolVars, 0, emptyArray(), groups.flatMap { it }).bake()

    private fun assertWitness(problem: Problem, result: SolveResult): SolveResult.Sat {
        val sat = assertIs<SolveResult.Sat>(result)
        assertTrue(problem.factors.all { factor ->
            (factor as Clause).literals.any { Lit.evaluate(it, sat.assignment.boolValue(Lit.variable(it))) }
        })
        return sat
    }

    @Test
    fun `equal length partial covers with shorter nonmatching entry should prove root unsat within work budget`() {
        // Distractor pair (0, 1) has 400 equal-length partial covers (remLen 3) and 1 nonmatching shorter entry
        // (remLen 1) supplying the remaining positive bits, followed by a contradictory camouflaged XOR on (g0, g1).
        val partialCount = 500
        val distractor = ArrayList<Clause>(partialCount + 3)
        distractor.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true))))
        distractor.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true))))
        distractor.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(3, true), Lit.make(4, true))))
        val firstTripletVar = 5
        for (i in 0 until partialCount) {
            val base = firstTripletVar + i
            distractor.add(
                Clause(
                    intArrayOf(
                        Lit.make(0, true),
                        Lit.make(1, true),
                        Lit.make(base, true),
                        Lit.make(base + 1, true),
                        Lit.make(base + 2, true),
                    ),
                ),
            )
        }
        val xorBase = firstTripletVar + partialCount + 2
        val problem = parityProblem(
            xorBase + 6,
            distractor,
            camouflagedRow(xorBase, xorBase + 1, xorBase + 2, xorBase + 3),
            camouflagedRow(xorBase + 4, xorBase + 5, xorBase + 2, xorBase + 3),
            xorClauses(xorBase, xorBase + 1, xorBase + 4, xorBase + 5, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 20_000L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `many shorter nonmatching entries should prove root unsat via subset probing within work budget`() {
        // Distractor pair (0, 1) has 350 shorter nonmatching entries (remLen 1) and 350 partial covers (remLen 3)
        // so bucketSize(1) >> C(3, 1), exercising direct subset hash probing instead of bucket scanning.
        val count = 400
        val distractor = ArrayList<Clause>(count * 3 + 1)
        val shortBase = 2
        val negBase = shortBase + count
        val longBase = negBase + 2
        distractor.add(
            Clause(
                intArrayOf(
                    Lit.make(0, false),
                    Lit.make(1, false),
                    Lit.make(negBase, true),
                    Lit.make(negBase + 1, true),
                ),
            ),
        )
        for (i in 0 until count) {
            val s = shortBase + i
            distractor.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(s, true))))
            distractor.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(s, true))))
            val b = longBase + i
            distractor.add(
                Clause(
                    intArrayOf(
                        Lit.make(0, true),
                        Lit.make(1, true),
                        Lit.make(b, true),
                        Lit.make(b + 1, true),
                        Lit.make(b + 2, true),
                    ),
                ),
            )
        }
        val xorBase = longBase + count + 2
        val problem = parityProblem(
            xorBase + 6,
            distractor,
            camouflagedRow(xorBase, xorBase + 1, xorBase + 2, xorBase + 3),
            camouflagedRow(xorBase + 4, xorBase + 5, xorBase + 2, xorBase + 3),
            xorClauses(xorBase, xorBase + 1, xorBase + 4, xorBase + 5, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 40_000L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `empty remainder weakening should recover partially covered gate clauses at root`() {
        // Binary clause (2 | 3) provides the empty remainder bit 0x1, completing positive covers for
        // 0^1^(2&3)==0 and 4^5^(2&3)==0 even when (+2|+3) clauses are omitted from both rows.
        val binary = listOf(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))))
        val row01 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, false), Lit.make(3, true))),
        )
        val row45 = listOf(
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, false), Lit.make(2, false), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, true), Lit.make(3, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true), Lit.make(2, false), Lit.make(3, true))),
        )
        val problem = parityProblem(6, binary, row01, row45, xorClauses(0, 1, 4, 5, rhs = 1))

        val unsat = assertIs<SolveResult.Unsat>(
            BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = true)),
        )
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `subset probing with dense shorter buckets should recover matching subset weakening at root`() {
        // g1=(1&2), g2=(3&4): partially subsumed 0^g1^g2==0 needs length-2 subset weakening to recover the
        // length-3 remainder {~0, ~3, 4} while 12 unrelated length-2 remainders force the hash-probe path.
        val partialRhs0 = listOf(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true),
                Lit.make(3, false), Lit.make(4, true))),
        )
        val subsumedRhs1 = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false),
                Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(4, true))),
        )
        val extraShort = ArrayList<Clause>(24)
        for (i in 0 until 12) {
            val u = 5 + i * 2
            val v = u + 1
            extraShort.add(Clause(intArrayOf(Lit.make(1, true), Lit.make(u, true), Lit.make(v, true))))
            extraShort.add(Clause(intArrayOf(Lit.make(3, true), Lit.make(u, true), Lit.make(v, true))))
        }
        val problem = parityProblem(29, partialRhs0, subsumedRhs1, extraShort)

        val unsat = assertIs<SolveResult.Unsat>(
            BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = true)),
        )
        assertEquals(0L, unsat.stats.search.nodes.sum.toLong())
    }

    @Test
    fun `satisfiable partial cover with nonmatching shorter entries should find valid witness`() {
        val clauses = ArrayList<Clause>()
        clauses.addAll(camouflagedRow(0, 1, 2, 3))
        clauses.add(Clause(intArrayOf(Lit.make(2, true), Lit.make(3, false), Lit.make(4, true))))
        clauses.add(Clause(intArrayOf(Lit.make(2, false), Lit.make(3, true), Lit.make(4, true))))
        for (i in 0 until 20) {
            val b = 5 + i
            clauses.add(
                Clause(
                    intArrayOf(
                        Lit.make(2, true),
                        Lit.make(3, true),
                        Lit.make(b, true),
                        Lit.make(b + 1, true),
                        Lit.make(b + 2, true),
                    ),
                ),
            )
        }
        val problem = parityProblem(27, clauses)

        for (native in listOf(true, false)) {
            assertWitness(problem, BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = native)))
        }
    }

    @Test
    fun `tight root work budget during subset weakening should stop without false unsat`() {
        // Build the clause buffer directly so the tight folder budget reaches weakenFromSubsetProbes
        // (1,101 clauses spend ~3,452 units before polarity selection and ~1,000 units inside subset probing).
        val shortCount = 50
        val longCount = 1_000
        val shortBase = 2
        val negBase = shortBase + shortCount
        val longBase = negBase + 2
        val numVars = longBase + longCount + 3
        val clauses = ArrayList<Clause>(shortCount * 2 + longCount + 1)
        clauses.add(
            Clause(
                intArrayOf(
                    Lit.make(0, false),
                    Lit.make(1, false),
                    Lit.make(negBase, true),
                    Lit.make(negBase + 1, true),
                ),
            ),
        )
        for (i in 0 until shortCount) {
            val s = shortBase + i
            clauses.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(s, true))))
            clauses.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(s, true))))
        }
        for (i in 0 until longCount) {
            val b = longBase + i
            clauses.add(
                Clause(
                    intArrayOf(
                        Lit.make(0, true),
                        Lit.make(1, true),
                        Lit.make(b, true),
                        Lit.make(b + 1, true),
                        Lit.make(b + 2, true),
                        Lit.make(b + 3, true),
                    ),
                ),
            )
        }
        val problem = parityProblem(numVars, clauses)
        val session = PropagationSession(problem, nativeSat = true)
        val params = BacktrackParams(randomSeed = 0L)
        val fillBudget = InprocessingBudget(session, params, null, InprocessingKind.Parity, Long.MAX_VALUE)
        val buffer = ParityClauseBuffer()
        val scratch = IntArray(BacktrackTuning.DEFAULT.parityMaxClauseWidth)
        for (clause in clauses) {
            assertTrue(buffer.addSortedGlobalClause(clause.literals, clause.literals.size, scratch, fillBudget))
        }
        val folder = ParityGateFolder(buffer, BacktrackTuning.DEFAULT, BacktrackTuning.DEFAULT.parityMaxBytes)
        val tightBudget = InprocessingBudget(session, params, null, InprocessingKind.Parity, 4_000L)
        val foldedTable = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, 1 shl 29)
        val rowsBuilder = ExtractedRowsBuilder(numVars)
        val directPins = IntArrayList()
        val zeroGates = IntArrayList()

        val completed = folder.foldPriority(foldedTable, null, rowsBuilder, directPins, zeroGates, tightBudget)

        assertFalse(completed)
        assertTrue(tightBudget.stopped())
        assertFalse(session.isUnsatAtRoot)
    }

    private fun unionRequiredRhs0(z: Int, a: Int, b: Int, c: Int, d: Int): List<Clause> = listOf(
        // z ^ (a & b) ^ (c & d) == 0 where (~z | a | c) and (~z | b | d) require gate-union emission on (a, b)
        // to recover (~z | +g1 | c | d) and complete (+g1 | +g2 | ~z).
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, false), Lit.make(b, false),
            Lit.make(c, false), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(a, false), Lit.make(b, false), Lit.make(c, true))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(a, false), Lit.make(b, false), Lit.make(d, true))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(a, true), Lit.make(c, false), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(b, true), Lit.make(c, false), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, true), Lit.make(c, true), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(b, true), Lit.make(c, true), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, true), Lit.make(c, false), Lit.make(d, true))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(b, true), Lit.make(c, false), Lit.make(d, true))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, true), Lit.make(c, true))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(b, true), Lit.make(d, true))),
    )

    private fun subsumedTwoGateRhs1(z: Int, a: Int, b: Int, c: Int, d: Int): List<Clause> = listOf(
        Clause(intArrayOf(Lit.make(z, true), Lit.make(a, false), Lit.make(b, false),
            Lit.make(c, false), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, false), Lit.make(b, false), Lit.make(c, true))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, false), Lit.make(b, false), Lit.make(d, true))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(a, true), Lit.make(c, false), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, false), Lit.make(b, true), Lit.make(c, false), Lit.make(d, false))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(a, true), Lit.make(c, true))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(a, true), Lit.make(d, true))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(b, true), Lit.make(c, true))),
        Clause(intArrayOf(Lit.make(z, true), Lit.make(b, true), Lit.make(d, true))),
    )

    private fun baselineCompatiblePairs(
        masks: ByteArray,
        entryCount: Int,
        polarity: Int,
        posEmitted: BooleanArray,
    ): List<Long> {
        val posBits = 0xF xor (1 shl polarity)
        val partial = ArrayList<Int>()
        for (id in 0 until entryCount) {
            if (posEmitted[id]) continue
            val m = masks[id].toInt() and posBits
            if (m != 0 && m != posBits) partial.add(id)
        }
        val expected = ArrayList<Long>()
        for (a in 0 until partial.size) {
            val i = partial[a]
            val m1 = masks[i].toInt() and posBits
            for (b in a + 1 until partial.size) {
                val j = partial[b]
                val m2 = masks[j].toInt() and posBits
                if ((m1 or m2) == posBits) {
                    expected.add((i.toLong() shl 32) or j.toLong())
                }
            }
        }
        return expected
    }

    @Test
    fun `partial cover index should match baseline pair enumeration order across polarities and mask mixes`() {
        val index = PartialCoverIndex()
        val scenarios = listOf(
            // Overlapping two-bit covers, disjoint one-bit covers, duplicate masks, full/zero masks, and neg-bit noise.
            byteArrayOf(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 3, 5, 6, 1, 2, 4, 11, 13, 14),
            // Duplicate-heavy mix with alternating high-id compatible partners.
            byteArrayOf(1, 1, 1, 6, 3, 3, 4, 5, 2, 2, 6, 1, 5, 3, 4, 6),
            // Overlapping popcount-2 masks only.
            byteArrayOf(3, 5, 6, 3, 6, 5, 11, 13, 14),
            // Disjoint single-bit masks only (zero compatible pairs).
            byteArrayOf(1, 2, 4, 8, 1, 2, 4, 8),
            // All identical partial masks (zero compatible pairs).
            byteArrayOf(3, 3, 3, 3, 3, 3),
        )
        for (polarity in 0..3) {
            for (masks in scenarios) {
                val posEmitted = BooleanArray(masks.size) { it % 7 == 0 }
                val expected = baselineCompatiblePairs(masks, masks.size, polarity, posEmitted)
                val actual = ArrayList<Long>()
                index.forEachCompatiblePair(masks, masks.size, polarity, posEmitted) { i, j ->
                    actual.add((i.toLong() shl 32) or j.toLong())
                }
                assertEquals(expected, actual)
            }
        }
        // Early abort on one call must not corrupt state on the subsequent call.
        val masks = byteArrayOf(3, 4, 5, 2, 6, 1)
        val noneEmitted = BooleanArray(masks.size)
        run {
            var count = 0
            index.forEachCompatiblePair(masks, masks.size, 3, noneEmitted) { _, _ ->
                if (++count == 2) return@run
            }
        }
        val expectedAfterAbort = baselineCompatiblePairs(masks, masks.size, 3, noneEmitted)
        val actualAfterAbort = ArrayList<Long>()
        index.forEachCompatiblePair(masks, masks.size, 3, noneEmitted) { i, j ->
            actualAfterAbort.add((i.toLong() shl 32) or j.toLong())
        }
        assertEquals(expectedAfterAbort, actualAfterAbort)
    }

    @Test
    fun `large same mask partial covers should recover multi gate union and prove root unsat within work budget`() {
        val distractorCount = 1_000
        val distractorBase = 5
        val distractors = ArrayList<Clause>(distractorCount)
        for (i in 0 until distractorCount) {
            val base = distractorBase + i
            // Single-variable +1 clauses carry identical partial mask 0x3 with both=0 so gate (1, 2) stays polarity 3.
            distractors.add(
                Clause(
                    intArrayOf(
                        Lit.make(1, true),
                        Lit.make(base, true),
                        Lit.make(base + 1, true),
                        Lit.make(base + 2, true),
                    ),
                ),
            )
        }
        val problem = parityProblem(
            distractorBase + distractorCount + 2,
            distractors,
            unionRequiredRhs0(0, 1, 2, 3, 4),
            subsumedTwoGateRhs1(0, 1, 2, 3, 4),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 35_000L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `non complementary single bit partial covers should prove root unsat within work budget`() {
        val perMask = 350
        val distractorBase = 5
        val distractors = ArrayList<Clause>(perMask * 3 + 4)
        distractors.add(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true), Lit.make(4, true))),
        )
        distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true), Lit.make(4, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(3, true), Lit.make(4, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true), Lit.make(4, true))))
        for (i in 0 until perMask) {
            val base = distractorBase + i
            distractors.add(
                Clause(
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(base, true), Lit.make(base + 1, true)),
                ),
            )
            distractors.add(
                Clause(
                    intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(base, true), Lit.make(base + 2, true)),
                ),
            )
            distractors.add(
                Clause(
                    intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(base, true), Lit.make(base + 3, true)),
                ),
            )
        }
        val xorBase = distractorBase + perMask + 3
        val problem = parityProblem(
            xorBase + 6,
            distractors,
            camouflagedRow(xorBase, xorBase + 1, xorBase + 2, xorBase + 3),
            camouflagedRow(xorBase + 4, xorBase + 5, xorBase + 2, xorBase + 3),
            xorClauses(xorBase, xorBase + 1, xorBase + 4, xorBase + 5, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 35_000L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `satisfiable multi gate union with mixed partial covers should find valid witness`() {
        val distractors = ArrayList<Clause>(40)
        for (i in 0 until 20) {
            val v = 5 + i
            distractors.add(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(v, true))))
            distractors.add(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false), Lit.make(v + 20, true))))
        }
        val problem = parityProblem(45, distractors, unionRequiredRhs0(0, 1, 2, 3, 4))

        for (native in listOf(true, false)) {
            assertWitness(problem, BacktrackSolver(problem).solve(BacktrackParams(randomSeed = 0L, nativeSat = native)))
        }
    }

    @Test
    fun `tight root work budget during compatible union emission should stop without false unsat`() {
        val perSide = 350
        val baseA = 5
        val baseB = baseA + perSide
        val numVars = baseB + perSide
        val cleanClauses = ArrayList<Clause>(perSide * 2 + 11)
        cleanClauses.addAll(unionRequiredRhs0(0, 1, 2, 3, 4))
        for (i in 0 until perSide) {
            // Mask 0x3 (+1) paired with mask 0x4 (~1 | +2) creates perSide^2 = 122,500 compatible pairs (~7,656 work).
            cleanClauses.add(Clause(intArrayOf(Lit.make(1, true), Lit.make(baseA + i, true), Lit.make(0, true))))
            cleanClauses.add(Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true), Lit.make(baseB + i, true))))
        }
        val problem = parityProblem(numVars, cleanClauses)
        val session = PropagationSession(problem, nativeSat = true)
        val params = BacktrackParams(randomSeed = 0L)
        val fillBudget = InprocessingBudget(session, params, null, InprocessingKind.Parity, Long.MAX_VALUE)
        val buffer = ParityClauseBuffer()
        val scratch = IntArray(BacktrackTuning.DEFAULT.parityMaxClauseWidth)
        for (clause in cleanClauses) {
            assertTrue(buffer.addSortedGlobalClause(clause.literals, clause.literals.size, scratch, fillBudget))
        }
        val folder = ParityGateFolder(buffer, BacktrackTuning.DEFAULT, BacktrackTuning.DEFAULT.parityMaxBytes)
        val tightBudget = InprocessingBudget(session, params, null, InprocessingKind.Parity, 5_000L)
        val foldedTable = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, 1 shl 29)
        val rowsBuilder = ExtractedRowsBuilder(numVars)
        val directPins = IntArrayList()
        val zeroGates = IntArrayList()

        val completed = folder.foldPriority(foldedTable, null, rowsBuilder, directPins, zeroGates, tightBudget)

        assertFalse(completed)
        assertTrue(tightBudget.stopped())
        assertFalse(session.isUnsatAtRoot)
    }
}
