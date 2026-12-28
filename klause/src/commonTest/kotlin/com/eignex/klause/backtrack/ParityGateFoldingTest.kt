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

    private fun collectCompatiblePairs(
        index: PartialCoverIndex,
        masks: ByteArray,
        polarity: Int,
        posEmitted: BooleanArray = BooleanArray(masks.size),
        groups: IntArray = IntArray(masks.size),
    ): List<Pair<Int, Int>> {
        val pairs = ArrayList<Pair<Int, Int>>()
        index.forEachCompatiblePair(masks, masks.size, polarity, posEmitted, { groups[it] }) { i, j ->
            pairs.add(i to j)
        }
        return pairs
    }

    private class PartialMaskCase(
        val masks: ByteArray,
        val polarity: Int,
        val emittedIndex: Int,
        val expected: List<Pair<Int, Int>>,
        val groups: IntArray = IntArray(masks.size),
    )

    @Test
    fun `partial cover index should enumerate compatible pairs in ascending order`() {
        val index = PartialCoverIndex()
        val cases = listOf(
            PartialMaskCase(
                masks = byteArrayOf(0, 7, 8, 15, 3, 1, 5, 4, 6, 3, 1, 2, 11, 13),
                polarity = 3,
                emittedIndex = 12,
                expected = listOf(
                    4 to 6, 4 to 7, 4 to 8, 4 to 13,
                    5 to 8,
                    6 to 8, 6 to 9, 6 to 11,
                    7 to 9,
                    8 to 9, 8 to 10, 8 to 13,
                    9 to 13,
                    11 to 13,
                ),
            ),
            PartialMaskCase(
                masks = byteArrayOf(0x2, 0xD, 0x5, 0xA, 0xC, 0x9, 0x1, 0x4),
                polarity = 1,
                emittedIndex = -1,
                expected = listOf(2 to 3, 2 to 4, 2 to 5, 4 to 5, 4 to 6, 5 to 7),
            ),
            PartialMaskCase(
                masks = byteArrayOf(3, 3, 4, 4, 5, 6),
                polarity = 3,
                emittedIndex = -1,
                expected = listOf(0 to 3, 0 to 4, 1 to 2, 1 to 5),
                groups = intArrayOf(0, 1, 1, 0, 0, 1),
            ),
        )
        for (case in cases) {
            val emitted = BooleanArray(case.masks.size) { it == case.emittedIndex }
            val actual = collectCompatiblePairs(index, case.masks, case.polarity, emitted, case.groups)
            assertEquals(case.expected, actual)
        }
    }

    @Test
    fun `partial cover index should emit no pairs when partial masks are incompatible`() {
        val index = PartialCoverIndex()
        for (masks in listOf(byteArrayOf(3, 3, 3, 3), byteArrayOf(1, 2, 4, 8, 1, 2, 4))) {
            assertEquals(emptyList(), collectCompatiblePairs(index, masks, polarity = 3))
        }
    }

    @Test
    fun `partial cover index should recover cleanly after early abort`() {
        val index = PartialCoverIndex()
        val masks = byteArrayOf(3, 4, 5, 2)
        run {
            var count = 0
            index.forEachCompatiblePair(masks, masks.size, 3, BooleanArray(masks.size), { 0 }) { _, _ ->
                if (++count == 1) return@run
            }
        }

        val actual = collectCompatiblePairs(index, masks, polarity = 3)

        assertEquals(listOf(0 to 1, 0 to 2, 2 to 3), actual)
    }

    @Test
    fun `distinct non gate literals should leave enough work to prove root unsat`() {
        val count = 1_000
        val distractors = ArrayList<Clause>(2 * count + 4)
        distractors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(3, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))))
        for (i in 0 until count) {
            distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(4 + i, true))))
            distractors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(4 + count + i, true))))
        }
        val base = 4 + 2 * count
        val problem = parityProblem(
            base + 6,
            distractors,
            camouflagedRow(base, base + 1, base + 2, base + 3),
            camouflagedRow(base + 4, base + 5, base + 2, base + 3),
            xorClauses(base, base + 1, base + 4, base + 5, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 70_000L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `large same mask partial covers should prove root unsat within work budget`() {
        val distractorCount = 1_000
        val distractorBase = 5
        val distractorVars = 50
        val distractors = ArrayList<Clause>(distractorCount + 4)
        distractors.add(
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true), Lit.make(4, true))),
        )
        distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, true), Lit.make(4, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(3, true), Lit.make(4, true))))
        distractors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true), Lit.make(4, true))))
        var u = 0
        var v = 1
        while (distractors.size < distractorCount + 4) {
            distractors.add(
                Clause(
                    intArrayOf(
                        Lit.make(0, true),
                        Lit.make(1, true),
                        Lit.make(distractorBase + u, true),
                        Lit.make(distractorBase + v, true),
                    ),
                ),
            )
            if (++v >= distractorVars) {
                u++
                v = u + 1
            }
        }
        val xorBase = distractorBase + distractorVars
        val problem = parityProblem(
            xorBase + 6,
            distractors,
            camouflagedRow(xorBase, xorBase + 1, xorBase + 2, xorBase + 3),
            camouflagedRow(xorBase + 4, xorBase + 5, xorBase + 2, xorBase + 3),
            xorClauses(xorBase, xorBase + 1, xorBase + 4, xorBase + 5, rhs = 1),
        )
        val session = PropagationSession(problem, nativeSat = true)

        ParityInprocessingPass().run(session, BacktrackParams(randomSeed = 0L, inprocessingRootWork = 30_000L), null)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `same mask distractors with compatible union should emit folded xor row within work budget`() {
        val distractorCount = 1_000
        val distractorBase = 5
        val distractorVars = 50
        val numVars = distractorBase + distractorVars
        val clauses = ArrayList<Clause>(distractorCount + 9)
        var u = 0
        var v = 1
        while (clauses.size < distractorCount) {
            clauses.add(
                Clause(
                    intArrayOf(
                        Lit.make(1, true),
                        Lit.make(2, true),
                        Lit.make(distractorBase + u, true),
                        Lit.make(distractorBase + v, true),
                    ),
                ),
            )
            if (++v >= distractorVars) {
                u++
                v = u + 1
            }
        }
        clauses.addAll(
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false),
                    Lit.make(3, false), Lit.make(4, false))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(3, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, false), Lit.make(4, true))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(3, false), Lit.make(4, false))),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, false), Lit.make(4, false))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(3, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(4, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, false),
                    Lit.make(3, false), Lit.make(4, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, true),
                    Lit.make(3, true), Lit.make(4, false))),
            ),
        )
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
        val budget = InprocessingBudget(session, params, null, InprocessingKind.Parity, 25_000L)
        val foldedTable = ParityCubeTable(PARITY_INITIAL_TABLE_CAPACITY, 1 shl 29)
        val rowsBuilder = ExtractedRowsBuilder(numVars)
        val directPins = IntArrayList()
        val zeroGates = IntArrayList()

        val completed = folder.foldPriority(foldedTable, null, rowsBuilder, directPins, zeroGates, budget)

        assertTrue(completed)
        assertTrue(foldedTable.hasCompleteCube)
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
    fun `tight root work budget during multi gate folding should stop without false unsat`() {
        val perSide = 350
        val baseA = 5
        val baseB = baseA + perSide
        val numVars = baseB + perSide
        val cleanClauses = ArrayList<Clause>(perSide * 2 + 11)
        cleanClauses.addAll(unionRequiredRhs0(0, 1, 2, 3, 4))
        for (i in 0 until perSide) {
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
