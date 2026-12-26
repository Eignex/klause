package com.eignex.klause.factor.symmetry

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.recordingState
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SymmetryHandlingTest {
    @Test
    fun `mixed symmetry consumers should share the captured coordinate order`() {
        val symmetry = SymmetryHandling(
            listOf(intArrayOf(1, 0) to intArrayOf(1, 0)), intArrayOf(2, 3, 0, 1),
        )
        val codecs = FactorCodecs.builtin
        val decoded = codecs.decodeFromJsonElement(codecs.encodeToJsonElement(symmetry))

        for (factor in listOf(symmetry, decoded)) {
            val problem = Problem(2, 2, Array(2) { IntDomain(0, 1) }, listOf(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 0),
                factor,
            ))

            val representatives = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
                .map { it.ints.toList() }.toSet()

            assertEquals(setOf(listOf(0L, 0L), listOf(1L, 0L), listOf(1L, 1L)), representatives)
        }
    }

    @Test
    fun `remapped symmetry should retain the captured representative order`() {
        val mapping = VarRemap(intArrayOf(1, 0), intArrayOf(1, 0))
        val symmetry = SymmetryHandling(
            listOf(intArrayOf(1, 0) to intArrayOf(1, 0)), intArrayOf(2, 3, 0, 1),
        )
        val problem = Problem(2, 2, Array(2) { IntDomain(0, 1) }, listOf(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0).remap(mapping),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 0).remap(mapping),
            symmetry.remap(mapping),
        ))

        val representatives = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints.toList() }.toSet()

        assertEquals(setOf(listOf(0L, 0L), listOf(0L, 1L), listOf(1L, 1L)), representatives)
    }

    @Test
    fun `orbital fixing deductions should carry sound explanations`() {
        val problem = cycleSymmetryProblem()

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "orbital-deduction") { state ->
            state.tightenIntMin(0, 2L) && state.tightenIntMax(2, 2L)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `orbital fixing conflicts should carry sound explanations`() {
        val problem = cycleSymmetryProblem()

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "orbital-conflict") { state ->
            state.tightenIntMin(0, 2L) && state.tightenIntMax(2, 1L)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `fixed frontier position should tighten orbit partners beyond raw generators`() {
        val problem = cycleSymmetryProblem()
        val state = recordingState(problem, level = 1)
        assertTrue(state.setInt(0, 2L))
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(2L, state.intDomains[2].min)

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "fixed-frontier-orbit") { s ->
            s.setInt(0, 2L)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `dynamic orbital fixing should tighten deeper orbits when earlier positions stay unfixed`() {
        val problem = threeRowMatrixProblem()
        val state = recordingState(problem, level = 1)
        assertTrue(state.setInt(2, 1L) && state.setInt(4, 1L) && state.tightenIntMin(3, 2L))
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(2L, state.intDomains[5].min)

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "dynamic-deep-deduction") { s ->
            s.setInt(2, 1L) && s.setInt(4, 1L) && s.tightenIntMin(3, 2L)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `dynamic orbital fixing conflicts at deeper orbits should carry sound explanations`() {
        val problem = threeRowMatrixProblem()

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "dynamic-deep-conflict") { s ->
            s.setInt(2, 1L) && s.setInt(4, 1L) && s.tightenIntMin(3, 2L) && s.tightenIntMax(5, 1L)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `dynamic orbital fixing should compose cosets across row and column generators`() {
        val problem = twoByThreeRowColProblem()
        val state = recordingState(problem, level = 1)
        assertTrue(
            state.setInt(0, 0L) && state.setInt(1, 1L) &&
                state.setInt(3, 1L) && state.setInt(4, 0L) &&
                state.tightenIntMin(2, 2L),
        )
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(2L, state.intDomains[5].min)

        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "dynamic-coset-deduction") { s ->
            s.setInt(0, 0L) && s.setInt(1, 1L) && s.setInt(3, 1L) && s.setInt(4, 0L) && s.tightenIntMin(2, 2L)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "dynamic-coset-conflict") { s ->
            s.setInt(0, 0L) && s.setInt(1, 1L) && s.setInt(3, 1L) && s.setInt(4, 0L) &&
                s.tightenIntMin(2, 2L) && s.tightenIntMax(5, 1L)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `dynamic orbital fixing should compose cosets behind an unfixed prefix block`() {
        val problem = prefixedTwoByThreeProblem()
        val state = recordingState(problem, level = 1)
        // Leave x0 and x1 unfixed; set the deeper 2x3 block to (0, 1, >=2) / (1, 0, ?).
        assertTrue(
            state.setInt(2, 0L) && state.setInt(3, 1L) &&
                state.setInt(5, 1L) && state.setInt(6, 0L) &&
                state.tightenIntMin(4, 2L),
        )
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(2L, state.intDomains[7].min)

        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "unfixed-prefix-coset-deduction") { s ->
            s.setInt(2, 0L) && s.setInt(3, 1L) && s.setInt(5, 1L) && s.setInt(6, 0L) && s.tightenIntMin(4, 2L)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "unfixed-prefix-coset-conflict") { s ->
            s.setInt(2, 0L) && s.setInt(3, 1L) && s.setInt(5, 1L) && s.setInt(6, 0L) &&
                s.tightenIntMin(4, 2L) && s.tightenIntMax(7, 1L)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `dynamic orbital fixing should explain Boolean deductions and conflicts out of order`() {
        val problem = twoByThreeBooleanRowColProblem()
        val state = recordingState(problem, level = 1)
        assertTrue(
            state.pinBool(0, false) && state.pinBool(1, true) &&
                state.pinBool(3, true) && state.pinBool(4, false) &&
                state.pinBool(2, true),
        )
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(true, state.boolValues[5])

        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "dynamic-bool-deduction") { s ->
            s.pinBool(0, false) && s.pinBool(1, true) && s.pinBool(3, true) && s.pinBool(4, false) && s.pinBool(2, true)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "dynamic-bool-conflict") { s ->
            s.pinBool(0, false) && s.pinBool(1, true) && s.pinBool(3, true) && s.pinBool(4, false) &&
                s.pinBool(2, true) && s.pinBool(5, false)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `dynamic orbital fixing should resume work funded coset exploration after interruption`() {
        val problem = twoByThreeRowColProblem()
        val state = recordingState(problem, level = 1)
        assertTrue(
            state.setInt(0, 0L) && state.setInt(1, 1L) &&
                state.setInt(3, 1L) && state.setInt(4, 0L) &&
                state.tightenIntMin(2, 2L),
        )
        state.currentFactor = 0
        var interrupts = 0
        while (true) {
            state.workLimit = state.work + 2L
            try {
                assertTrue(state.factorAt(0).propagate(state, 0))
                break
            } catch (_: FinitePropagationInterrupted) {
                interrupts++
            }
        }
        assertTrue(interrupts > 0)
        assertEquals(2L, state.intDomains[5].min)
    }

    @Test
    fun `dynamic orbital fixing should prune value invariant fixed suffixes without exponential cosets`() {
        val n = 12
        val generators = (0 until n - 1).map { i ->
            intArrayOf() to IntArray(n) { v ->
                when (v) {
                    i -> i + 1
                    i + 1 -> i
                    else -> v
                }
            }
        }
        val problem = Problem(n, 0, emptyArray(), listOf(SymmetryHandling(generators)))
        val state = recordingState(problem, level = 1)
        state.currentFactor = 0
        // Cold stabiliser-chain construction stays polynomial (vs 12! = 479M cosets).
        state.workLimit = state.work + 250_000L
        assertTrue(state.factorAt(0).propagate(state, 0))

        for (b in 0 until n - 2) assertTrue(state.pinBool(b, false))
        state.workLimit = state.work + 20_000L
        assertTrue(state.factorAt(0).propagate(state, 0))

        for (b in n - 2 until n) assertTrue(state.pinBool(b, false))
        state.workLimit = state.work + 2_000L
        assertTrue(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `parked orbital traversal should revalidate bounds tightened before resumption`() {
        val problem = Problem(
            2,
            0,
            emptyArray(),
            listOf(SymmetryHandling(listOf(intArrayOf() to intArrayOf(1, 0)))),
        )
        for (undoLogging in listOf(true, false)) {
            var interruptedCount = 0
            for (budget in 1L..20L) {
                val state = recordingState(problem, level = if (undoLogging) 1 else 0)
                state.undoLogging = undoLogging
                state.currentFactor = 0
                state.workLimit = state.work + budget
                val interrupted = try {
                    state.factorAt(0).propagate(state, 0)
                    false
                } catch (_: FinitePropagationInterrupted) {
                    true
                }
                if (!interrupted) continue
                interruptedCount++
                assertTrue(state.pinBool(0, true) && state.pinBool(1, false))
                state.workLimit = Long.MAX_VALUE
                assertFalse(state.factorAt(0).propagate(state, 0))
                assertNotNull(state.factorAt(0).conflictReason(state, 0))
            }
            assertTrue(interruptedCount > 0)
        }
    }

    @Test
    fun `stabilizer construction should interrupt and resume under a tight work budget`() {
        val problem = threeByThreeRowColProblem()
        val state = recordingState(problem, level = 1)
        assertTrue(
            state.setInt(1, 1L) && state.setInt(2, 1L) &&
                state.setInt(3, 1L) && state.setInt(6, 1L) &&
                state.tightenIntMin(4, 2L),
        )
        state.currentFactor = 0
        var interrupts = 0
        while (true) {
            state.workLimit = state.work + 17L
            try {
                assertTrue(state.factorAt(0).propagate(state, 0))
                break
            } catch (_: FinitePropagationInterrupted) {
                interrupts++
            }
        }
        assertTrue(interrupts > 20)
        assertEquals(2L, state.intDomains[5].min)
        assertEquals(2L, state.intDomains[7].min)
        assertEquals(2L, state.intDomains[8].min)
    }

    @Test
    fun `large root orbit with many generators should respect finite work budget`() {
        val n = 20
        val generators = ArrayList<Pair<IntArray, IntArray>>(64)
        for (i in 1 until n) {
            for (j in i + 1 until n) {
                if (generators.size >= 63) break
                val perm = IntArray(n) { it }
                perm[i] = j
                perm[j] = i
                generators.add(perm to intArrayOf())
            }
            if (generators.size >= 63) break
        }
        val leadSwap = IntArray(n) { it }.apply {
            this[0] = 1
            this[1] = 0
        }
        generators.add(leadSwap to intArrayOf())
        val problem = Problem(0, n, Array(n) { IntDomain(0, 1) }, listOf(SymmetryHandling(generators)))
        val state = recordingState(problem, level = 1)
        assertTrue(state.setInt(0, 1L))
        state.currentFactor = 0
        val before = state.work
        state.workLimit = before + 10L
        assertFailsWith<FinitePropagationInterrupted> {
            state.factorAt(0).propagate(state, 0)
        }
        assertTrue(state.work <= before + 12L)

        state.workLimit = Long.MAX_VALUE
        assertTrue(state.factorAt(0).propagate(state, 0))
        for (v in 1 until n) assertEquals(1L, state.intDomains[v].min)
    }

    @Test
    fun `dynamic orbital fixing should stay polynomial when symmetric columns share fixed prefixes`() {
        val cols = 10
        val n = 2 * cols
        val generators = ((cols - 2) downTo 0).map { c ->
            IntArray(n) { v ->
                when (v) {
                    c -> c + 1
                    c + 1 -> c
                    cols + c -> cols + c + 1
                    cols + c + 1 -> cols + c
                    else -> v
                }
            } to intArrayOf()
        }
        val problem = Problem(0, n, Array(n) { IntDomain(0, 1) }, listOf(SymmetryHandling(generators)))
        val state = recordingState(problem, level = 1)
        for (c in 0 until cols) assertTrue(state.setInt(c, 0L))
        assertTrue(state.setInt(cols, 1L))
        state.currentFactor = 0
        state.workLimit = state.work + 250_000L
        assertTrue(state.factorAt(0).propagate(state, 0))
        for (c in 1 until cols) assertEquals(1L, state.intDomains[cols + c].min)

        val small = symmetricColumnsProblem(cols = 3)
        val outcome = PropagationReasonOracle.assertReasonsImply(small, "column-subgroup-orbit") { s ->
            s.setInt(0, 0L) && s.setInt(1, 0L) && s.setInt(2, 0L) && s.setInt(3, 1L)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
    }

    private fun symmetricColumnsProblem(cols: Int): Problem {
        val n = 2 * cols
        val id = IntArray(n) { it }
        val swaps = ((cols - 2) downTo 0).map { c ->
            IntArray(n) { v ->
                when (v) {
                    c -> c + 1
                    c + 1 -> c
                    cols + c -> cols + c + 1
                    cols + c + 1 -> cols + c
                    else -> v
                }
            }
        }
        val factors = ArrayList<Factor>()
        factors.add(SymmetryHandling(swaps.map { it to intArrayOf() }))
        // Include all column permutations for the oracle's exact ground-truth lex-leader semantics.
        val perms = ArrayList<IntArray>()
        fun genPerms(cur: IntArray, idx: Int) {
            if (idx == cols) {
                val full = IntArray(n) { v -> if (v < cols) cur[v] else cols + cur[v - cols] }
                if (!full.contentEquals(id)) perms.add(full)
                return
            }
            for (i in idx until cols) {
                val tmp = cur[idx]
                cur[idx] = cur[i]
                cur[i] = tmp
                genPerms(cur, idx + 1)
                cur[i] = cur[idx]
                cur[idx] = tmp
            }
        }
        genPerms(IntArray(cols) { it }, 0)
        for (p in perms) factors.add(LexLess(id, p, strict = false))
        return Problem(0, n, Array(n) { IntDomain(0, 1) }, factors)
    }

    // 3x3 row-and-column symmetry generated solely by swaps moving cell 0 so Stab(0) must be built via Schreier.
    private fun threeByThreeRowColProblem(): Problem {
        val r01 = intArrayOf(3, 4, 5, 0, 1, 2, 6, 7, 8)
        val r02 = intArrayOf(6, 7, 8, 3, 4, 5, 0, 1, 2)
        val c01 = intArrayOf(1, 0, 2, 4, 3, 5, 7, 6, 8)
        val c02 = intArrayOf(2, 1, 0, 5, 4, 3, 8, 7, 6)
        return Problem(
            0,
            9,
            Array(9) { IntDomain(0, 2) },
            listOf(
                SymmetryHandling(
                    listOf(
                        r01 to intArrayOf(),
                        r02 to intArrayOf(),
                        c01 to intArrayOf(),
                        c02 to intArrayOf(),
                    ),
                ),
            ),
        )
    }

    private fun cycleSymmetryProblem(): Problem = Problem(
        0,
        3,
        Array(3) { IntDomain(0, 3) },
        listOf(
            SymmetryHandling(listOf(intArrayOf(1, 2, 0) to intArrayOf())),
            LexLess(intArrayOf(0, 1, 2), intArrayOf(1, 2, 0), strict = false),
            LexLess(intArrayOf(0, 1, 2), intArrayOf(2, 0, 1), strict = false),
        ),
    )

    // 3x2 row-symmetric matrix with full S3 row symmetry.
    private fun threeRowMatrixProblem(): Problem {
        val id = intArrayOf(0, 1, 2, 3, 4, 5)
        val r01 = intArrayOf(2, 3, 0, 1, 4, 5)
        val r02 = intArrayOf(4, 5, 2, 3, 0, 1)
        val r12 = intArrayOf(0, 1, 4, 5, 2, 3)
        val c012 = intArrayOf(2, 3, 4, 5, 0, 1)
        val c021 = intArrayOf(4, 5, 0, 1, 2, 3)
        val all = listOf(r01, r02, r12, c012, c021)
        val factors = ArrayList<Factor>()
        factors.add(SymmetryHandling(listOf(r01 to intArrayOf(), r02 to intArrayOf())))
        for (perm in all) factors.add(LexLess(id, perm, strict = false))
        return Problem(0, 6, Array(6) { IntDomain(0, 2) }, factors)
    }

    // 2x3 matrix with row swap (0 3)(1 4)(2 5) and column swap (0 1)(3 4); their product (0 4)(1 3)(2 5) is not in
    // the strong generating set and is needed when row 0 starts (0, 1, ?) and row 1 starts (1, 0, ?).
    private fun twoByThreeRowColProblem(): Problem {
        val id = intArrayOf(0, 1, 2, 3, 4, 5)
        val rowSwap = intArrayOf(3, 4, 5, 0, 1, 2)
        val colSwap = intArrayOf(1, 0, 2, 4, 3, 5)
        val prod = intArrayOf(4, 3, 5, 1, 0, 2)
        return Problem(
            0,
            6,
            arrayOf(
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2),
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2),
            ),
            listOf(
                SymmetryHandling(listOf(rowSwap to intArrayOf(), colSwap to intArrayOf())),
                LexLess(id, rowSwap, strict = false),
                LexLess(id, colSwap, strict = false),
                LexLess(id, prod, strict = false),
            ),
        )
    }

    // Independent leading swap (0 1) followed by the 2x3 row/col symmetry block on 2..7.
    private fun prefixedTwoByThreeProblem(): Problem {
        val id = IntArray(8) { it }
        val lead = intArrayOf(1, 0, 2, 3, 4, 5, 6, 7)
        val rowSwap = intArrayOf(0, 1, 5, 6, 7, 2, 3, 4)
        val colSwap = intArrayOf(0, 1, 3, 2, 4, 6, 5, 7)
        val prod = intArrayOf(0, 1, 6, 5, 7, 3, 2, 4)
        val leadRow = intArrayOf(1, 0, 5, 6, 7, 2, 3, 4)
        val leadCol = intArrayOf(1, 0, 3, 2, 4, 6, 5, 7)
        val leadProd = intArrayOf(1, 0, 6, 5, 7, 3, 2, 4)
        val factors = ArrayList<Factor>()
        factors.add(SymmetryHandling(listOf(lead to intArrayOf(), rowSwap to intArrayOf(), colSwap to intArrayOf())))
        for (perm in listOf(lead, rowSwap, colSwap, prod, leadRow, leadCol, leadProd)) {
            factors.add(LexLess(id, perm, strict = false))
        }
        return Problem(
            0,
            8,
            arrayOf(
                IntDomain(0, 1), IntDomain(0, 1),
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2),
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2),
            ),
            factors,
        )
    }

    private fun twoByThreeBooleanRowColProblem(): Problem {
        val rowSwap = intArrayOf(3, 4, 5, 0, 1, 2)
        val colSwap = intArrayOf(1, 0, 2, 4, 3, 5)
        val prod = intArrayOf(4, 3, 5, 1, 0, 2)
        return Problem(
            6,
            0,
            emptyArray(),
            listOf(
                SymmetryHandling(listOf(intArrayOf() to rowSwap, intArrayOf() to colSwap)),
                boolLexLe(rowSwap),
                boolLexLe(colSwap),
                boolLexLe(prod),
            ),
        )
    }

    // Encodes (b0..b5) <=lex (b_{perm(0)}..b_{perm(5)}) as a single exact pseudo-Boolean row.
    private fun boolLexLe(perm: IntArray): PseudoBoolean {
        val n = perm.size
        val net = LongArray(n)
        for (k in 0 until n) {
            val weight = 1L shl (n - 1 - k)
            net[k] += weight
            net[perm[k]] -= weight
        }
        val lits = ArrayList<Int>()
        val weights = ArrayList<Long>()
        var rhs = 0L
        for (v in 0 until n) {
            val w = net[v]
            when {
                w > 0L -> {
                    lits.add(Lit.make(v, true))
                    weights.add(w)
                }
                w < 0L -> {
                    lits.add(Lit.make(v, false))
                    weights.add(-w)
                    rhs += -w
                }
            }
        }
        return PseudoBoolean(weights.toLongArray(), lits.toIntArray(), PbOp.LE, rhs)
    }
}
