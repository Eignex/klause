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
        for (fixedCount in listOf(n, n - 2)) {
            val state = recordingState(problem, level = 1)
            for (b in 0 until fixedCount) assertTrue(state.pinBool(b, false))
            state.currentFactor = 0
            state.workLimit = state.work + 2_000L
            assertTrue(state.factorAt(0).propagate(state, 0))
        }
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
