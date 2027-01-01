package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class MatrixOccurrenceIndexTest {

    @Test
    fun `shared occurrence index tracks exact live degrees across bool int real rows and nonlinear factors`() {
        val problem = Problem.of(
            numBoolVars = 3,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L, 0L), longArrayOf(5L, 5L, 5L), null, null),
            factors = emptyArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))

        // Row 0: b0 <-> (x0 + r0 <= 5)
        val s0 = matrix.addRow(
            MatrixRow.ofLong(
                refs = intArrayOf(Term.ofIntVar(0), Term.ofRealVar(0)),
                coeffs = longArrayOf(1L, 1L),
                hasLower = false,
                lower = 0L,
                hasUpper = true,
                upper = 5L,
                activator = 0,
            ),
        )
        // Row 1: b0 + b1 + x0 + r0 + r1 >= 1 (b0 in both body and activator should not double-count if activated)
        val s1 = matrix.addRow(
            MatrixRow.ofLong(
                refs = intArrayOf(
                    Term.ofLit(Lit.make(0, true)),
                    Term.ofLit(Lit.make(1, true)),
                    Term.ofIntVar(0),
                    Term.ofRealVar(0),
                    Term.ofRealVar(1),
                ),
                coeffs = longArrayOf(1L, 1L, 1L, 1L, 1L),
                hasLower = true,
                lower = 1L,
                hasUpper = false,
                upper = 0L,
                activator = 0,
            ),
        )
        // Non-linear factors: Clause(b1, b2) and AllDifferent(x0, x0, x1) with duplicate variable x0
        val s2 = matrix.addFactor(Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))))
        val s3 = matrix.addFactor(AllDifferent(intArrayOf(0, 0, 1)))

        assertEquals(2, matrix.occurrences.boolDegree(0))
        assertEquals(2, matrix.occurrences.boolDegree(1))
        assertEquals(1, matrix.occurrences.boolDegree(2))
        assertEquals(3, matrix.occurrences.intDegree(0))
        assertEquals(1, matrix.occurrences.intDegree(1))
        assertEquals(0, matrix.occurrences.intDegree(2))
        assertEquals(2, matrix.occurrences.realDegree(0))
        assertEquals(1, matrix.occurrences.realDegree(1))
        assertEquals(3, matrix.occurrences.degree(Term.ofIntVar(0)))
        assertEquals(2, matrix.occurrences.degree(Term.ofLit(Lit.make(0, false))))
        assertEquals(2, matrix.occurrences.degree(Term.ofRealVar(0)))

        // Edit row s0 in place: drop r0, add x2 and r1
        matrix.replaceRow(
            s0,
            MatrixRow.ofLong(
                refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(2), Term.ofRealVar(1)),
                coeffs = longArrayOf(1L, 2L, 1L),
                hasLower = false,
                lower = 0L,
                hasUpper = true,
                upper = 5L,
                activator = 0,
            ),
        )
        assertEquals(1, matrix.occurrences.realDegree(0))
        assertEquals(2, matrix.occurrences.realDegree(1))
        assertEquals(1, matrix.occurrences.intDegree(2))
        assertEquals(listOf(s1), matrix.liveRealSlots(0).toList())
        assertEquals(listOf(s1, s0), matrix.liveRealSlots(1).toList())

        // Tombstone s2 and s3
        matrix.tombstone(s2)
        matrix.tombstone(s3)
        assertEquals(1, matrix.occurrences.boolDegree(1))
        assertEquals(0, matrix.occurrences.boolDegree(2))
        assertEquals(2, matrix.occurrences.intDegree(0))
        assertEquals(0, matrix.occurrences.intDegree(1))
        assertEquals(listOf(s0, s1), matrix.liveIntSlots(0).toList())
    }

    @Test
    fun `hub variable occurrence list compacts lazily after in place edits without stale or duplicate slots`() {
        val problem = intProblem(IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null))
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val slots = IntArray(40) { k ->
            matrix.addRow(
                MatrixRow.ofLong(
                    refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                    coeffs = longArrayOf(1L, 1L),
                    hasLower = false,
                    lower = 0L,
                    hasUpper = true,
                    upper = 10L + k,
                ),
            )
        }
        assertEquals(40, matrix.occurrences.intDegree(0))

        // Drop x0 from slot 0 via in-place edit (list size > 32 triggers lazy dirty flag), then re-add x0 to slot 0.
        matrix.replaceRow(
            slots[0],
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(1)), longArrayOf(1L), false, 0L, true, 10L),
            foldSingleVar = false,
        )
        assertEquals(39, matrix.occurrences.intDegree(0))
        matrix.replaceRow(
            slots[0],
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, 1L), false, 0L, true, 10L),
        )
        assertEquals(40, matrix.occurrences.intDegree(0))

        // Drop x0 from slots 1..10 and tombstone slots 11..15.
        for (k in 1..10) {
            matrix.replaceRow(
                slots[k],
                MatrixRow.ofLong(intArrayOf(Term.ofIntVar(1)), longArrayOf(1L), false, 0L, true, 10L + k),
                foldSingleVar = false,
            )
        }
        for (k in 11..15) matrix.tombstone(slots[k])

        val live = matrix.liveIntSlots(0)
        assertEquals(25, matrix.occurrences.intDegree(0))
        assertEquals(25, live.size)
        assertEquals(25, live.toSet().size)
    }

    @Test
    fun `change cursors drain all live entries on first visit and deduplicated deltas afterwards`() {
        val problem = Problem.of(
            numBoolVars = 2,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null),
            factors = emptyArray(),
            numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0),
        )
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val r0 = matrix.addRow(
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, 1L), false, 0L, true, 10L),
        )
        val r1 = matrix.addRow(
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, -1L), false, 0L, true, 5L),
        )
        val f2 = matrix.addFactor(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))

        val cursor = matrix.newCursor()

        // First visit drains all live entries.
        assertContentEquals(intArrayOf(r0, r1, f2), matrix.drainChangedSlots(cursor))
        assertContentEquals(intArrayOf(0, 1), matrix.drainChangedBoolCols(cursor))
        assertContentEquals(intArrayOf(0, 1), matrix.drainChangedIntCols(cursor))
        assertContentEquals(intArrayOf(0, 1), matrix.drainChangedRealCols(cursor))

        // No intervening edits -> empty drains.
        assertContentEquals(intArrayOf(), matrix.drainChangedSlots(cursor))
        assertContentEquals(intArrayOf(), matrix.drainChangedBoolCols(cursor))
        assertContentEquals(intArrayOf(), matrix.drainChangedIntCols(cursor))
        assertContentEquals(intArrayOf(), matrix.drainChangedRealCols(cursor))

        // Edit r0 twice, tombstone r1, tighten x0 twice, pin b1, tighten r0 twice.
        matrix.replaceRow(
            r0,
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, 1L), false, 0L, true, 9L),
        )
        matrix.replaceRow(
            r0,
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)), longArrayOf(1L, 1L), false, 0L, true, 8L),
        )
        matrix.tombstone(r1)
        matrix.pinBool(1, true)
        matrix.tightenIntUpper(0, 8L)
        matrix.tightenIntUpper(0, 7L)
        matrix.tightenRealLower(1, 1.0)
        matrix.tightenRealLower(1, 2.0)

        // Second visit drains deduplicated live entries only (tombstoned r1 excluded; non-linear f2 untouched).
        assertContentEquals(intArrayOf(r0), matrix.drainChangedSlots(cursor))
        assertContentEquals(intArrayOf(1), matrix.drainChangedBoolCols(cursor))
        assertContentEquals(intArrayOf(0), matrix.drainChangedIntCols(cursor))
        assertContentEquals(intArrayOf(1), matrix.drainChangedRealCols(cursor))

        // Separate cursor still sees full live set on its own first visit.
        val otherCursor = matrix.newCursor()
        assertContentEquals(intArrayOf(r0, f2), matrix.drainChangedSlots(otherCursor))
    }

    @Test
    fun `tombstoned occurrences compact lazily and survive a rolled-back transaction`() {
        val problem = intProblem(IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null))
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val slots = IntArray(20) { k ->
            matrix.addRow(
                MatrixRow.ofLong(
                    refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                    coeffs = longArrayOf(1L, 1L),
                    hasLower = false,
                    lower = 0L,
                    hasUpper = true,
                    upper = 10L + k,
                ),
            )
        }

        // Tombstone inside a transaction, read live slots during the transaction, then roll back.
        matrix.beginTransaction()
        for (k in 0 until 15) matrix.tombstone(slots[k])
        assertEquals(5, matrix.liveIntSlots(0).size)
        matrix.rollbackTransaction()

        assertEquals(20, matrix.occurrences.intDegree(0))
        assertEquals(20, matrix.liveIntSlots(0).size)

        // Commit tombstones outside a transaction; subsequent read compacts away the dead slots.
        for (k in 0 until 15) matrix.tombstone(slots[k])
        assertEquals(5, matrix.liveIntSlots(0).size)
        assertEquals(5, matrix.occurrences.intDegree(0))
        assertEquals(slots.slice(15 until 20).toSet(), matrix.liveIntSlots(0).toSet())
    }

    @Test
    fun `lazily removed occurrence tombstoned during a rolled-back transaction stays dirty`() {
        val problem = intProblem(IntBounds.fromModelBounds(longArrayOf(0L, 0L), longArrayOf(10L, 10L), null, null))
        val matrix = PresolveMatrix(problem, MatrixColumns.fromProblem(problem))
        val slots = IntArray(40) { k ->
            matrix.addRow(
                MatrixRow.ofLong(
                    refs = intArrayOf(Term.ofIntVar(0), Term.ofIntVar(1)),
                    coeffs = longArrayOf(1L, 1L),
                    hasLower = false,
                    lower = 0L,
                    hasUpper = true,
                    upper = 10L + k,
                ),
            )
        }

        // Lazily drop x0 from slot 0 (list size 40 > eagerRemoveLimit 32 sets dirty).
        matrix.replaceRow(
            slots[0],
            MatrixRow.ofLong(intArrayOf(Term.ofIntVar(1)), longArrayOf(1L), false, 0L, true, 10L),
            foldSingleVar = false,
        )
        assertEquals(39, matrix.occurrences.intDegree(0))

        // Tombstone slot 0 inside a transaction, query live slots during it, then roll back.
        matrix.beginTransaction()
        matrix.tombstone(slots[0])
        assertEquals(39, matrix.liveIntSlots(0).size)
        matrix.rollbackTransaction()

        val live = matrix.liveIntSlots(0)
        assertEquals(39, matrix.occurrences.intDegree(0))
        assertEquals(39, live.size)
        assertEquals(slots.slice(1 until 40).toSet(), live.toSet())
    }
}
