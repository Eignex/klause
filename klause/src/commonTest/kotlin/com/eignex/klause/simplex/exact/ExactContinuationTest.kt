package com.eignex.klause.simplex.exact

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ExactContinuationTest {
    @Test
    fun `bulk admissions should observe cancellation before and after their debit`() {
        val observed = ArrayList<Long>()
        lateinit var budget: ContinuationBudget
        budget = ContinuationBudget(ExactContinuationLimits(), ExecutionControl {
            observed += budget.work
            false
        }.withBoundedPolling())

        budget.step(1000L)

        assertTrue(0L in observed)
        assertTrue(1000L in observed)
    }

    @Test
    fun `bounded cancellation should withhold completed points and retain resumable costs`() {
        val input = singleColumn(ContinuationStatus.LOWER, ContinuationStatus.BASIC)
        var checks = 0
        val reference = ExactContinuation(input).resume(cancellation = ExecutionControl {
            checks++
            false
        }.withBoundedPolling())
        assertNotNull(reference.values)
        for (cancelAt in 1..checks) {
            val continuation = ExactContinuation(input)
            var observed = 0

            val cancelled = continuation.resume(cancellation = ExecutionControl {
                ++observed == cancelAt
            }.withBoundedPolling())
            val completed = continuation.resume()

            assertEquals(ContinuationDecline.CANCELLED, cancelled.metrics.decline)
            assertNull(cancelled.values)
            assertNull(cancelled.ray)
            assertEquals(reference.values, assertNotNull(completed.values))
            assertEquals(cancelled.metrics.work + completed.metrics.work, continuation.usedWork)
            assertEquals(cancelled.metrics.allocation + completed.metrics.allocation, continuation.usedAllocation)
        }
    }

    @Test
    fun `default continuation should admit tables beyond 65536 cells while explicit limits still decline`() {
        val rows = 256
        val input = ExactContinuationInput(
            emptyList(), List(rows) { if (it == 0) BigFraction.ONE else BigFraction.ZERO },
            List(rows) { BigFraction.ZERO }, List(rows) { BigFraction.ZERO },
            List(rows) { it }, List(rows) { ContinuationStatus.BASIC },
        )
        val continuation = ExactContinuation(input)

        val declined = continuation.resume(ExactContinuationLimits(maxCells = 65536))
        val completed = continuation.resume()

        assertEquals(ContinuationDecline.DIMENSION, declined.metrics.decline)
        assertEquals(List(rows) { if (it == 0) BigFraction.ONE else BigFraction.ZERO }, assertNotNull(completed.ray))
        assertEquals(declined.metrics.work + completed.metrics.work, continuation.usedWork)
    }

    @Test
    fun `caller work extensions should retain earlier spent work`() {
        val input = singleColumn(ContinuationStatus.LOWER, ContinuationStatus.BASIC)
        val reference = ExactContinuation(input).resume()
        val continuation = ExactContinuation(input)
        val allowance = reference.metrics.work - 1

        val paused = continuation.resume(ExactContinuationLimits(maxWork = allowance))
        val repeated = continuation.resume(ExactContinuationLimits(maxWork = allowance))
        val resumed = continuation.resume(ExactContinuationLimits(maxWork = allowance + reference.metrics.work))

        assertEquals(ContinuationDecline.WORK, paused.metrics.decline)
        assertEquals(ContinuationDecline.WORK, repeated.metrics.decline)
        assertEquals(reference.values, assertNotNull(resumed.values))
        assertEquals(paused.metrics.work + repeated.metrics.work + resumed.metrics.work, continuation.usedWork)
    }

    @Test
    fun `wide import should preserve cumulative imports under the same ceiling`() {
        val huge = BigFraction.ofInteger(BIG_ONE shl 100)
        val input = ExactContinuationInput(
            listOf(
                listOf(0 to BigFraction.ONE),
                listOf(1 to huge, 2 to BigFraction.ONE),
                listOf(1 to BigFraction.ONE, 2 to huge),
            ),
            List(3) { BigFraction.ONE },
            List(6) { BigFraction.ZERO },
            List(3) { null } + List(3) { BigFraction.ZERO },
            listOf(0, 1, 2),
            List(3) { ContinuationStatus.BASIC } + List(3) { ContinuationStatus.FIXED },
        )
        val limits = ExactContinuationLimits(maxImportPivots = 3)
        val direct = ExactContinuation(input).resume(limits)
        val paused = ExactContinuation(input)
        val partial = paused.resume(limits.copy(maxImportPivots = 1))
        val continued = paused.resume(limits)

        val point = assertNotNull(direct.values)
        assertEquals(BigFraction.ONE, point[0])
        assertEquals(BigFraction.ONE, huge * point[1] + point[2])
        assertEquals(BigFraction.ONE, point[1] + huge * point[2])
        assertEquals(0, direct.metrics.restarts)
        assertEquals(ContinuationDecline.IMPORT_LIMIT, partial.metrics.decline)
        assertEquals(point, assertNotNull(continued.values))
        assertEquals(direct.metrics.imports, partial.metrics.imports + continued.metrics.imports)
        assertEquals(partial.metrics.work + continued.metrics.work, paused.usedWork)
        assertEquals(partial.metrics.allocation + continued.metrics.allocation, paused.usedAllocation)
    }

    @Test
    fun `a rebound wide endpoint should restart from current exact bounds`() {
        val initial = emptyColumn(ContinuationStatus.LOWER, upper = null)
        val session = ExactContinuation(initial)
        assertNotNull(session.resume().values)
        val huge = BigFraction.ofInteger(BIG_ONE shl 140)
        val changed = ExactContinuationInput(
            initial.columns, initial.rhs, listOf(huge), initial.upper,
            initial.headings, initial.statuses,
        )

        val result = session.resume(replacement = changed)

        assertEquals(listOf(huge), assertNotNull(result.values))
        assertNull(result.ray)
    }

    @Test
    fun `rebound open sides should reseat nonbasic coordinates`() {
        val initial = emptyColumn(ContinuationStatus.LOWER, upper = null)
        val session = ExactContinuation(initial)
        assertNotNull(session.resume().values)
        val upperOnly = emptyColumn(
            ContinuationStatus.UPPER,
            lower = null,
            upper = BigFraction.MINUS_ONE,
            upperStrict = listOf(true),
        )

        val result = session.resume(replacement = upperOnly)

        assertTrue(assertNotNull(result.values).single() < BigFraction.MINUS_ONE)
        assertNull(result.ray)
    }

    @Test
    fun `a changed exact matrix should decline retained feasibility`() {
        val initial = singleColumn(ContinuationStatus.BASIC, ContinuationStatus.FIXED, lower = null)
        val session = ExactContinuation(initial)
        assertNotNull(session.resume().values)
        val changed = ExactContinuationInput(
            listOf(listOf(0 to BigFraction.ofLong(2))), initial.rhs, initial.lower, initial.upper,
            initial.headings, initial.statuses,
        )

        val result = session.resume(replacement = changed)

        assertEquals(ContinuationDecline.INVALID_INPUT, result.metrics.decline)
        assertNull(result.values)
        assertNull(result.ray)
    }

    @Test
    fun `strict endpoints should materialize interior coordinates in either direction`() {
        for (upper in listOf(false, true)) {
            val input = emptyColumn(
                if (upper) ContinuationStatus.UPPER else ContinuationStatus.LOWER,
                lowerStrict = listOf(!upper),
                upperStrict = listOf(upper),
            )

            val result = ExactContinuation(input).resume()

            val point = assertNotNull(result.values).single()
            assertTrue(point > BigFraction.ZERO && point < BigFraction.ONE)
            assertNull(result.headings)
            assertNull(result.statuses)
            assertNull(result.ray)
        }
    }

    @Test
    fun `strict coordinates should preserve coupled equations and unused fixed values`() {
        val two = BigFraction.ofLong(2)
        val input = ExactContinuationInput(
            listOf(listOf(0 to BigFraction.ONE), listOf(0 to BigFraction.ONE), emptyList()),
            listOf(BigFraction.ONE),
            listOf(BigFraction.ZERO, BigFraction.ZERO, two, BigFraction.ZERO),
            listOf(BigFraction.ONE, BigFraction.ONE, two, BigFraction.ZERO),
            listOf(1),
            listOf(
                ContinuationStatus.LOWER,
                ContinuationStatus.BASIC,
                ContinuationStatus.FIXED,
                ContinuationStatus.FIXED,
            ),
            lowerStrict = listOf(true, true, false, false),
        )

        val result = ExactContinuation(input).resume()

        val point = assertNotNull(result.values)
        assertTrue(point[0] > BigFraction.ZERO && point[1] > BigFraction.ZERO)
        assertEquals(BigFraction.ONE, point[0] + point[1])
        assertEquals(two, point[2])
        assertEquals(BigFraction.ZERO, point[3])
    }

    @Test
    fun `strict fixed endpoints should decline without a source refutation`() {
        val input = emptyColumn(ContinuationStatus.FIXED, upper = BigFraction.ZERO, lowerStrict = listOf(true))

        val result = ExactContinuation(input).resume()

        assertEquals(ContinuationDecline.CANDIDATE, result.metrics.decline)
        assertNull(result.values)
        assertNull(result.ray)
    }

    @Test
    fun `strict feasibility should retain exact equations across a precision restart`() {
        val huge = BigFraction.ofInteger(BIG_ONE shl 100)
        val input = coupledColumns(huge, lowerStrict = listOf(true, true, false, false))

        val result = ExactContinuation(input).resume()

        val point = assertNotNull(result.values)
        assertTrue(point[0] > BigFraction.ZERO && point[1] > BigFraction.ZERO)
        assertEquals(BigFraction.ONE, huge * point[0] + point[1])
        assertEquals(BigFraction.ONE, point[0] + huge * point[1])
        assertEquals(0, result.metrics.restarts)
    }

    @Test
    fun `higher effort should resume the same feasible tableau`() {
        val n = 4
        val input = ExactContinuationInput(
            List(n) { listOf(it to BigFraction.MINUS_ONE) },
            List(n) { BigFraction.MINUS_ONE },
            List(2 * n) { BigFraction.ZERO },
            List(2 * n) { null },
            List(n) { n + it },
            List(2 * n) { if (it < n) ContinuationStatus.LOWER else ContinuationStatus.BASIC },
        )
        val session = ExactContinuation(input)

        val short = session.resume(ExactContinuationLimits(maxPivots = 2))
        val full = session.resume(ExactContinuationLimits(maxPivots = 4))

        assertEquals(ContinuationDecline.PIVOTS, short.metrics.decline)
        assertTrue(full.metrics.pivots < n)
        assertEquals(0, full.metrics.builds)
        assertEquals(List(n) { BigFraction.ONE }, assertNotNull(full.values).take(n))
        assertEquals(short.metrics.work + full.metrics.work, session.usedWork)
    }

    @Test
    fun `ordered import should keep free upper only and fixed coordinates`() {
        val input = ExactContinuationInput(
            listOf(listOf(0 to BigFraction.ONE), listOf(0 to BigFraction.ONE)),
            listOf(BigFraction.ofLong(-3)),
            listOf(null, null, BigFraction.ZERO),
            listOf(null, BigFraction.ofLong(-2), BigFraction.ZERO),
            listOf(0),
            listOf(ContinuationStatus.BASIC, ContinuationStatus.UPPER, ContinuationStatus.FIXED),
        )

        val result = ExactContinuation(input).resume()

        assertEquals(listOf(0), result.headings)
        assertEquals(listOf(BigFraction.MINUS_ONE, BigFraction.ofLong(-2), BigFraction.ZERO), result.values)
        assertEquals(0, result.metrics.pivots)
    }

    @Test
    fun `dependent target columns should retain a logical complement`() {
        val input = ExactContinuationInput(
            List(2) { listOf(0 to BigFraction.ONE, 1 to BigFraction.ONE) },
            List(2) { BigFraction.ONE },
            List(4) { BigFraction.ZERO },
            List(4) { null },
            listOf(1, 0),
            listOf(
                ContinuationStatus.BASIC,
                ContinuationStatus.BASIC,
                ContinuationStatus.LOWER,
                ContinuationStatus.LOWER,
            ),
        )

        val result = ExactContinuation(input).resume()

        assertNotNull(result.values)
        assertEquals(listOf(1, 3), result.headings)
        assertEquals(BigFraction.ONE, result.values[0] + result.values[1])
    }

    @Test
    fun `oversized rational import should use exact source values`() {
        val large = BigFraction.ofInteger(BIG_ONE shl 180)
        val input = singleColumn(ContinuationStatus.BASIC, ContinuationStatus.FIXED, coefficient = large, lower = null)

        val result = ExactContinuation(input).resume()

        assertEquals(large.reciprocal(), assertNotNull(result.values)[0])
        assertEquals(0, result.metrics.restarts)
    }

    @Test
    fun `resource ceilings should decline without certifying a candidate`() {
        val input = singleColumn(ContinuationStatus.BASIC, ContinuationStatus.LOWER, logicalUpper = null)
        val cases = listOf(
            ExactContinuationLimits(maxRows = 0) to ContinuationDecline.DIMENSION,
            ExactContinuationLimits(maxWork = 0) to ContinuationDecline.WORK,
            ExactContinuationLimits(maxAllocation = 0) to ContinuationDecline.ALLOCATION,
            ExactContinuationLimits(maxTimeNs = 0) to ContinuationDecline.TIME,
        )
        for ((limits, expected) in cases) {
            val result = ExactContinuation(input).resume(limits)

            assertEquals(expected, result.metrics.decline)
            assertNull(result.values)
            assertNull(result.ray)
        }
    }

    @Test
    fun `fixed nonbasics should not repair an impossible row`() {
        val input = singleColumn(ContinuationStatus.FIXED, ContinuationStatus.BASIC, upper = BigFraction.ZERO)

        val result = ExactContinuation(input).resume()

        assertNotNull(result.ray)
        assertNull(result.values)
        assertEquals(0, result.metrics.pivots)
    }

    @Test
    fun `free nonbasics should move in either direction during feasibility`() {
        for (rhs in listOf(BigFraction.ONE, BigFraction.MINUS_ONE)) {
            val input = singleColumn(ContinuationStatus.FREE, ContinuationStatus.BASIC, rhs = rhs, lower = null)

            val result = ExactContinuation(input).resume()

            assertEquals(rhs, assertNotNull(result.values)[0])
        }
    }

    @Test
    fun `fixed width intermediate scalars should respect the configured bit limit`() {
        val h = BigFraction.ofLong(1L shl 20)
        val input = coupledColumns(h)

        for (resumed in listOf(false, true)) {
            val session = ExactContinuation(input)
            if (resumed) assertNotNull(session.resume().values)

            val result = session.resume(ExactContinuationLimits(maxBits = 24))

            assertEquals(ContinuationDecline.BITS, result.metrics.decline)
            assertEquals(if (resumed) ContinuationPhase.INPUT else ContinuationPhase.IMPORT, result.metrics.phase)
            assertNull(result.values)
            assertNull(result.ray)
        }
    }

    @Test
    fun `independent import pivots should solve within a quadratic work budget`() {
        val m = 120
        val two = BigFraction.ofLong(2)
        val input = ExactContinuationInput(
            List(m) { i -> listOf(i to if (i % 2 == 0) BigFraction.ONE else two) },
            List(m) { i -> if (i % 2 == 0) BigFraction.ONE else two },
            List(2 * m) { BigFraction.ZERO },
            List(2 * m) { null },
            List(m) { it },
            List(m) { ContinuationStatus.BASIC } + List(m) { ContinuationStatus.LOWER },
        )

        val result = ExactContinuation(input).resume(ExactContinuationLimits(maxWork = 500_000L))

        val values = assertNotNull(result.values)
        assertEquals(List(m) { BigFraction.ONE }, values.take(m))
        assertEquals(List(m) { BigFraction.ZERO }, values.drop(m))
        assertEquals(List(m) { it }, result.headings)
        assertNull(result.ray)
    }

    @Test
    fun `independent feasibility pivots should solve within a quadratic work budget`() {
        val m = 100
        val input = ExactContinuationInput(
            List(m) { listOf(it to BigFraction.ONE) },
            List(m) { BigFraction.ONE },
            List(2 * m) { BigFraction.ZERO },
            List(m) { null } + List(m) { BigFraction.ZERO },
            List(m) { m + it },
            List(m) { ContinuationStatus.LOWER } + List(m) { ContinuationStatus.BASIC },
        )

        val result = ExactContinuation(input).resume(ExactContinuationLimits(maxWork = 500_000L))

        val values = assertNotNull(result.values)
        assertEquals(List(m) { BigFraction.ONE }, values.take(m))
        assertEquals(List(m) { BigFraction.ZERO }, values.drop(m))
        assertNull(result.ray)
    }

    @Test
    fun `coupled import pivot should detect a conflict induced in another row`() {
        val two = BigFraction.ofLong(2)
        val input = ExactContinuationInput(
            listOf(listOf(0 to two, 1 to BigFraction.ONE)),
            listOf(BigFraction.ofLong(4), BigFraction.ONE),
            listOf(BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO),
            listOf(two, BigFraction.ZERO, null),
            listOf(0, 2),
            listOf(ContinuationStatus.BASIC, ContinuationStatus.FIXED, ContinuationStatus.BASIC),
        )

        val result = ExactContinuation(input).resume()

        assertNull(result.values)
        assertEquals(listOf(BigFraction.of(1L, 2L), BigFraction.MINUS_ONE), assertNotNull(result.ray))
    }

    @Test
    fun `coupled strict pivots and rebind should preserve exact equations and bounds`() {
        val two = BigFraction.ofLong(2)
        val three = BigFraction.ofLong(3)
        val four = BigFraction.ofLong(4)
        val five = BigFraction.ofLong(5)
        val seven = BigFraction.ofLong(7)
        val eleven = BigFraction.ofLong(11)
        val columns = listOf(
            listOf(0 to two, 1 to BigFraction.ONE),
            listOf(0 to BigFraction.ONE, 1 to three),
        )
        val rhs = listOf(seven, eleven)
        val initial = ExactContinuationInput(
            columns,
            rhs,
            listOf(BigFraction.ONE, two, BigFraction.ZERO, BigFraction.ZERO),
            listOf(null, five, null, BigFraction.ZERO),
            listOf(0, 1),
            listOf(
                ContinuationStatus.BASIC,
                ContinuationStatus.BASIC,
                ContinuationStatus.LOWER,
                ContinuationStatus.FIXED,
            ),
            lowerStrict = listOf(true, false, true, false),
        )
        val session = ExactContinuation(initial)

        val first = session.resume()
        val firstPoint = assertNotNull(first.values)
        assertEquals(seven, two * firstPoint[0] + firstPoint[1] + firstPoint[2])
        assertEquals(eleven, firstPoint[0] + three * firstPoint[1] + firstPoint[3])
        assertTrue(firstPoint[0] > BigFraction.ONE)
        assertTrue(firstPoint[1] >= two && firstPoint[1] <= five)
        assertTrue(firstPoint[2] > BigFraction.ZERO)
        assertEquals(BigFraction.ZERO, firstPoint[3])

        val rebound = ExactContinuationInput(
            columns,
            rhs,
            listOf(BigFraction.ofLong(-2), four, BigFraction.ZERO, BigFraction.ZERO),
            listOf(null, five, null, BigFraction.ZERO),
            initial.headings,
            initial.statuses,
            lowerStrict = listOf(false, false, true, false),
        )
        val second = session.resume(replacement = rebound)
        val secondPoint = assertNotNull(second.values)
        assertEquals(seven, two * secondPoint[0] + secondPoint[1] + secondPoint[2])
        assertEquals(eleven, secondPoint[0] + three * secondPoint[1] + secondPoint[3])
        assertTrue(secondPoint[0] >= BigFraction.ofLong(-2))
        assertTrue(secondPoint[1] >= four && secondPoint[1] <= five)
        assertTrue(secondPoint[2] > BigFraction.ZERO)
        assertEquals(BigFraction.ZERO, secondPoint[3])
    }

    @Test
    fun `unit pivot row elimination should charge row copy work proportional to tableau width`() {
        fun importWork(padding: Int, couple: Boolean): Long {
            val col0 = if (couple) listOf(0 to BigFraction.ONE, 1 to BigFraction.ONE) else listOf(0 to BigFraction.ONE)
            val columns = buildList {
                add(col0)
                add(listOf(1 to BigFraction.ONE))
                repeat(padding) { add(emptyList()) }
            }
            val total = columns.size + 2
            val lower = List(total) { BigFraction.ZERO }
            val upper = List(total) { j -> if (j < 2) BigFraction.ofLong(10) else BigFraction.ZERO }
            val statuses = List(total) { j -> if (j < 2) ContinuationStatus.BASIC else ContinuationStatus.FIXED }
            val input = ExactContinuationInput(
                columns,
                listOf(BigFraction.ONE, BigFraction.ofLong(2)),
                lower,
                upper,
                listOf(0, 1),
                statuses,
            )
            val result = ExactContinuation(input).resume()
            assertNotNull(result.values)
            return assertNotNull(result.metrics.workByPhase[ContinuationPhase.IMPORT])
        }

        val narrowDelta = importWork(padding = 0, couple = true) - importWork(padding = 0, couple = false)
        val wideDelta = importWork(padding = 64, couple = true) - importWork(padding = 64, couple = false)

        assertTrue(wideDelta > narrowDelta)
    }

    @Test
    fun `negated unit pivot scaling should charge fraction allocation for wide entries`() {
        val small = BigFraction.ofLong(2)
        val wide = BigFraction.ofInteger(BIG_ONE shl 200)

        fun scaleImportAlloc(entry: BigFraction): Long {
            val input = ExactContinuationInput(
                listOf(listOf(0 to BigFraction.MINUS_ONE), listOf(0 to entry)),
                listOf(BigFraction.ZERO),
                listOf(BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO),
                listOf(BigFraction.ofLong(10), BigFraction.ZERO, BigFraction.ZERO),
                listOf(0),
                listOf(ContinuationStatus.BASIC, ContinuationStatus.FIXED, ContinuationStatus.FIXED),
            )
            val result = ExactContinuation(input).resume()
            assertNotNull(result.values)
            return assertNotNull(result.metrics.allocationByPhase[ContinuationPhase.IMPORT])
        }

        assertTrue(scaleImportAlloc(wide) > scaleImportAlloc(small))
    }

    @Test
    fun `unit pivot row elimination should charge fraction allocation for wide negated entries`() {
        val small = BigFraction.ofLong(2)
        val wide = BigFraction.ofInteger(BIG_ONE shl 200)

        fun eliminateImportAlloc(factor: BigFraction, entry: BigFraction): Long {
            val input = ExactContinuationInput(
                listOf(
                    listOf(0 to BigFraction.ONE, 1 to factor),
                    listOf(1 to BigFraction.ONE),
                    listOf(0 to entry),
                ),
                listOf(BigFraction.ZERO, BigFraction.ZERO),
                List(5) { BigFraction.ZERO },
                listOf(
                    BigFraction.ofLong(10),
                    BigFraction.ofLong(10),
                    BigFraction.ZERO,
                    BigFraction.ZERO,
                    BigFraction.ZERO,
                ),
                listOf(0, 1),
                listOf(
                    ContinuationStatus.BASIC,
                    ContinuationStatus.BASIC,
                    ContinuationStatus.FIXED,
                    ContinuationStatus.FIXED,
                    ContinuationStatus.FIXED,
                ),
            )
            val result = ExactContinuation(input).resume()
            assertNotNull(result.values)
            return assertNotNull(result.metrics.allocationByPhase[ContinuationPhase.IMPORT])
        }

        for (factor in listOf(BigFraction.ONE, BigFraction.MINUS_ONE)) {
            assertTrue(eliminateImportAlloc(factor, wide) > eliminateImportAlloc(factor, small))
        }
    }

    @Test
    fun `rebind after an early import conflict should preserve imported pivots across siblings`() {
        val initial = earlyConflictInput()
        val session = ExactContinuation(initial)
        val expectedRay = listOf(BigFraction.of(1L, 2L), BigFraction.MINUS_ONE, BigFraction.ZERO)

        val first = session.resume()
        assertNull(first.values)
        assertEquals(expectedRay, assertNotNull(first.ray))
        assertTrue(first.metrics.builds > 0)
        assertTrue(first.metrics.imports > 0)
        assertTrue(session.canRebind)

        val tighter = session.resumeBounds(
            ExactContinuationBoundUpdate(
                lower = listOf(BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ONE, BigFraction.ZERO),
                upper = initial.upper,
            ),
        )
        assertNull(tighter.values)
        assertEquals(expectedRay, assertNotNull(tighter.ray))
        assertEquals(0, tighter.metrics.builds)
        assertEquals(0, tighter.metrics.imports)

        val feasibleLower = listOf(
            BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ofLong(-2), BigFraction.ZERO,
        )
        val fresh = ExactContinuation(
            ExactContinuationInput(
                initial.columns, initial.rhs, feasibleLower, initial.upper, initial.headings, initial.statuses,
            ),
        ).resume()
        val feasible = session.resumeBounds(ExactContinuationBoundUpdate(lower = feasibleLower, upper = initial.upper))
        assertNull(feasible.ray)
        assertEquals(0, feasible.metrics.builds)
        assertTrue(feasible.metrics.imports < fresh.metrics.imports)
        val expectedPoint = listOf(
            BigFraction.ofLong(2),
            BigFraction.ofLong(3),
            BigFraction.ZERO,
            BigFraction.MINUS_ONE,
            BigFraction.ZERO,
        )
        assertEquals(expectedPoint, feasible.values)
    }

    @Test
    fun `rebind with a changed target basis during an unfinished import should stay consistent`() {
        val initial = earlyConflictInput()
        val session = ExactContinuation(initial)
        assertNotNull(session.resume().ray)

        val retargeted = ExactContinuationInput(
            columns = initial.columns,
            rhs = initial.rhs,
            lower = listOf(
                BigFraction.ZERO, BigFraction.ZERO, BigFraction.ZERO, BigFraction.ofLong(-2), BigFraction.ZERO,
            ),
            upper = initial.upper,
            headings = listOf(1, 0, 3),
            statuses = initial.statuses,
        )
        val result = session.resume(replacement = retargeted)

        assertNull(result.ray)
        assertEquals(0, result.metrics.builds)
        val expectedPoint = listOf(
            BigFraction.ofLong(2),
            BigFraction.ofLong(3),
            BigFraction.ZERO,
            BigFraction.MINUS_ONE,
            BigFraction.ZERO,
        )
        assertEquals(expectedPoint, result.values)
    }

    private fun earlyConflictInput() = ExactContinuationInput(
        columns = listOf(
            listOf(0 to BigFraction.ofLong(2), 1 to BigFraction.ONE),
            listOf(2 to BigFraction.ONE),
        ),
        rhs = listOf(BigFraction.ofLong(4), BigFraction.ONE, BigFraction.ofLong(3)),
        lower = List(5) { BigFraction.ZERO },
        upper = listOf(BigFraction.ofLong(10), BigFraction.ofLong(10), BigFraction.ZERO, null, BigFraction.ZERO),
        headings = listOf(0, 3, 1),
        statuses = listOf(
            ContinuationStatus.BASIC,
            ContinuationStatus.BASIC,
            ContinuationStatus.FIXED,
            ContinuationStatus.BASIC,
            ContinuationStatus.FIXED,
        ),
    )

    private fun singleColumn(
        column: ContinuationStatus,
        logical: ContinuationStatus,
        coefficient: BigFraction = BigFraction.ONE,
        rhs: BigFraction = BigFraction.ONE,
        lower: BigFraction? = BigFraction.ZERO,
        upper: BigFraction? = null,
        logicalUpper: BigFraction? = BigFraction.ZERO,
    ) = ExactContinuationInput(
        listOf(listOf(0 to coefficient)),
        listOf(rhs),
        listOf(lower, BigFraction.ZERO),
        listOf(upper, logicalUpper),
        listOf(if (column == ContinuationStatus.BASIC) 0 else 1),
        listOf(column, logical),
    )

    private fun emptyColumn(
        status: ContinuationStatus,
        lower: BigFraction? = BigFraction.ZERO,
        upper: BigFraction? = BigFraction.ONE,
        lowerStrict: List<Boolean> = emptyList(),
        upperStrict: List<Boolean> = emptyList(),
    ) = ExactContinuationInput(
        listOf(emptyList()),
        emptyList(),
        listOf(lower),
        listOf(upper),
        emptyList(),
        listOf(status),
        lowerStrict,
        upperStrict,
    )

    private fun coupledColumns(
        diagonal: BigFraction,
        lowerStrict: List<Boolean> = emptyList(),
    ) = ExactContinuationInput(
        listOf(listOf(0 to diagonal, 1 to BigFraction.ONE), listOf(0 to BigFraction.ONE, 1 to diagonal)),
        List(2) { BigFraction.ONE },
        List(4) { BigFraction.ZERO },
        listOf(null, null, BigFraction.ZERO, BigFraction.ZERO),
        listOf(0, 1),
        List(2) { ContinuationStatus.BASIC } + List(2) { ContinuationStatus.FIXED },
        lowerStrict,
    )
}
