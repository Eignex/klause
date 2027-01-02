package com.eignex.klause.presolve

import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.work.ArithmeticExecution
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class PresolveBudgetTest {
    @Test
    fun `phase wrapping should enforce the cap when an outer predicate masks its slice`() {
        val budget = PresolveBudget(10)
        val masked = budget.slice(2) and ExecutionControl { false }
        val stop = budget.orSpent(masked)

        budget.charge(10)

        assertTrue(stop())
    }

    @Test
    fun `boolean conjunction should not mask exhaustion of a containing slice`() {
        val budget = PresolveBudget(100)
        val control = (budget.slice(80) or budget.slice(10)) and ExecutionControl { false }
        val execution = ArithmeticExecution(control) { error("allowance") }

        assertFailsWith<IllegalStateException> {
            execution.operation { repeat(10) { execution.step() } }
        }

        assertEquals(10L, budget.spent())
    }

    @Test
    fun `held slice credit should not establish permanent exhaustion`() {
        val budget = PresolveBudget(100)
        val source = assertNotNull((budget.slice(80) or budget.slice(10)).admission)
        val granted = assertNotNull(source.reserve(100))

        assertNull(source.reserve(1))

        assertFalse(source.exhausted)
        granted.settle(0)
        assertEquals(10, assertNotNull(source.reserve(100)).capacity)
    }

    @Test
    fun `a composed slice should admit only its tightest remaining credit`() {
        val budget = PresolveBudget(100)
        val containing = budget.slice(80)
        val limited = containing or budget.slice(10)
        val source = assertNotNull(limited.admission)

        val credit = assertNotNull(source.reserve(100))
        credit.settle(credit.capacity)

        assertEquals(10, credit.capacity)
        assertEquals(10L, budget.spent())
        assertSame(containing.accounting, limited.accounting)
        assertFalse(containing())
        assertTrue(limited())
    }

    @Test
    fun `slice admission should return unused credit without renewing its allowance`() {
        val budget = PresolveBudget(11)
        val source = assertNotNull(budget.slice(7).admission)
        val first = assertNotNull(source.reserve(10))
        assertEquals(7, first.capacity)
        assertNull(source.reserve(1))

        first.settle(3)
        val remaining = assertNotNull(source.reserve(10))
        remaining.settle(remaining.capacity)

        assertEquals(4, remaining.capacity)
        assertEquals(7L, budget.spent())
        assertTrue(source.exhausted)
    }

    @Test
    fun `direct stop observation should reuse only its owning budget token`() {
        val budget = PresolveBudget(100)
        val other = PresolveBudget(100)
        val token = budget.observeStops(ExecutionControl { true })
        val first = PresolveInvocation("first", PresolveLane.SOURCE, PresolveSizeStats(0, 0, 0))
        val second = PresolveInvocation("second", PresolveLane.SOURCE, PresolveSizeStats(0, 0, 0))
        budget.activeInvocation = first
        assertTrue(budget.observeStops(token)())
        assertTrue(first.interrupted)
        first.interrupted = false
        budget.activeInvocation = second
        other.activeInvocation = first

        assertSame(token, budget.observeStops(token))
        assertTrue(other.observeStops(token)())
        assertTrue(first.interrupted)
        assertTrue(second.interrupted)
    }

    @Test
    fun `stop observation should forward the deadline meter and ordered predicates`() {
        val budget = PresolveBudget(100)
        val deadline = TestTimeSource().markNow() + 10.seconds
        var work = 0L
        var laterCalls = 0
        val meter = WorkMeter { work += it }
        val token = object : ExecutionControl() {
            override fun isCancelled(): Boolean = true
            override fun deadline() = deadline
            override val accounting get() = meter
        } or ExecutionControl {
            laterCalls++
            false
        }
        val observed = budget.observeStops(budget.observeStops(token))

        observed.charge(7L)

        assertTrue(observed())
        assertEquals(0, laterCalls)
        assertEquals(deadline, observed.deadline())
        assertSame(meter, observed.accounting)
        assertEquals(7L, work)
        assertEquals(0L, budget.spent())
    }

    @Test
    fun `an unspent share should be left in the pool for the next slice`() {
        val budget = PresolveBudget(1000)
        val first = budget.slice(500)
        budget.charge(100)
        assertFalse(first())

        val second = budget.slice(budget.remaining())
        budget.charge(800)
        assertFalse(second(), "the second slice was taken from the full 900 that was left")
        budget.charge(100)
        assertTrue(second())
    }

    @Test
    fun `sourceCovers should reject unmeasured finite match when a later source pass changed occurrences`() {
        val budget = PresolveBudget(1_000L)
        budget.observe(
            PresolvePass.SUBSUME_CLAUSES,
            PresolveLane.SOURCE,
            { PresolveSizeStats(2, 3, 0, occurrences = 6L) },
        ) { inv ->
            inv?.outputOccurrences = 6L
            inv?.outcome = PresolveInvocationOutcome.COMPLETE_MISS
        }
        assertTrue(
            budget.sourceCovers(
                PresolvePass.SUBSUME_CLAUSES,
                PresolveSizeStats(2, 3, 0),
                allowUnmeasuredOccurrences = true,
            ),
        )
        budget.observe(
            PresolvePass.STRENGTHEN_COEFFICIENTS,
            PresolveLane.SOURCE,
            { PresolveSizeStats(2, 3, 0, occurrences = 6L) },
        ) { inv ->
            inv?.outputOccurrences = 5L
            inv?.outcome = PresolveInvocationOutcome.CHANGED
        }
        assertFalse(
            budget.sourceCovers(
                PresolvePass.SUBSUME_CLAUSES,
                PresolveSizeStats(2, 3, 0),
                allowUnmeasuredOccurrences = true,
            ),
        )
    }

    @Test
    fun `sourceCovers should skip finite rerun after work-interrupted source run within cooldown margin`() {
        val budget = PresolveBudget(1_000L)
        fun recordInterrupted(work: Long) = budget.observe(
            PresolvePass.DUAL_FIX, PresolveLane.SOURCE, { PresolveSizeStats(100, 100, 0, occurrences = 200L) },
        ) { inv ->
            inv?.outputOccurrences = 200L
            inv?.interrupted = true
            if (work > 0L) budget.charge(work)
        }
        val pass = PresolvePass.DUAL_FIX
        recordInterrupted(0L)
        assertFalse(budget.sourceCovers(pass, PresolveSizeStats(100, 100, 0, occurrences = 200L)))

        recordInterrupted(50L)
        assertTrue(budget.sourceCovers(pass, PresolveSizeStats(99, 100, 0, occurrences = 199L)))
        assertTrue(budget.sourceCovers(pass, PresolveSizeStats(100, 100, 0), allowUnmeasuredOccurrences = true))
        assertFalse(budget.sourceCovers(pass, PresolveSizeStats(40, 100, 0, occurrences = 200L)))
    }

    @Test
    fun `passSlice should enforce per-pass caps while presolve-work-limit overrides only the outer safety limit`() {
        val tuning = PresolveTuning.DEFAULT.copy(
            outerSafetyMinWork = 150L,
            outerSafetyMaxWork = 300L,
            outerSafetyEntriesMultiplier = 10L,
        )
        val automatic = PresolveBudget()
        automatic.armOuterSafetyLimit(entries = 10L, effortScale = 1.0, tuning = tuning)
        val autoFirst = automatic.passSlice(100L, ExecutionControl.Never)
        automatic.charge(100L)
        assertTrue(autoFirst())
        assertFalse(automatic.outerSafetyExhausted())
        val autoSecond = automatic.passSlice(100L, ExecutionControl.Never)
        automatic.charge(50L)
        assertTrue(autoSecond())
        assertTrue(automatic.outerSafetyExhausted())

        val unlimited = PresolveBudget.unlimited()
        unlimited.armOuterSafetyLimit(entries = 10L, effortScale = 1.0, tuning = tuning)
        val unlimitedFirst = unlimited.passSlice(100L, ExecutionControl.Never)
        unlimited.charge(100L)
        assertTrue(unlimitedFirst())
        assertFalse(unlimited.outerSafetyExhausted())
        val unlimitedSecond = unlimited.passSlice(100L, ExecutionControl.Never)
        unlimited.charge(99L)
        assertFalse(unlimitedSecond())

        val largeExplicit = PresolveBudget(500L)
        val largeSlice = largeExplicit.passSlice(100L, ExecutionControl.Never)
        largeExplicit.charge(100L)
        assertTrue(largeSlice())
        assertFalse(largeExplicit.outerSafetyExhausted())
        assertEquals(400L, largeExplicit.remaining())
    }
}
