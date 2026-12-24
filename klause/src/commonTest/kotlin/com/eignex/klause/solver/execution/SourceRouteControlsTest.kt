package com.eignex.klause.solver.execution

import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class SourceRouteControlsTest {
    @Test
    fun `source binding should retain a shared live deadline when it is rearmed`() {
        val clock = TestTimeSource()
        var current = ExecutionControl.until(clock.markNow() + 1.seconds)
        val later = ExecutionControl.until(clock.markNow() + 3.seconds)
        val stop = object : ExecutionControl() {
            override fun isCancelled() = current()
            override fun deadline() = current.deadline()
        }
        val source = admitSmt("(declare-const x Real) (declare-const y Real) (assert (<= (+ x y) 1))").source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED, cancellation = stop)
        val params = TheoryParams(timeout = stop).boundTo(invocation)

        current = later
        clock += 2.seconds

        assertFalse(params.timeout())
    }

    @Test
    fun `source binding should retain an independent earlier timeout`() {
        val clock = TestTimeSource()
        val stop = ExecutionControl.until(clock.markNow() + 3.seconds)
        val source = admitSmt("(declare-const x Real) (declare-const y Real) (assert (<= (+ x y) 1))").source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED, cancellation = stop)
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 1.seconds)).boundTo(invocation)

        clock += 2.seconds

        assertTrue(params.timeout())
    }
}
