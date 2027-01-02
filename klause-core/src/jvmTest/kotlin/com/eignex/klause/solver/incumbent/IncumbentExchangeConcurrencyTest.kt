package com.eignex.klause.solver.incumbent

import com.eignex.klause.runArms
import java.util.concurrent.ConcurrentLinkedQueue
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class IncumbentExchangeConcurrencyTest {

    private val perArm = 200

    @Test
    fun `concurrent publishers should each install a distinct version`() {
        val exchange = IncumbentExchange.minimizing<Int>()
        val installed = ConcurrentLinkedQueue<Long>()
        runArms { arm -> publishDescending(exchange, arm) { installed += it.incumbent.version } }
        assertEquals(installed.size, installed.toSet().size)
        assertEquals(installed.max(), exchange.current()?.version)
    }

    @Test
    fun `concurrent publishers should converge on the best offer`() {
        val exchange = IncumbentExchange.minimizing<Int>()
        runArms { arm -> publishDescending(exchange, arm) {} }
        assertEquals(1.0, exchange.current()?.objective)
    }

    @Test
    fun `incumbent assignment should always match its objective`() {
        val exchange = IncumbentExchange.minimizing<Int>()
        runArms { arm ->
            publishDescending(exchange, arm) {}
            val standing = assertNotNull(exchange.current())
            assertEquals(standing.assignment.toDouble(), standing.objective)
        }
    }

    private fun publishDescending(
        exchange: IncumbentExchange<Int, Double>,
        arm: Int,
        onInstalled: (Publication.Installed<Int, Double>) -> Unit,
    ) {
        for (step in perArm downTo 1) {
            val value = arm * perArm + step
            val publication = exchange.offer(value, value.toDouble())
            if (publication is Publication.Installed) onInstalled(publication)
        }
        val last = exchange.offer(1, 1.0)
        if (last is Publication.Installed) onInstalled(last)
    }
}
