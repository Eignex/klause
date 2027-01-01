package com.eignex.klause

import java.util.concurrent.CyclicBarrier
import java.util.concurrent.FutureTask
import kotlin.concurrent.thread

internal fun runArms(arms: Int = 4, body: (Int) -> Unit) {
    val barrier = CyclicBarrier(arms)
    val workers = List(arms) { arm ->
        FutureTask {
            barrier.await()
            body(arm)
        }.also { task -> thread { task.run() } }
    }
    workers.forEach { it.get() }
}
