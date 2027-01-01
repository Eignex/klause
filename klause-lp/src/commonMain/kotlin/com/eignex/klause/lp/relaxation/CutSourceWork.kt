package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.runFinally

@InternalKlauseApi
class CutSourceWork(val structural: Long, val exact: Long)

@InternalKlauseApi
class CutSourceWorkMeter {
    private var structural = 0L
    private var exact = 0L

    fun structural(count: Long = 1L) {
        structural += count
    }

    fun exact(count: Long = 1L) {
        exact += count
    }

    fun add(work: CutSourceWork) {
        structural(work.structural)
        exact(work.exact)
    }

    fun report(onWork: ((CutSourceWork) -> Unit)?) {
        if (structural != 0L || exact != 0L) onWork?.invoke(CutSourceWork(structural, exact))
    }
}

// Reporting cannot replace a source-binding failure.
@InternalKlauseApi
inline fun <T> measureCutSourceWork(
    noinline onWork: ((CutSourceWork) -> Unit)?,
    action: (CutSourceWorkMeter) -> T,
): T {
    val work = CutSourceWorkMeter()
    return runFinally({ work.report(onWork) }) { action(work) }
}
