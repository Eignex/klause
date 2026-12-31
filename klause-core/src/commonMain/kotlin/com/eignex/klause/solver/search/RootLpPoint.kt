@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

/**
 * Snapshot of a root LP relaxation's primal values mapped back to source variable indices, shared from LP-bounding
 * arms to local-search and ALNS arms for warm-starting and RINS variable fixing.
 */
@InternalKlauseApi
class RootLpPoint(
    val boolValues: DoubleArray,
    val intValues: DoubleArray,
    val realValues: DoubleArray,
    val boolKnown: BooleanArray,
    val intKnown: BooleanArray,
    val realKnown: BooleanArray,
)

/** Lock-free single-slot exchange for the latest root LP relaxation primal point in one portfolio. */
@InternalKlauseApi
class SharedRootLpPoint {
    private val slot = AtomicReference<RootLpPoint?>(null)

    fun publish(point: RootLpPoint) {
        slot.store(point)
    }

    fun latest(): RootLpPoint? = slot.load()
}
