@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.util

import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi

internal class PreparationStop(private val parent: ExecutionControl) : ExecutionControl(parent) {
    override val containingStop get() = parent
    private val stopped = AtomicBoolean(false)

    override fun isCancelled(): Boolean {
        if (stopped.load()) return true
        if (parent()) stopped.store(true)
        return stopped.load()
    }
}
