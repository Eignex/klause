package com.eignex.klause.localsearch.factor.table.internals

import com.eignex.klause.factor.table.internals.ExtensionalSupportIndex
import com.eignex.klause.factor.table.internals.TableGroupCache
import com.eignex.klause.localsearch.LocalSearchStepBatch

internal suspend fun SequenceScope<Unit>.supportsSteps(
    cache: TableGroupCache,
    batch: LocalSearchStepBatch,
): ExtensionalSupportIndex? = cache.supportsWith {
    if (cache.isPrepared) {
        false
    } else {
        if (batch.isFull()) yield(Unit)
        true
    }
}
