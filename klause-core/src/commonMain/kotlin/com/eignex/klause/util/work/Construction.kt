package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
suspend fun SequenceScope<Unit>.constructionIntArray(size: Int, value: (Int) -> Int): IntArray {
    val out = IntArray(size)
    yield(Unit)
    for (i in out.indices) {
        out[i] = value(i)
        if ((i + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
    }
    return out
}

@InternalKlauseApi
suspend fun SequenceScope<Unit>.constructionLongArray(size: Int, value: (Int) -> Long): LongArray {
    val out = LongArray(size)
    yield(Unit)
    for (i in out.indices) {
        out[i] = value(i)
        if ((i + 1) % CONSTRUCTION_BATCH_SIZE == 0) yield(Unit)
    }
    return out
}
