package com.eignex.klause.util

@Suppress("TooGenericExceptionCaught") // A child must be closed on every exit while preserving the primary failure.
internal class RetainedArithmeticCursor<T : Any>(
    prepare: ((AutoCloseable?) -> Unit) -> Iterator<T?>,
) : Iterator<T?>, AutoCloseable {
    private var child: AutoCloseable? = null
    private var stages: Iterator<T?>? = prepare(::own)

    override fun hasNext(): Boolean = stages != null

    fun finish(): T {
        while (true) next()?.let { return it }
    }

    override fun next(): T? {
        val cursor = stages ?: throw NoSuchElementException("arithmetic cursor is closed")
        return try {
            cursor.next().also { if (it != null) close() }
        } catch (failure: Throwable) {
            failure.suppressing { close() }
            throw failure
        }
    }

    private fun own(next: AutoCloseable?) {
        val previous = child
        if (next === previous) return
        child = next
        previous?.close()
    }

    override fun close() {
        stages = null
        own(null)
    }
}

// Runs `child` to its result inside a cursor being prepared, which owns it until then and passes its pauses on.
internal suspend inline fun <T, R : Any> SequenceScope<T?>.resumeOwned(
    child: RetainedArithmeticCursor<R>,
    own: (AutoCloseable?) -> Unit,
): R {
    own(child)
    while (true) {
        val result = child.next()
        if (result != null) {
            own(null)
            return result
        }
        yield(null)
    }
}
