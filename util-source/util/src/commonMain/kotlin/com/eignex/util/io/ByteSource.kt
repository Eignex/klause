package com.eignex.util.io

/**
 * A forward-only byte source whose chunks may end at any byte boundary.
 * The caller owns the source and closes it, including after early termination.
 */
interface ByteSource : AutoCloseable {
    /** The next nonempty, caller-owned byte array, or null once the input is exhausted. */
    fun next(): ByteArray?

    /** Release resources. Repeated calls are harmless; subsequent [next] calls return null. */
    override fun close()
}
