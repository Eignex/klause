package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.io.CharSource

@InternalKlauseApi
class ChunkedCharSource(chunks: List<String>) : CharSource {
    private val chunk = chunks.iterator()
    private var closed = false

    override fun next(): String? {
        if (closed) return null
        while (chunk.hasNext()) {
            val next = chunk.next()
            if (next.isNotEmpty()) return next
        }
        return null
    }

    override fun close() {
        closed = true
    }
}

// Lands a chunk boundary between every pair of characters.
@InternalKlauseApi
fun perCharSource(text: String): CharSource = ChunkedCharSource(text.map { it.toString() })
