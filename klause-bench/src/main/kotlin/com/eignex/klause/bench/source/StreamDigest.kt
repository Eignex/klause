package com.eignex.klause.bench.source

import java.io.InputStream
import java.security.MessageDigest
import java.util.HexFormat

private const val DIGEST_BUFFER_BYTES = 1 shl 16

internal class StreamDigest(val hash: ByteArray, val bytes: Long) {
    val hex: String get() = HexFormat.of().formatHex(hash)
}

// Callers choose stored or decoded bytes by opening the stream and own its lifetime.
internal fun InputStream.sha256Digest(
    bufferSize: Int = DIGEST_BUFFER_BYTES,
    checkActive: () -> Unit = {},
): StreamDigest {
    val digest = MessageDigest.getInstance("SHA-256")
    val bytes = updateDigest(digest, bufferSize, checkActive)
    return StreamDigest(digest.digest(), bytes)
}

internal fun InputStream.updateDigest(
    digest: MessageDigest,
    bufferSize: Int = DIGEST_BUFFER_BYTES,
    checkActive: () -> Unit = {},
): Long {
    require(bufferSize > 0)
    val buffer = ByteArray(bufferSize)
    var bytes = 0L
    while (true) {
        checkActive()
        val count = read(buffer)
        checkActive()
        if (count < 0) return bytes
        digest.update(buffer, 0, count)
        bytes += count
    }
}
