package com.eignex.klause.bench.metric

import org.junit.jupiter.api.io.TempDir
import java.io.File
import java.io.IOException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class SourceDecoderTest {
    @Test
    fun `decoder identity binds the selected executable bytes without running it`(@TempDir root: File) {
        val executable = root.resolve("zstd").apply {
            writeBytes(byteArrayOf())
            setExecutable(true)
        }

        val identity = SourceDecoder.capture({}, root.path)

        assertEquals(executable.canonicalPath, identity["sourceDecoderExecutable"])
        assertEquals("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            identity["sourceDecoderSha256"])
    }

    @Test
    fun `missing decoder fails instead of using an unidentified command`(@TempDir root: File) {
        assertFailsWith<IOException> { SourceDecoder.capture({}, root.path) }
    }
}
