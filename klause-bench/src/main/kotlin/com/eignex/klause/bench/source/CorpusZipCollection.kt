package com.eignex.klause.bench.source

import org.apache.commons.compress.archivers.zip.ZipFile
import org.apache.commons.compress.compressors.bzip2.BZip2CompressorInputStream
import org.tukaani.xz.XZInputStream
import java.io.File
import java.net.URI
import java.nio.file.Files
import java.util.zip.CRC32
import java.util.zip.CheckedInputStream
import java.util.zip.GZIPInputStream

internal class CorpusZipCollection(
    private val uri: URI,
    private val extension: String,
    private val maxFileBytes: Long?,
    private val downloads: CorpusDownload,
    private val subDir: String = "",
    private val alwaysInclude: Set<String> = emptySet(),
) {
    private data class Member(val path: String, val bytes: Long, val compressedBytes: Long, val crc: Long)

    private val members: Map<String, Member> by lazy {
        val prefix = if (subDir.isEmpty()) "" else "${subDir.trimEnd('/')}/"
        archive { zip ->
            val result = LinkedHashMap<String, Member>()
            for (entry in zip.entries.asSequence()) {
                require(entry.name.split('/').none { it == ".." } && !entry.name.startsWith('/') && '\\' !in entry.name)
                if (entry.isDirectory) continue
                if (prefix.isNotEmpty() && !entry.name.startsWith(prefix)) continue
                val plain = stripCompressionSuffix(entry.name)
                if (!plain.endsWith(".$extension")) continue
                val overCap = maxFileBytes != null && entry.size !in 0..maxFileBytes
                if (overCap && plain !in alwaysInclude) continue
                require(!entry.isUnixSymlink && zip.canReadEntryData(entry))
                val path = plain + CorpusFiles.SUFFIX
                val compressed = if (entry.compressedSize >= 0L) entry.compressedSize else entry.size
                require(result.put(path, Member(entry.name, entry.size, compressed, entry.crc)) == null) {
                    "ZIP contains ambiguous instance paths: $plain"
                }
            }
            require(result.isNotEmpty()) { "ZIP contains no eligible .$extension instances" }
            result
        }
    }

    val paths: List<String> get() = members.keys.toList()

    fun fetch(path: String, directory: File): File {
        val storedPath = CorpusFiles.plainPath(path) + CorpusFiles.SUFFIX
        val member = requireNotNull(members[storedPath]) { "instance '$path' absent from ZIP collection" }
        val plain = directory.resolve(CorpusFiles.plainPath(storedPath))
        Files.createDirectories(plain.toPath().parent)
        val limit = maxOf(DEFAULT_RANGE_LIMIT, member.compressedBytes + RANGE_OVERHEAD)
        try {
            archive(limit) { zip ->
                val entry = requireNotNull(zip.getEntry(member.path))
                require(
                    entry.size == member.bytes && entry.crc == member.crc &&
                        !entry.isUnixSymlink && zip.canReadEntryData(entry),
                ) {
                    "ZIP member changed after discovery"
                }
                val checksum = CRC32()
                CheckedInputStream(zip.getInputStream(entry), checksum).use { packed ->
                    val input = when {
                        member.path.endsWith(".gz") -> GZIPInputStream(packed)
                        member.path.endsWith(".bz2") -> BZip2CompressorInputStream(packed)
                        member.path.endsWith(".xz") -> XZInputStream(packed)
                        else -> packed
                    }
                    input.use { source -> plain.outputStream().use { source.copyTo(it) } }
                }
                require(checksum.value == member.crc) { "ZIP member checksum mismatch: ${member.path}" }
            }
            return CorpusFiles.compress(plain)
        } finally {
            plain.delete()
        }
    }

    private fun stripCompressionSuffix(name: String): String = when {
        name.endsWith(".gz") -> name.removeSuffix(".gz")
        name.endsWith(".bz2") -> name.removeSuffix(".bz2")
        name.endsWith(".xz") -> name.removeSuffix(".xz")
        else -> name
    }

    private fun <T> archive(limit: Long = DEFAULT_RANGE_LIMIT, read: (ZipFile) -> T): T =
        CorpusRangeChannel(uri, downloads, limit).use { channel ->
            ZipFile.builder().setSeekableByteChannel(channel).setIgnoreLocalFileHeader(true).get().use { zip ->
                read(zip).also { println("[corpus] ${channel.receipt()}") }
            }
        }

    private companion object {
        const val DEFAULT_RANGE_LIMIT = 32L * 1024 * 1024
        const val RANGE_OVERHEAD = 4L * 1024 * 1024
    }
}
