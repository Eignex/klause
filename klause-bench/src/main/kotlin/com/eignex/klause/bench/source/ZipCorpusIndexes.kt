package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.ExternalCollections
import org.apache.commons.compress.compressors.bzip2.BZip2CompressorInputStream
import org.tukaani.xz.XZInputStream
import java.io.File
import java.net.URI
import java.nio.file.Files
import java.security.MessageDigest
import java.util.HexFormat
import java.util.zip.CRC32
import java.util.zip.CheckedInputStream
import java.util.zip.GZIPInputStream
import java.util.zip.ZipEntry
import java.util.zip.ZipFile

internal object ZipCorpusIndexes {
    @JvmStatic
    fun main(args: Array<String>) {
        val collection = listOf(
            ExternalCollections.miplib2017,
            ExternalCollections.maxsatExactWeighted,
            ExternalCollections.maxsatExactUnweighted,
        ).single { it.id == args.single() }
        val workspace = CorpusFetcher.workspaceRoot()
        val output = File(requireNotNull(System.getenv("OUT")))
        val prior = requireNotNull(CommittedCorpusIndexes.load(collection.id, workspace))
        val wanted = prior.files.map { CorpusFiles.plainPath(it.path) }.toSet()
        val scratch = Files.createTempFile(output.toPath().parent, "corpus-index-", ".zip").toFile()
        try {
            CorpusDownload().fetch(URI(collection.url), scratch)
            ZipFile(scratch).use { archive ->
                val entries = archive.entries().asSequence().filterNot(ZipEntry::isDirectory)
                    .groupBy { plainPath(it.name) }
                val decoded = wanted.sorted().map { path ->
                    val entry = requireNotNull(entries[path]?.singleOrNull()) { "Missing or ambiguous source $path" }
                    decodedEntry(archive, entry, path)
                }
                CommittedCorpusIndexes.write(CorpusIndex(collection.id, decoded), output)
                System.err.println("indexed ${decoded.size} members in ${collection.id}")
            }
        } finally {
            scratch.delete()
        }
    }

    private fun plainPath(name: String): String = name.removeSuffix(".gz").removeSuffix(".bz2").removeSuffix(".xz")

    private fun decodedEntry(archive: ZipFile, entry: ZipEntry, path: String): CorpusIndex.Entry {
        val checksum = CRC32()
        val digest = MessageDigest.getInstance("SHA-256")
        var bytes = 0L
        CheckedInputStream(archive.getInputStream(entry), checksum).use { packed ->
            val source = when {
                entry.name.endsWith(".gz") -> GZIPInputStream(packed)

                entry.name.endsWith(".bz2") -> BZip2CompressorInputStream(packed, true)

                entry.name.endsWith(".xz") -> XZInputStream(packed)

                else -> packed
            }
            source.use { input ->
                val buffer = ByteArray(64 * 1024)
                while (true) {
                    val count = input.read(buffer)
                    if (count < 0) break
                    digest.update(buffer, 0, count)
                    bytes += count
                }
            }
        }
        require(checksum.value == entry.crc) { "ZIP member checksum mismatch: ${entry.name}" }
        return CorpusIndex.Entry(path, HexFormat.of().formatHex(digest.digest()), bytes)
    }
}
