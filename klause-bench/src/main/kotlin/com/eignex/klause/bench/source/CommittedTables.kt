package com.eignex.klause.bench.source

import java.io.File
import java.nio.file.Files
import java.util.concurrent.ConcurrentHashMap
import java.util.zip.GZIPInputStream
import java.util.zip.GZIPOutputStream

// One `<directory>/<id>.tsv.gz` per collection: a header line, then one line of tab-separated fields per file.
internal class CommittedTables<T : Any>(private val directory: String) {
    private data class CacheKey(val path: String, val modified: Long, val bytes: Long)

    private val cache = ConcurrentHashMap<CacheKey, T>()

    fun load(id: String, workspace: File?, parse: (header: String?, rows: List<List<String>>) -> T): T? {
        val file = workspace?.let { file(it, id) }?.takeIf { it.isFile } ?: return null
        return cache.computeIfAbsent(CacheKey(cachePath(file), file.lastModified(), file.length())) {
            val lines = GZIPInputStream(file.inputStream()).bufferedReader().use { reader -> reader.readLines() }
            val rows = lines.drop(1).filter { line -> line.isNotEmpty() }.map { line -> line.split('\t') }
            parse(lines.firstOrNull(), rows)
        }
    }

    fun write(id: String, workspace: File, header: String, rows: List<String>) {
        val target = file(workspace, id)
        CorpusFiles.replace(target, ".$id.") { pending ->
            GZIPOutputStream(Files.newOutputStream(pending)).bufferedWriter().use { out ->
                for (line in listOf(header) + rows) out.write("$line\n")
            }
        }
        val written = cachePath(target)
        cache.keys.removeIf { it.path == written }
    }

    private fun file(workspace: File, id: String) = File(workspace, "$directory/$id.tsv.gz")

    private fun cachePath(file: File) = file.toPath().toAbsolutePath().normalize().toString()
}

// The files of a collection under their plain paths, each once even where a plain copy lies beside its packed form.
internal fun plainSources(collection: File, skipped: Set<String>): Sequence<Pair<String, File>> =
    collection.walkTopDown().onEnter { it.name !in skipped }.filter { it.isFile }
        .map { it.relativeTo(collection).invariantSeparatorsPath to it }
        .sortedWith(compareBy(CorpusFiles.storedFirst) { it.first })
        .map { (path, file) -> CorpusFiles.plainPath(path) to file }
        .distinctBy { it.first }

internal fun completeTree(cache: File, id: String): File = File(cache, id).also { tree ->
    require(tree.isDirectory && !File(tree, CorpusStore.SELECTIVE).exists()) {
        "corpus collection '$id' is not complete"
    }
}
