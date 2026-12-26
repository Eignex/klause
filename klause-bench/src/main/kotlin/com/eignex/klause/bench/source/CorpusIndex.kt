package com.eignex.klause.bench.source

import kotlinx.serialization.Serializable
import kotlinx.serialization.Transient
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.io.File
import java.nio.file.FileSystemException
import java.nio.file.Files
import java.nio.file.StandardCopyOption.ATOMIC_MOVE
import java.nio.file.StandardCopyOption.REPLACE_EXISTING
import java.security.MessageDigest
import java.util.HexFormat
import java.util.concurrent.ConcurrentHashMap
import java.util.zip.GZIPInputStream
import java.util.zip.GZIPOutputStream

// Paths are relative to the collection root. Mirror indexes describe stored bytes; committed input indexes may name
// their materialized plain counterparts. A plan with declared inputs selects from the index alone; the lab fetches each
// case's bytes by content hash and verifies them before the case runs.
@Serializable
internal data class CorpusIndex(val collection: String, val files: List<Entry>, val version: Int = VERSION) {
    @Serializable
    data class Entry(
        val path: String,
        val sha256: String,
        val bytes: Long,
        // Null when the format alone decides the kind, for a file that is not a model, and in mirror indexes.
        val kind: ProblemKind? = null,
        // Transitive local include paths relative to the collection root for MiniZinc models; empty when a scanned
        // model has no local includes, null when includes were not recorded.
        val includes: List<String>? = null,
    ) {
        fun sameContent(other: Entry): Boolean = sha256 == other.sha256 && bytes == other.bytes
    }

    @Transient
    private val byPath: Map<String, Entry> = files.associateBy { it.path }

    init {
        require(version == VERSION) { "unsupported corpus index version $version" }
        require(collection.matches(ID)) { "invalid corpus index collection '$collection'" }
        require(byPath.size == files.size) { "corpus index lists a path twice" }
        for (entry in files) {
            require(entry.sha256.matches(SHA256) && entry.bytes >= 0) { "invalid corpus index entry ${entry.path}" }
            validatePath(entry.path)
            entry.includes?.let { deps ->
                require(deps.distinct().size == deps.size) {
                    "corpus index lists a dependency twice for ${entry.path}"
                }
                for (dep in deps) {
                    validatePath(dep)
                    require('|' !in dep) { "corpus index dependency contains separator: $dep" }
                    require(dep != entry.path) { "corpus index lists self-dependency for ${entry.path}" }
                    require(dep in byPath) {
                        "corpus index dependency '$dep' of '${entry.path}' is absent from index"
                    }
                }
            }
        }
    }

    private fun validatePath(path: String) {
        require(
            path.isNotEmpty() && !path.startsWith("/") &&
                path.split('/').none { it.isEmpty() || it == "." || it == ".." } &&
                path.none { it == '\\' || it.isISOControl() },
        ) { "corpus index path escapes its collection: $path" }
    }

    fun entry(path: String): Entry? = byPath[path]

    companion object {
        const val VERSION = 1

        private val ID = Regex("[A-Za-z0-9][A-Za-z0-9._-]*")
        private val SHA256 = Regex("[a-f0-9]{64}")
        private val json by lazy { Json { ignoreUnknownKeys = true } }

        fun encode(index: CorpusIndex): String = json.encodeToString(serializer(), index)

        fun decode(text: String): CorpusIndex = json.decodeFromString(serializer(), text)

        // The same walk and files as CorpusMirror packs.
        fun of(id: String, collection: File): CorpusIndex = CorpusIndex(
            id,
            collection.walkTopDown().onEnter { it.name != ".plain" }.filter { it.isFile }.sorted().map { file ->
                require(!Files.isSymbolicLink(file.toPath())) { "corpus collection '$id' holds a link: $file" }
                val digest = file.inputStream().use { it.sha256Digest() }
                Entry(file.relativeTo(collection).invariantSeparatorsPath, digest.hex, digest.bytes)
            }.toList(),
        )
    }
}

// root is a listing skeleton of empty files, for discovery only.
internal class IndexedCollection(val index: CorpusIndex, val root: File) {
    fun entry(file: File): CorpusIndex.Entry? =
        index.entry(root.toPath().relativize(file.toPath().normalize()).toString().replace('\\', '/'))
}

// `<DIRECTORY>/<id>.tsv.gz`: a header line, then one `path<TAB>sha256<TAB>bytes` line per input, with optional
// `kind` (`cop`, `csp` or blank) and `includes` (`|`-separated transitive local MiniZinc include paths) columns.
// fromSources hashes original bytes, not their compressed encoding, so recompression preserves identity. Planning reads
// these, so it needs no network; a stale entry cannot admit wrong bytes because the lab verifies every case input by
// hash. Explicit tab escapes make the TSV field boundaries visible.
@Suppress("StringShouldBeRawString")
internal object CommittedCorpusIndexes {
    const val DIRECTORY = "klause-bench/corpus-index"
    private const val HEADER = "path\tsha256\tbytes"
    private const val KIND_HEADER = "$HEADER\tkind"
    private const val INCLUDES_HEADER = "$KIND_HEADER\tincludes"

    private data class CacheKey(val path: String, val modified: Long, val bytes: Long)

    private val cache = ConcurrentHashMap<CacheKey, CorpusIndex>()

    fun file(workspace: File, id: String): File = File(workspace, "$DIRECTORY/$id.tsv.gz")

    fun fromSources(id: String, collection: File): CorpusIndex {
        val includeDirs = CommittedCorpusFeatures.includeDirPaths(id).map { File(collection, it) }
            .filter { it.isDirectory }
        val files = collection.walkTopDown().onEnter { it.name != ".plain" }.filter { it.isFile }
            .sortedWith(compareBy(CorpusFiles.storedFirst) { it.relativeTo(collection).invariantSeparatorsPath })
            .distinctBy { CorpusFiles.plainPath(it.relativeTo(collection).invariantSeparatorsPath) }
            .map { file ->
                require(!Files.isSymbolicLink(file.toPath())) { "corpus collection '$id' holds a link: $file" }
                val digest = CorpusFiles.open(file).use { it.sha256Digest() }
                val plainPath = CorpusFiles.plainPath(file.relativeTo(collection).invariantSeparatorsPath)
                val includes = if (CorpusFiles.formatExtension(file).equals("mzn", ignoreCase = true)) {
                    MiniZincIncludes.resolveLocal(collection, file, includeDirs)
                } else {
                    null
                }
                CorpusIndex.Entry(
                    plainPath,
                    digest.hex,
                    digest.bytes,
                    ProblemKind.ofFile(file, includeDirs),
                    includes,
                )
            }.toList()
        return CorpusIndex(id, files)
    }

    fun load(id: String, workspace: File? = runCatching { CorpusFetcher.workspaceRoot() }.getOrNull()): CorpusIndex? {
        val file = workspace?.let { file(it, id) }?.takeIf { it.isFile } ?: return null
        val key = CacheKey(file.toPath().toAbsolutePath().normalize().toString(), file.lastModified(), file.length())
        return cache.computeIfAbsent(key) {
            val lines = GZIPInputStream(file.inputStream()).bufferedReader().use { reader -> reader.readLines() }
            val columns = when (lines.firstOrNull()) {
                HEADER -> 3
                KIND_HEADER -> 4
                INCLUDES_HEADER -> 5
                else -> error("committed corpus index '$id' has no header")
            }
            CorpusIndex(
                id,
                lines.drop(1).filter { line -> line.isNotEmpty() }.map { line ->
                    val fields = line.split('\t')
                    require(fields.size == columns) { "committed corpus index '$id' has a malformed line" }
                    val path = fields[0]
                    val kind = fields.getOrNull(3)?.takeIf { it.isNotEmpty() }?.let(ProblemKind::ofLabel)
                    val includes = if (columns == 5) {
                        val raw = fields[4]
                        when {
                            raw.isNotEmpty() -> raw.split('|')
                            !path.endsWith(CorpusFiles.SUFFIX) && path.lowercase().endsWith(".mzn") -> emptyList()
                            else -> null
                        }
                    } else {
                        null
                    }
                    CorpusIndex.Entry(path, fields[1], fields[2].toLong(), kind, includes)
                },
            )
        }
    }

    fun write(index: CorpusIndex, workspace: File) {
        val target = file(workspace, index.collection)
        val hasIncludes = index.files.any { it.includes != null }
        val hasKinds = hasIncludes || index.files.any { it.kind != null }
        CorpusFiles.replace(target, ".${index.collection}.") { pending ->
            GZIPOutputStream(Files.newOutputStream(pending)).bufferedWriter().use { out ->
                val header = when {
                    hasIncludes -> INCLUDES_HEADER
                    hasKinds -> KIND_HEADER
                    else -> HEADER
                }
                out.write(header)
                out.write("\n")
                for (entry in index.files.sortedBy { it.path }) {
                    val kind = if (hasKinds) "\t${entry.kind?.label.orEmpty()}" else ""
                    val includes = if (hasIncludes) "\t${entry.includes.orEmpty().joinToString("|")}" else ""
                    out.write("${entry.path}\t${entry.sha256}\t${entry.bytes}$kind$includes\n")
                }
            }
        }
        val normalized = target.toPath().toAbsolutePath().normalize().toString()
        cache.keys.removeIf { it.path == normalized }
    }

    fun capture(cache: File, workspace: File, selection: File) {
        val rows = selection.readLines().filter { it.isNotBlank() }.map { Json.parseToJsonElement(it).jsonObject }
        require(rows.isNotEmpty()) { "source selection is empty" }
        val indexes = rows.map { it.getValue("collection").jsonPrimitive.content }.distinct().associateWith { id ->
            require(id.matches(Regex("[A-Za-z0-9][A-Za-z0-9._-]*")))
            val tree = File(cache, id)
            require(tree.isDirectory && !File(tree, CorpusStore.SELECTIVE).exists()) {
                "corpus collection '$id' is not complete"
            }
            fromSources(id, tree).also { write(it, workspace) }
        }
        File(workspace, "selected-source-hashes.tsv").bufferedWriter().use { manifest ->
            for (row in rows) {
                val id = row.getValue("collection").jsonPrimitive.content
                val problem = row.getValue("problem").jsonPrimitive.content
                require(problem.none { it.isISOControl() })
                val source = File(row.getValue("model").jsonPrimitive.content).toPath().toRealPath()
                val tree = File(cache, id).toPath().toRealPath()
                require(source.startsWith(tree) && Files.isRegularFile(source)) { "source outside collection '$id'" }
                val relative = tree.relativize(source).toString().replace(File.separatorChar, '/')
                val entry = requireNotNull(indexes.getValue(id).entry(relative)) { "selected source is not indexed" }
                val artifact = "inputs/$id/$relative"
                val target = File(workspace, artifact)
                target.parentFile.mkdirs()
                Files.copy(source, target.toPath(), REPLACE_EXISTING)
                val digest = target.inputStream().use { it.sha256Digest() }
                require(digest.bytes == entry.bytes && digest.hex == entry.sha256) {
                    "selected source changed during capture: $id/$relative"
                }
                manifest.write("$id\t$problem\t${entry.sha256}\t${entry.bytes}\t$artifact\n")
            }
        }
    }

    private fun refresh(index: CorpusIndex, workspace: File) {
        val previous = load(index.collection, workspace)
        val retained = previous?.files.orEmpty().filter { stored ->
            val plain = CorpusFiles.plainPath(stored.path)
            val current = index.entry(plain)
            val original = previous?.entry(plain)
            plain != stored.path && current != null && (original == null || original.sameContent(current))
        }
        write(index.copy(files = index.files + retained), workspace)
    }

    // Writes the committed index of every complete collection tree in the cache, or of the named ids alone.
    @JvmStatic
    fun main(args: Array<String>) {
        val usage = "usage: CommittedCorpusIndexes CORPUS_CACHE WORKSPACE [COLLECTION...]"
        refreshCommitted(args, usage, acceptsNamedPartial = false, ::capture) { id, tree, workspace ->
            refresh(fromSources(id, tree), workspace)
            System.err.println("indexed $id")
        }
    }
}

// Under `.index/` of the corpus cache: dot directories are never collections, so the cache cap, discovery and pack
// publication all pass over them.
internal class CorpusIndexes(private val root: File) {
    private val directory: File get() = File(root, ".index")

    fun local(id: String): CorpusIndex? = File(directory, "$id.json").takeIf { it.isFile }
        ?.let { runCatching { CorpusIndex.decode(it.readText()) }.getOrNull() }
        ?.takeIf { it.collection == id }

    fun save(index: CorpusIndex) {
        CorpusFiles.replace(File(directory, "${index.collection}.json"), "${index.collection}.") { pending ->
            Files.writeString(pending, CorpusIndex.encode(index))
        }
    }

    // Empty files at the indexed paths, so Layout discovery and CorpusFetcher.resolve select the same instances as on
    // the real collection. Callers map a resolved file back to its entry and never read it.
    fun view(index: CorpusIndex): IndexedCollection {
        val key = HexFormat.of().formatHex(
            MessageDigest.getInstance("SHA-256").digest(CorpusIndex.encode(index).toByteArray()),
        )
        val views = File(directory, "views")
        val tree = File(views, "${index.collection}-$key")
        if (!tree.isDirectory) {
            views.mkdirs()
            val staging = Files.createTempDirectory(views.toPath(), ".${index.collection}-").toFile()
            try {
                for (entry in index.files) {
                    val file = File(staging, entry.path)
                    file.parentFile.mkdirs()
                    file.createNewFile()
                }
                try {
                    Files.move(staging.toPath(), tree.toPath(), ATOMIC_MOVE)
                } catch (failure: FileSystemException) {
                    // Atomic directory renames can report a concurrent winner as a generic filesystem error.
                    if (!tree.isDirectory) throw failure
                }
            } finally {
                staging.deleteRecursively()
            }
        }
        return IndexedCollection(index, tree)
    }
}
