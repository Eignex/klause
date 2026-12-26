package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.metric.InstanceClassifier
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.io.File
import java.nio.file.Files
import java.util.concurrent.ConcurrentHashMap
import java.util.zip.GZIPInputStream
import java.util.zip.GZIPOutputStream

internal data class CorpusFeatureEntry(
    val path: String,
    val structure: String,
    val logic: String,
    val themes: Set<String>,
)

internal data class CorpusFeatureTable(
    val collection: String,
    val entries: List<CorpusFeatureEntry>,
) {
    private val byPath: Map<String, CorpusFeatureEntry> = entries.associateBy { it.path }

    init {
        require(collection.matches(ID)) { "invalid corpus feature collection '$collection'" }
        require(byPath.size == entries.size) { "corpus features list a path twice in '$collection'" }
    }

    fun entry(path: String): CorpusFeatureEntry? = byPath[path]

    companion object {
        private val ID = Regex("[A-Za-z0-9][A-Za-z0-9._-]*")
    }
}

// `<DIRECTORY>/<id>.tsv.gz`: `path<TAB>structure<TAB>logic<TAB>themes` for model files in collections whose themes
// depend on source bytes (MiniZinc, XCSP3, MPS, generated SMT). Planning reads these offline without fetching sources.
// Explicit tab escapes make the TSV field boundaries visible.
@Suppress("StringShouldBeRawString")
internal object CommittedCorpusFeatures {
    const val DIRECTORY = "klause-bench/corpus-features"
    private const val HEADER = "path\tstructure\tlogic\tthemes"

    private data class CacheKey(val path: String, val modified: Long, val bytes: Long)

    private val cache = ConcurrentHashMap<CacheKey, CorpusFeatureTable>()

    private val FORMAT_BY_EXTENSION = mapOf(
        "mzn" to Format.MINIZINC,
        "xml" to Format.XCSP3,
        "mps" to Format.MPS,
        "smt2" to Format.SMTLIB,
        "lp" to Format.LP,
        "nl" to Format.AMPL_NL,
    )

    // Collections that keep shared MiniZinc includes under a subdirectory.
    private val COLLECTION_INCLUDE_DIRS = mapOf(
        "hakank" to listOf("minizinc/lib"),
    )

    fun formatForExtension(ext: String): Format? = FORMAT_BY_EXTENSION[ext.lowercase()]

    fun includeDirPaths(id: String): List<String> = COLLECTION_INCLUDE_DIRS[id].orEmpty()

    fun file(workspace: File, id: String): File = File(workspace, "$DIRECTORY/$id.tsv.gz")

    fun load(
        id: String,
        workspace: File? = runCatching { CorpusFetcher.workspaceRoot() }.getOrNull(),
    ): CorpusFeatureTable? {
        val target = workspace?.let { file(it, id) }?.takeIf { it.isFile } ?: return null
        val key =
            CacheKey(target.toPath().toAbsolutePath().normalize().toString(), target.lastModified(), target.length())
        return cache.computeIfAbsent(key) {
            val lines = GZIPInputStream(target.inputStream()).bufferedReader().use { reader -> reader.readLines() }
            require(lines.firstOrNull() == HEADER) { "committed corpus features '$id' has no header" }
            val entries = lines.drop(1).filter { line -> line.isNotEmpty() }.map { line ->
                val fields = line.split('\t')
                require(fields.size == 4) { "committed corpus features '$id' has a malformed line" }
                val themes = fields[3].split(',').map(String::trim).filter(String::isNotEmpty).toSet()
                CorpusFeatureEntry(fields[0], fields[1], fields[2], themes)
            }
            CorpusFeatureTable(id, entries)
        }
    }

    fun write(table: CorpusFeatureTable, workspace: File) {
        CorpusFiles.replace(file(workspace, table.collection), ".${table.collection}.") { pending ->
            GZIPOutputStream(Files.newOutputStream(pending)).bufferedWriter().use { out ->
                out.write(HEADER)
                out.write("\n")
                for (entry in table.entries.sortedBy { it.path }) {
                    val themes = entry.themes.sorted().joinToString(",")
                    out.write("${entry.path}\t${entry.structure}\t${entry.logic}\t$themes\n")
                }
            }
        }
    }

    fun lookup(
        ref: ProblemRef,
        collection: String,
        inputs: List<BenchInput>,
        workspace: File? = runCatching { CorpusFetcher.workspaceRoot() }.getOrNull(),
    ): CorpusFeatureEntry? {
        if (ref.source is ProblemSource.MpsRelaxation) {
            val unwrapped = unwrapSource(ref.source)
            val relPath = (unwrapped as? ProblemSource.External)?.relPath?.let(CorpusFiles::plainPath).orEmpty()
            return CorpusFeatureEntry(relPath, "arithmetic", "LP", setOf("mp-lp"))
        }
        val unwrapped = unwrapSource(ref.source)
        val (collectionId, relPath) = when (unwrapped) {
            is ProblemSource.External -> unwrapped.collection.id to CorpusFiles.plainPath(unwrapped.relPath)
            else -> {
                val model = inputs.firstOrNull { it.role == "model" } ?: return null
                if (model.root != BenchInputRoot.CORPUS) return null
                val prefix = "$collection/"
                if (!model.path.startsWith(prefix)) return null
                collection to CorpusFiles.plainPath(model.path.removePrefix(prefix))
            }
        }
        return load(collectionId, workspace)?.entry(relPath)
    }

    fun fromCollection(id: String, collection: File): CorpusFeatureTable {
        val includeDirs = COLLECTION_INCLUDE_DIRS[id].orEmpty().map { File(collection, it) }.filter { it.isDirectory }
        val entries = collection.walkTopDown()
            .onEnter { it.name != ".plain" && it.name != ".git" }
            .filter { it.isFile }
            .sortedWith(compareBy(CorpusFiles.storedFirst) { it.relativeTo(collection).invariantSeparatorsPath })
            .distinctBy { CorpusFiles.plainPath(it.relativeTo(collection).invariantSeparatorsPath) }
            .mapNotNull { file ->
                val ext = CorpusFiles.formatExtension(file).lowercase()
                val format = FORMAT_BY_EXTENSION[ext] ?: return@mapNotNull null
                if (format == Format.SMTLIB && InstanceClassifier.classifyDeclared(Format.SMTLIB, id) != null) {
                    return@mapNotNull null
                }
                val plainPath = CorpusFiles.plainPath(file.relativeTo(collection).invariantSeparatorsPath)
                val features = InstanceClassifier.classifyFile(format, file, includeDirs)
                CorpusFeatureEntry(plainPath, features.structure, features.logic, features.themes)
            }
            .toList()
        return CorpusFeatureTable(id, entries)
    }

    private fun unwrapSource(source: ProblemSource): ProblemSource = when (source) {
        is ProblemSource.MpsFeasibility -> unwrapSource(source.source)
        is ProblemSource.MpsRelaxation -> unwrapSource(source.source)
        else -> source
    }

    private fun capture(cache: File, workspace: File, selection: File) {
        val rows = selection.readLines().filter { it.startsWith("{") }.map { Json.parseToJsonElement(it).jsonObject }
        require(rows.isNotEmpty()) { "source selection is empty" }
        val collections = rows.map { it.getValue("collection").jsonPrimitive.content }.distinct().sorted()
        for (id in collections) {
            val tree = File(cache, id)
            require(tree.isDirectory && !File(tree, CorpusStore.SELECTIVE).exists()) {
                "corpus collection '$id' is not complete"
            }
            classify(id, tree, workspace)
        }
    }

    private fun classify(id: String, tree: File, workspace: File): Boolean {
        val table = fromCollection(id, tree)
        if (table.entries.isEmpty()) return false
        write(table, workspace)
        System.err.println("classified $id (${table.entries.size} model(s))")
        return true
    }

    // Writes the committed feature table of every complete collection tree in the cache, or of the named ids alone.
    @JvmStatic
    fun main(args: Array<String>) {
        val usage = "usage: CommittedCorpusFeatures CORPUS_CACHE WORKSPACE [--selection FILE | COLLECTION...]"
        refreshCommitted(args, usage, acceptsNamedPartial = true, ::capture) { id, tree, workspace ->
            if (!classify(id, tree, workspace)) System.err.println("skip $id: no source-dependent models")
        }
    }
}

// The command line shared by the committed feature tables and indexes.
internal fun refreshCommitted(
    args: Array<String>,
    usage: String,
    acceptsNamedPartial: Boolean,
    capture: (cache: File, workspace: File, selection: File) -> Unit,
    refresh: (id: String, tree: File, workspace: File) -> Unit,
) {
    require(args.size >= 2) { usage }
    val cache = File(args[0])
    val workspace = File(args[1])
    if (args.getOrNull(2) == "--selection") {
        require(args.size == 4) { "--selection requires a selection JSONL file" }
        capture(cache, workspace, File(args[3]))
        return
    }
    val named = args.drop(2)
    val ids = named.ifEmpty {
        cache.listFiles { f -> f.isDirectory && !f.name.startsWith(".") }.orEmpty().map { it.name }.sorted()
    }
    for (id in ids) {
        val tree = File(cache, id)
        require(tree.isDirectory) { "corpus collection '$id' is not materialized" }
        if (File(tree, CorpusStore.SELECTIVE).exists() && !(acceptsNamedPartial && named.isNotEmpty())) {
            System.err.println("skip $id: partial tree")
            continue
        }
        refresh(id, tree, workspace)
    }
}
