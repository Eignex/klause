package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.ExternalCollections
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.metric.InstanceClassifier
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import java.io.File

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

    private val tables = CommittedTables<CorpusFeatureTable>(DIRECTORY)

    private val FORMAT_BY_EXTENSION = mapOf(
        "mzn" to Format.MINIZINC,
        "xml" to Format.XCSP3,
        "mps" to Format.MPS,
        "smt2" to Format.SMTLIB,
        "lp" to Format.LP,
        "nl" to Format.AMPL_NL,
    )

    fun formatForExtension(ext: String): Format? = FORMAT_BY_EXTENSION[ext.lowercase()]

    fun sourceFormat(id: String, extension: String): Format? = formatForExtension(extension)?.takeUnless {
        it == Format.SMTLIB && InstanceClassifier.classifyDeclared(it, id) != null
    }

    fun includeDirPaths(id: String): List<String> =
        if (id == ExternalCollections.hakank.id) ExternalCollections.hakank.includeDirs else emptyList()

    fun includeDirs(id: String, root: File?): List<File> =
        if (root == null) emptyList() else includeDirPaths(id).map(root::resolve).filter(File::isDirectory)

    fun load(
        id: String,
        workspace: File? = runCatching { CorpusFetcher.workspaceRoot() }.getOrNull(),
    ): CorpusFeatureTable? = tables.load(id, workspace) { header, rows ->
        require(header == HEADER) { "committed corpus features '$id' has no header" }
        val entries = rows.map { fields ->
            require(fields.size == 4) { "committed corpus features '$id' has a malformed line" }
            val themes = fields[3].split(',').map(String::trim).filter(String::isNotEmpty).toSet()
            CorpusFeatureEntry(fields[0], fields[1], fields[2], themes)
        }
        CorpusFeatureTable(id, entries)
    }

    fun write(table: CorpusFeatureTable, workspace: File) {
        val rows = table.entries.sortedBy { it.path }.map { entry ->
            "${entry.path}\t${entry.structure}\t${entry.logic}\t${entry.themes.sorted().joinToString(",")}"
        }
        tables.write(table.collection, workspace, HEADER, rows)
    }

    fun fromCollection(id: String, collection: File): CorpusFeatureTable {
        val includeDirs = includeDirs(id, collection)
        val entries = plainSources(collection, skipped = setOf(".plain", ".git"))
            .mapNotNull { (plainPath, file) ->
                val format = sourceFormat(id, CorpusFiles.formatExtension(file)) ?: return@mapNotNull null
                val features = InstanceClassifier.classifyFile(format, file, includeDirs)
                CorpusFeatureEntry(plainPath, features.structure, features.logic, features.themes)
            }
            .toList()
        return CorpusFeatureTable(id, entries)
    }

    private fun capture(cache: File, workspace: File, selection: File) {
        val rows = selection.readLines().filter { it.startsWith("{") }.map { Json.parseToJsonElement(it).jsonObject }
        require(rows.isNotEmpty()) { "source selection is empty" }
        val collections = rows.map { it.getValue("collection").jsonPrimitive.content }.distinct().sorted()
        for (id in collections) {
            classify(id, completeTree(cache, id), workspace)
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
