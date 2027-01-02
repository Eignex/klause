package com.eignex.klause.bench.catalog

import com.eignex.klause.bench.source.CorpusSelection
import java.io.File

internal enum class Format(val ext: String) {
    DIMACS("cnf"),
    WCNF("wcnf"),
    OPB("opb"),
    JSON_SCHEMA("json"),
    MINIZINC("mzn"),
    XCSP3("xml"),
    SMTLIB("smt2"),
    MPS("mps"),
    LP("lp"),
    AMPL_NL("nl"),
}

internal enum class Category {
    SAT,
    UNSAT,
    CSP,
    SCHEDULING,
    PACKING,
    ROUTING,
    ASSIGNMENT,
    OPTIMIZATION,
}

/** Known outcome of an instance, the oracle the bench checks solvers against. */
sealed interface Expected {
    /** A satisfying assignment exists. */
    data object Sat : Expected

    /** Proven infeasible. */
    data object Unsat : Expected

    /** Optimization instance with a known optimal objective [value] (minimization). */
    data class Opt(val value: Long) : Expected

    /** Status not recorded. */
    data object Unknown : Expected
}

internal sealed interface FetchMethod {
    data class GitClone(val depth: Int = 1) : FetchMethod

    data object Tarball : FetchMethod

    data object Tar : FetchMethod

    data object TarballZst : FetchMethod

    data object Zip : FetchMethod

    // Discovers `extension` instances from the ZIP directory and materializes only selected members.
    // `subDir` restricts discovery to entries under `<subDir>/`; `alwaysInclude` admits plain paths over `maxFileMb`.
    data class SelectiveZip(
        val extension: String,
        val subDir: String = "",
        val alwaysInclude: Set<String> = emptySet(),
    ) : FetchMethod

    // Downloads and extracts multiple ZIP archives (relative to `url` or absolute), optionally renaming one extension.
    data class ZipArchives(
        val urls: List<String>,
        val renameExtension: Pair<String, String>? = null,
    ) : FetchMethod

    // The index owns membership. Only the mapping from model stem to upstream file varies by collection.
    data class HttpMps(val emps: Boolean = false, val remotePath: (String) -> String = { "$it.mps" }) : FetchMethod

    // Fetches the uniquely named member through bounded HTTP ranges, unpacks optional XZ compression and requires
    // the plain bytes to match `sha256`. `name` is a basename, not an archive path.
    data class ZipMember(val name: String, val sha256: String) : FetchMethod

    // Downloads each name and converts (file name, text) to (instance name, file text) pairs written as
    // `<instance>.<extension>`, for libraries whose own text formats need translating to MPS.
    data class Files(
        val names: List<String>,
        val extension: String,
        val convert: (String, String) -> List<Pair<String, String>>,
    ) : FetchMethod

    // Downloads `<url>/file/<hash>` as `.cnf.xz`, keeping it only when its content hash is the pinned one.
    data class GbdFiles(val instances: List<GbdInstance>) : FetchMethod
}

// `hash` is the GbdHash content hash; `expected` is the result the competition verified.
internal data class GbdInstance(val hash: String, val family: String, val name: String, val expected: Expected) {
    val relPath: String get() = "$family/$name.cnf"
}

// `reason` records why the collection is fetched instead of vendored.
internal data class ExternalCollection(
    val id: String,
    val url: String,
    val license: String,
    val reason: String,
    val fetch: FetchMethod,
    // Added to the `minizinc` search path via `-I`, for corpora that keep shared includes in a common dir.
    val includeDirs: List<String> = emptyList(),
    // True when every relative MiniZinc include stays within its model directory or includeDirs, so offline planning
    // can declare the full include closure from the committed corpus index without reading model bytes.
    val includesWithinDeclaredDirs: Boolean = false,
    // Maximum compressed file size in MB; larger files are dropped before decompression.
    val maxFileMb: Int? = null,
    // (marker, extension): an extensionless file whose text begins with the marker gains the extension, since
    // MIPLIB 3 ships its MPS files bare.
    val extensionless: Pair<String, String>? = null,
)

internal sealed interface ProblemSource {
    // Resolved and pinned by the lab planner, without corpus discovery during execution.
    data class Prepared(val file: File, val includes: List<File> = emptyList()) : ProblemSource

    // Path relative to the workspace root.
    data class Vendored(val workspaceRelPath: String) : ProblemSource

    // `relPath` is relative to the collection root; the collection is fetched into a cache on first use.
    data class External(val collection: ExternalCollection, val relPath: String) : ProblemSource
}

internal fun corpus(relPath: String): ProblemSource.Vendored = ProblemSource.Vendored(
    "klause-bench/smoke-corpus/$relPath",
)

// `data` is an optional companion source (a `.dzn` for MiniZinc); `license` keeps vendoring decisions auditable.
internal data class ProblemRef(
    val name: String,
    val format: Format,
    val source: ProblemSource,
    val category: Category,
    val expected: Expected,
    val data: ProblemSource? = null,
    val tags: Set<String> = emptySet(),
    val license: String = "internal",
    // Null when the leading path component of `name` is the family.
    val family: String? = null,
)

internal data class Suite(val id: String, val description: String, val problems: List<ProblemRef>)

// Listing `id` and `description` does not trigger a fetch; `provider` discovers problems on resolution.
internal open class DynamicSuite(
    val id: String,
    val description: String,
    // Instances kept per family when the caller sets no cap; null keeps the whole corpus.
    val defaultPerFamily: Int? = null,
    val provider: (CorpusSelection.Selection) -> List<ProblemRef>,
)

internal object Catalog {
    val suites: List<Suite> get() = CatalogTables.suites
    val dynamicSuites: List<DynamicSuite> get() = Suites.dynamic

    val suiteIds: List<String> get() = suites.map { it.id } + dynamicSuites.map { it.id }

    fun suite(id: String): Suite = resolve(id, capped = true)

    fun uncapped(id: String): Suite = resolve(id, capped = false)

    private fun resolve(id: String, capped: Boolean): Suite {
        suites.firstOrNull { it.id == id }?.let { return it }
        val suite = dynamicSuites.firstOrNull { it.id == id } ?: error("no such suite: $id (have $suiteIds)")
        val selection = CorpusSelection.Selection.fromProps(if (capped) suite.defaultPerFamily else null)
        return Suite(id, suite.description, suite.provider(selection))
    }

    fun named(id: String, names: List<String>): List<ProblemRef> {
        val dynamic = dynamicSuites.firstOrNull { it.id == id }
        if (dynamic is ArchiveSuite) return dynamic.named(names)
        val wanted = names.toSet()
        return uncapped(id).problems.filter { it.name in wanted }
    }

    fun defaultPerFamily(id: String): Int? = dynamicSuites.firstOrNull { it.id == id }?.defaultPerFamily
}

// Full discovery and indexed lookup must use the same path, format and family rules.
internal class ArchiveSuite(
    id: String,
    description: String,
    val collection: ExternalCollection,
    private val format: Format,
    val layout: CorpusSelection.Layout.Flat,
    private val category: Category = Category.OPTIMIZATION,
    defaultPerFamily: Int? = null,
) : DynamicSuite(id, description, defaultPerFamily, { selection ->
    CorpusSelection.select(collection, layout, selection, category, format)
}) {
    fun named(names: List<String>): List<ProblemRef> =
        CorpusSelection.named(collection, layout, names, category, format)
}
