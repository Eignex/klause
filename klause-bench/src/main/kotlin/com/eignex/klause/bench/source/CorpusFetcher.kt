package com.eignex.klause.bench.source

import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.catalog.RemoteFile
import org.apache.commons.compress.compressors.bzip2.BZip2CompressorInputStream
import org.tukaani.xz.LZMAInputStream
import org.tukaani.xz.XZInputStream
import java.io.File
import java.io.InputStream
import java.lang.Boolean.getBoolean
import java.net.URI
import java.nio.file.Files
import java.util.concurrent.ConcurrentHashMap
import java.util.zip.CRC32
import java.util.zip.CheckedInputStream
import java.util.zip.GZIPInputStream
import java.util.zip.ZipFile

// A resolved file may be stored zstd-compressed as `<name>.<ext>.zst`; read it through CorpusFiles, never directly.
internal object CorpusFetcher {

    private val DECOMPRESS_TOOLS = mapOf("xz" to "unxz", "bz2" to "bunzip2", "gz" to "gunzip")

    fun workspaceRoot(): File {
        System.getProperty("klause.workspace.root")?.let { return File(it) }
        var cur: File? = File(".").absoluteFile
        while (cur != null) {
            if (File(cur, "klause-mzn-lib").isDirectory) return cur
            cur = cur.parentFile
        }
        error("could not locate workspace root (no klause-mzn-lib parent); set -Dklause.workspace.root")
    }

    // Outside the repo tree so multi-GB fetches survive `git clean` and are shared across worktrees.
    val cacheRoot: File
        get() = System.getProperty("klause.bench.corpusCache")?.let { File(it) }
            ?: defaultCacheRoot()

    private fun defaultCacheRoot(): File = File(xdgCacheHome(), "klause-bench/corpus")

    private val storageRoot: File
        get() = if (getBoolean("klause.bench.corpus.shared")) defaultCacheRoot() else cacheRoot

    private val downloads = CorpusDownload()
    private val zipCollections = mutableMapOf<ExternalCollection, CorpusZipCollection>()
    private val mirror: CorpusMirror?
        get() {
            val address = System.getenv("LAB_CORPUS_MIRROR") ?: System.getenv("KLAUSE_BENCH_CORPUS_MIRROR")
            return address?.takeIf { it.isNotBlank() }?.let { CorpusMirror(URI(it)) }
        }

    private fun xdgCacheHome(): File = System.getenv("XDG_CACHE_HOME")?.takeIf { it.isNotBlank() }?.let { File(it) }
        ?: File(System.getProperty("user.home"), ".cache")

    // Set when the lab publishes inputs by content hash and verifies every fetched byte; when false, locally present
    // corpus files are still materialized and verified instead of skipped.
    val declaredInputs: Boolean get() = System.getProperty("klause.bench.declaredInputs") == "true"

    // Set alongside declaredInputs when the lab accepts directory inputs declared by their checksummed files.
    val declaredTrees: Boolean get() = System.getProperty("klause.bench.declaredTrees") == "true"

    // Set during the lab's MissingInputs fallback so committed collections fetch and materialize missing bytes.
    val materializeInputs: Boolean get() = System.getProperty("klause.bench.materializeInputs") == "true"

    @Volatile
    private var cachedMissingInputs: Triple<String, Long, Set<String>>? = null

    // Optional path to a newline-delimited list of declared corpus paths missing from the lab store, so the
    // MissingInputs fallback materializes only those cases without fetching already-stored collections.
    val materializeInputPaths: Set<String>?
        get() {
            val raw = System.getProperty("klause.bench.materializeInputsFile")?.takeIf { it.isNotBlank() }
                ?: return null
            val file = File(raw).takeIf { it.isFile } ?: return null
            val mtime = file.lastModified()
            val cached = cachedMissingInputs
            if (cached != null && cached.first == raw && cached.second == mtime) return cached.third
            val paths = file.readLines().mapNotNull { it.trim().takeIf(String::isNotEmpty) }.toSet()
            cachedMissingInputs = Triple(raw, mtime, paths)
            return paths
        }

    private val indexes: CorpusIndexes get() = CorpusIndexes(storageRoot)

    fun knownIndex(collection: ExternalCollection): CorpusIndex? =
        CommittedCorpusIndexes.load(collection.id) ?: indexes.local(collection.id)

    fun declaredPaths(collection: ExternalCollection): List<String>? =
        knownIndex(collection)?.files?.map { it.path }

    // Listing view for a collection whose index is known (or fetched from the mirror when declared inputs are enabled)
    // and whose indexed members are absent locally; never fetches the pack itself.
    fun indexed(collection: ExternalCollection): IndexedCollection? {
        // A committed index keeps planning offline; the mirror is only a fallback for collections without one.
        val index = knownIndex(collection) ?: mirrorIndex(collection) ?: return null
        val local = File(cacheRoot, collection.id)
        if (local.isDirectory && !File(local, CorpusStore.SELECTIVE).exists() &&
            index.files.all { stored(File(local, it.path)).isFile }
        ) {
            return null
        }
        return indexes.view(index)
    }

    private fun mirrorIndex(collection: ExternalCollection): CorpusIndex? {
        if (!declaredInputs) return null
        val remote = mirror ?: return null
        storageRoot.mkdirs()
        return runCatching { remote.index(collection.id, storageRoot) }.onFailure {
            System.err.println("corpus index of '${collection.id}' unavailable: ${it.javaClass.simpleName}")
        }.getOrNull()?.also(indexes::save)
    }

    fun listing(collection: ExternalCollection): File = indexed(collection)?.root ?: ensure(collection)

    fun selectivePaths(collection: ExternalCollection): List<String>? {
        if (indexed(collection) != null || present(collection.id)) return null
        return when (val method = collection.fetch) {
            is FetchMethod.SelectiveZip -> selectiveZip(collection)?.paths
            is FetchMethod.HttpFiles -> method.files.map { it.localRelPath + CorpusFiles.SUFFIX }
            else -> null
        }
    }

    private fun selectiveZip(collection: ExternalCollection): CorpusZipCollection? {
        val method = collection.fetch as? FetchMethod.SelectiveZip ?: return null
        if (present(collection.id)) return null
        return zipCollections.getOrPut(collection) {
            CorpusZipCollection(
                URI(collection.url),
                method.extension,
                collection.maxFileMb?.let { it.toLong() * 1024 * 1024 },
                downloads,
                subDir = method.subDir,
                alwaysInclude = method.alwaysInclude,
            )
        }
    }

    private fun present(id: String): Boolean = listOf(storageRoot, cacheRoot).any { root ->
        File(root, id).let {
            it.isDirectory && !File(it, CorpusStore.SELECTIVE).exists() && it.list()?.isNotEmpty() == true
        }
    }

    // An index listing root resolves the same relative path without the collection's bytes.
    fun resolve(source: ProblemSource, root: ((ExternalCollection) -> File)? = null): File = when (source) {
        is ProblemSource.Prepared -> source.file.also { require(it.isFile) }

        is ProblemSource.Vendored -> File(workspaceRoot(), source.workspaceRelPath).also {
            require(it.isFile) { "vendored file missing: ${source.workspaceRelPath}" }
        }

        is ProblemSource.External -> (
            if (root == null && selectiveZip(source.collection) != null) {
                member(source.collection, source.relPath)
            } else if (root == null && source.collection.fetch is FetchMethod.HttpFiles &&
                !present(source.collection.id)) {
                httpMember(source.collection, source.collection.fetch, source.relPath)
            } else {
                stored(File((root ?: ::ensure)(source.collection), source.relPath))
            }
            ).also {
            require(it.isFile) { "instance '${source.relPath}' not found in collection '${source.collection.id}'" }
        }

        is ProblemSource.MpsFeasibility -> MpsFeasibility.resolve(resolve(source.source))

        is ProblemSource.MpsRelaxation -> MpsRelaxation.resolve(resolve(source.source))

        is ProblemSource.InCode -> error("InCode sources have no file")
    }

    // The stored member when it is already on disk; never fetches.
    fun materialized(collection: ExternalCollection, relPath: String): File? =
        stored(File(cacheRoot, "${collection.id}/$relPath")).takeIf { it.isFile }

    fun includeDirs(source: ProblemSource): List<File> = if (source is ProblemSource.Prepared) {
        source.includes
    } else if (source is ProblemSource.External && source.collection.includeDirs.isNotEmpty()) {
        val root = ensure(source.collection)
        source.collection.includeDirs.map { File(root, it) }.filter { it.isDirectory }
    } else {
        emptyList()
    }

    private fun mirrorWrite(): Boolean =
        (System.getenv("LAB_CORPUS_MIRROR_WRITE") ?: System.getenv("KLAUSE_BENCH_CORPUS_MIRROR_WRITE")) == "true"

    // Catalog paths may name either the plain or the compressed form.
    private fun stored(file: File): File {
        if (file.isFile) return file
        val counterpart = if (CorpusFiles.isCompressed(file)) {
            File(CorpusFiles.plainPath(file.path))
        } else {
            File(file.path + CorpusFiles.SUFFIX)
        }
        return if (counterpart.isFile) counterpart else file
    }

    // The cache cap never evicts collections resolved in this JVM.
    private val usedThisRun: MutableSet<String> = HashSet()
    private val refreshedThisRun: MutableSet<Pair<String, String>> = ConcurrentHashMap.newKeySet()

    fun cache(): CorpusCache = CorpusCache(storageRoot, CorpusCache.configuredCapBytes(), usedThisRun, log = ::log)

    // Re-fetches a whole collection directly from its upstream source, bypassing any stale local cache or mirror pack,
    // at most once per storage root in this JVM.
    fun refresh(collection: ExternalCollection): Boolean {
        if (collection.fetch is FetchMethod.SelectiveZip || collection.fetch is FetchMethod.HttpFiles) return false
        val key = storageRoot.canonicalPath to collection.id
        if (!refreshedThisRun.add(key)) return false
        val cache = cache()
        cache.markUsed(collection.id)
        CorpusStore(storageRoot, cacheRoot).refresh(collection.id) { dir ->
            cache.enforce()
            log("refreshing '${collection.id}' (${collection.license}) — ${collection.reason}")
            fetchCollection(collection, dir)
        }
        cache.recordSize(collection.id)
        cache.enforce()
        return true
    }

    // A fetch evicts least recently used collections to fit the cache cap, before and after it lands.
    fun ensure(collection: ExternalCollection): File {
        selectiveZip(collection)?.let { zip ->
            zip.paths.forEach { member(collection, it) }
            return File(cacheRoot, collection.id)
        }
        val cache = cache()
        cache.markUsed(collection.id)
        var fetched = false
        var packed = false
        val remote = mirror
        val directory = CorpusStore(storageRoot, cacheRoot).ensure(collection.id) { dir ->
            if (remote?.restore(collection.id, dir) == true) {
                fetched = true
                packed = true
                return@ensure
            }
            cache.enforce()
            log("fetching '${collection.id}' (${collection.license}) — ${collection.reason}")
            fetchCollection(collection, dir)
            if (remote != null && mirrorWrite()) {
                runCatching { packed = remote.publish(collection.id, dir) }.onFailure {
                    System.err.println("corpus mirror publication deferred: ${it.javaClass.simpleName}")
                }
            }
            fetched = true
        }
        // Only a tree that is the stored pack may be indexed: a pack another fetch published first can differ.
        if (packed && indexes.local(collection.id) == null) {
            val index = CorpusIndex.of(collection.id, directory)
            indexes.save(index)
            if (remote != null && mirrorWrite()) {
                runCatching { remote.publishIndex(index, storageRoot) }.onFailure {
                    System.err.println("corpus index publication deferred: ${it.javaClass.simpleName}")
                }
            }
        }
        if (fetched) {
            cache.recordSize(collection.id)
            cache.enforce()
        }
        return directory
    }

    private fun fetchCollection(collection: ExternalCollection, dir: File) {
        when (val method = collection.fetch) {
            is FetchMethod.GitClone -> gitClone(collection, method, dir)

            FetchMethod.Tarball -> tarball(collection, dir)

            FetchMethod.Tar -> tar(collection, dir)

            FetchMethod.TarballZst -> tarballZst(collection, dir)

            FetchMethod.Zip -> zip(collection, dir)

            is FetchMethod.SelectiveZip -> zip(collection, dir)

            is FetchMethod.ZipArchives -> zipArchives(collection, method, dir)

            is FetchMethod.HttpFiles -> httpFiles(collection, method, dir)

            is FetchMethod.ZipMember -> {
                CorpusZipSelection(downloads).fetch(URI(collection.url), method, dir)
                compress(dir)
            }

            is FetchMethod.Files -> files(collection, method, dir)

            is FetchMethod.GbdFiles -> gbdFiles(collection, method, dir)
        }
        collection.extensionless?.let { (marker, ext) -> nameBare(dir, marker, ext) }
    }

    private fun member(collection: ExternalCollection, relative: String): File {
        val zip = requireNotNull(selectiveZip(collection))
        val storedRelative = CorpusFiles.plainPath(relative) + CorpusFiles.SUFFIX
        return storedMember(collection, storedRelative) { directory -> zip.fetch(storedRelative, directory) }
    }

    private fun storedMember(collection: ExternalCollection, relative: String, fetch: (File) -> File): File {
        val cache = cache()
        cache.markUsed(collection.id)
        var fetched = false
        val file = CorpusStore(storageRoot, cacheRoot).member(
            collection.id,
            relative,
            install = { source, target ->
                cache.commitFile(target, source, Files.size(source)) { false }
            },
        ) { directory ->
            cache.enforce()
            fetch(directory).also { fetched = true }
        }
        if (fetched) cache.enforce()
        return file
    }

    private fun gitClone(c: ExternalCollection, m: FetchMethod.GitClone, dir: File) {
        run("git", "clone", "--depth", m.depth.toString(), c.url, dir.absolutePath)
    }

    private fun tarball(c: ExternalCollection, dir: File) {
        dir.mkdirs()
        downloaded(c.url, dir, ".tar.gz") { tar -> run("tar", "xzf", tar.absolutePath, "-C", dir.absolutePath) }
        dropOversized(c, dir)
        decompressInPlace(dir)
        compress(dir)
    }

    private fun tar(c: ExternalCollection, dir: File) {
        dir.mkdirs()
        downloaded(c.url, dir, ".tar") { tar -> run("tar", "xf", tar.absolutePath, "-C", dir.absolutePath) }
        decompressInPlace(dir)
        compress(dir)
    }

    private fun tarballZst(c: ExternalCollection, dir: File) {
        dir.mkdirs()
        downloaded(c.url, dir, ".tar.zst") { tar ->
            run("tar", "--zstd", "-xf", tar.absolutePath, "-C", dir.absolutePath)
        }
        compress(dir)
    }

    private fun files(c: ExternalCollection, m: FetchMethod.Files, dir: File) {
        dir.mkdirs()
        // A failed fetch leaves no directory behind: a partial one would read as a fetched collection.
        runCatching {
            for (name in m.names) {
                val text = downloaded(c.url.trimEnd('/') + "/" + name, dir, ".data") { it.readText() }
                // A server error or a redirect page comes back as HTML, which no converter should be given.
                require(!text.trimStart().startsWith("<")) { "${c.id}: $name came back as a web page, not data" }
                for ((instance, converted) in m.convert(name.substringBefore('.'), text)) {
                    File(dir, "$instance.${m.extension}").writeText(converted)
                }
            }
            compress(dir)
        }.onFailure { dir.deleteRecursively() }.getOrThrow()
    }

    // One instance at a time, so the disk never holds more than one decompressed instance beside the stored ones.
    private fun gbdFiles(c: ExternalCollection, m: FetchMethod.GbdFiles, dir: File) {
        dir.mkdirs()
        // A failed fetch leaves no directory behind: a partial one would read as a fetched collection.
        runCatching {
            for (instance in m.instances) {
                val plain = File(dir, instance.relPath)
                plain.parentFile.mkdirs()
                val packed = File(plain.path + ".xz")
                downloads.fetch(URI(c.url.trimEnd('/') + "/file/" + instance.hash), packed)
                runCmd(listOf("unxz", "-q", "-f", packed.absolutePath))
                val hash = plain.inputStream().use(GbdHash::of)
                require(hash == instance.hash) {
                    "${c.id}: ${instance.relPath} has content hash $hash, not the pinned ${instance.hash}"
                }
                CorpusFiles.compress(plain)
            }
            log("fetched ${m.instances.size} instance(s) into '${dir.name}'")
        }.onFailure { dir.deleteRecursively() }.getOrThrow()
    }

    private fun nameBare(dir: File, marker: String, ext: String) {
        dir.walkTopDown().filter { it.isFile && CorpusFiles.formatExtension(it).isEmpty() }.forEach { file ->
            // MPS comment lines (`*…`) may precede the marker.
            val head = CorpusFiles.open(file).bufferedReader().useLines { lines ->
                lines.map { it.trimStart() }.firstOrNull { it.isNotEmpty() && !it.startsWith("*") }
            }.orEmpty()
            if (head.startsWith(marker)) {
                val compressed = CorpusFiles.isCompressed(file)
                val plain = CorpusFiles.plainPath(file.name)
                file.renameTo(
                    File(file.parentFile, "$plain.$ext" + if (compressed) file.name.removePrefix(plain) else ""),
                )
            }
        }
    }

    private fun zip(c: ExternalCollection, dir: File) {
        dir.mkdirs()
        downloaded(c.url, dir, ".zip") { zip -> extractZip(zip, dir) }
        dropOversized(c, dir)
        decompressInPlace(dir)
        compress(dir)
    }

    private fun zipArchives(c: ExternalCollection, m: FetchMethod.ZipArchives, dir: File) {
        dir.mkdirs()
        runCatching {
            for (entry in m.urls) {
                val url = resolveUrl(c.url, entry)
                downloaded(url, dir, ".zip") { zip -> extractZip(zip, dir) }
            }
            dropOversized(c, dir)
            decompressInPlace(dir)
            m.renameExtension?.let { (fromExt, toExt) -> renameExtension(dir, fromExt, toExt) }
            compress(dir)
        }.onFailure { dir.deleteRecursively() }.getOrThrow()
    }

    private fun httpMember(collection: ExternalCollection, method: FetchMethod.HttpFiles, relative: String): File {
        val plainPath = CorpusFiles.plainPath(relative)
        val entry = requireNotNull(method.files.firstOrNull { it.localRelPath == plainPath }) {
            "instance '$relative' absent from HTTP collection '${collection.id}'"
        }
        return storedMember(collection, plainPath + CorpusFiles.SUFFIX) { directory ->
            fetchHttpFile(collection, entry, directory)
        }
    }

    // One file at a time so multi-GB LP collections never hold more than one unpacked instance on disk.
    private fun httpFiles(c: ExternalCollection, m: FetchMethod.HttpFiles, dir: File) {
        dir.mkdirs()
        runCatching {
            for (entry in m.files) fetchHttpFile(c, entry, dir)
            log("fetched ${m.files.size} instance(s) into '${dir.name}'")
        }.onFailure { dir.deleteRecursively() }.getOrThrow()
    }

    private fun fetchHttpFile(c: ExternalCollection, entry: RemoteFile, dir: File): File {
        val root = dir.toPath().toAbsolutePath().normalize()
        val plain = root.resolve(entry.localRelPath).normalize()
        require(plain.startsWith(root)) { "HTTP file path escapes collection: ${entry.localRelPath}" }
        val plainFile = plain.toFile()
        plainFile.parentFile.mkdirs()
        val url = resolveUrl(c.url, entry.remotePath)
        try {
            downloaded(url, dir, ".part") { packed ->
                openCompressed(packed, entry.remotePath).use { decoded ->
                    if (entry.emps) {
                        decoded.bufferedReader().use { reader ->
                            plainFile.bufferedWriter().use { writer -> NetlibEmps.expand(reader, writer) }
                        }
                    } else {
                        plainFile.outputStream().use { out -> decoded.copyTo(out) }
                    }
                }
            }
            return CorpusFiles.compress(plainFile)
        } finally {
            plainFile.delete()
        }
    }

    private fun resolveUrl(base: String, ref: String): String =
        if (ref.startsWith("http://") || ref.startsWith("https://")) ref else "${base.trimEnd('/')}/$ref"

    private fun openCompressed(file: File, remotePath: String): InputStream {
        val raw = file.inputStream().buffered()
        val lower = remotePath.substringBefore('?').lowercase()
        return when {
            lower.endsWith(".gz") -> GZIPInputStream(raw)
            lower.endsWith(".bz2") -> BZip2CompressorInputStream(raw)
            lower.endsWith(".xz") -> XZInputStream(raw)
            lower.endsWith(".lzma") -> LZMAInputStream(raw)
            else -> raw
        }
    }

    private fun renameExtension(dir: File, fromExt: String, toExt: String) {
        val targetExt = fromExt.lowercase()
        dir.walkTopDown().filter { it.isFile && it.extension.lowercase() == targetExt }.forEach { file ->
            val renamed = File(file.parentFile, "${file.nameWithoutExtension}.$toExt")
            check(file.renameTo(renamed)) { "cannot rename $file to $renamed" }
        }
    }

    private fun <T> downloaded(url: String, directory: File, suffix: String, use: (File) -> T): T {
        val temporary = Files.createTempFile(directory.parentFile.toPath(), ".archive-", suffix).toFile()
        return try {
            downloads.fetch(URI(url), temporary)
            use(temporary)
        } finally {
            temporary.delete()
        }
    }

    internal fun extractZip(archive: File, directory: File) {
        val root = directory.toPath().toAbsolutePath().normalize()
        Files.createDirectories(root)
        ZipFile(archive).use { zip ->
            for (entry in zip.entries().asSequence()) {
                val target = root.resolve(entry.name).normalize()
                require(target.startsWith(root)) { "ZIP entry escapes its collection: ${entry.name}" }
                if (entry.isDirectory) {
                    Files.createDirectories(target)
                } else {
                    Files.createDirectories(target.parent)
                    val checksum = CRC32()
                    CheckedInputStream(zip.getInputStream(entry), checksum).use { input ->
                        Files.newOutputStream(target).use { input.copyTo(it) }
                    }
                    require(checksum.value == entry.crc) { "ZIP entry checksum mismatch: ${entry.name}" }
                }
            }
        }
    }

    // Runs before decompression, so giant members never inflate the cache.
    private fun dropOversized(c: ExternalCollection, dir: File) {
        val cap = c.maxFileMb?.let { it * 1024L * 1024 } ?: return
        val victims = dir.walkTopDown().filter { it.isFile && it.length() > cap }.toList()
        victims.forEach { it.delete() }
        if (victims.isNotEmpty()) log("dropped ${victims.size} file(s) over ${c.maxFileMb}MB from '${c.id}'")
    }

    // Chunked to stay under the argument-length limit.
    private fun decompressInPlace(dir: File) {
        // Some archives store read-only dirs, which forbid replacing the packed file with the plain one.
        run("chmod", "-R", "u+w", dir.absolutePath)
        for (packed in dir.walkTopDown().filter { it.isFile && it.extension == "lzma" }) unpackLzma(packed)
        for ((ext, tool) in DECOMPRESS_TOOLS) {
            val packed = dir.walkTopDown().filter { it.isFile && it.extension == ext }.map { it.absolutePath }.toList()
            if (packed.isEmpty()) continue
            log("decompressing ${packed.size} .$ext instance(s) in '${dir.name}'")
            for (chunk in packed.chunked(500)) runCmd(listOf(tool, "-q", "-f") + chunk)
        }
    }

    internal fun unpackLzma(packed: File) {
        val plain = File(packed.parentFile, packed.name.removeSuffix(".lzma"))
        packed.inputStream().use { raw ->
            LZMAInputStream(raw).use { input -> plain.outputStream().use { input.copyTo(it) } }
        }
        check(packed.delete()) { "cannot remove unpacked instance: $packed" }
    }

    private fun compress(dir: File) {
        val done = CorpusFiles.compressTree(dir, ::log)
        if (done.files > 0) log("compressed ${done.files} instance(s) in '${dir.name}'")
    }

    private fun run(vararg cmd: String) = runCmd(cmd.asList())

    private fun runCmd(cmd: List<String>) {
        val rc = ProcessBuilder(cmd).inheritIO().start().waitFor()
        require(rc == 0) {
            val rendered = if (cmd.size <= MAX_ERROR_ARGS) {
                cmd.joinToString(" ")
            } else {
                cmd.take(ERROR_ARG_PREVIEW).joinToString(" ") + " ... (${cmd.size} args)"
            }
            "command failed (exit $rc): $rendered"
        }
    }

    private fun log(msg: String) = System.err.println("[corpus] $msg")

    private const val MAX_ERROR_ARGS = 10

    private const val ERROR_ARG_PREVIEW = 6
}
