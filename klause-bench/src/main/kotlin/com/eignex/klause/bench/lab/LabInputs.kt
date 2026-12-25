package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.catalog.ProblemRef
import com.eignex.klause.bench.catalog.ProblemSource
import com.eignex.klause.bench.source.CorpusCache
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.bench.source.CorpusIndex
import com.eignex.klause.bench.source.sha256Digest
import com.eignex.lab.bench.BenchCase
import com.eignex.lab.bench.BenchContext
import com.eignex.lab.bench.BenchInput
import com.eignex.lab.bench.BenchInputRoot
import com.eignex.lab.bench.WorkspaceChecksums
import java.io.File
import java.nio.file.Files
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import java.nio.file.StandardCopyOption.REPLACE_EXISTING
import java.security.MessageDigest
import java.util.HexFormat

internal object LabInputs {
    const val RUNTIME = "klause-bench/build/lab-runtime/minizinc"
    internal const val PORTABLE_CORPUS_DIR = ".portable"

    fun resolve(
        ref: ProblemRef,
        inputOnly: Boolean = false,
        accounting: CorpusCache.Batch? = null,
    ): List<BenchInput> = indexed(ref) ?: materialized(ref, inputOnly, accounting)

    // The lab fetches each input by content hash for the case that needs it, and verify checks it before the solve.
    // MiniZinc models stay materialized: their include directories and dependency scan need real trees and content.
    // When declared inputs are off, locally present sources still materialize so unpacking and staging run locally,
    // while absent indexed sources stay declared instead of fetching the collection.
    internal fun indexed(ref: ProblemRef): List<BenchInput>? {
        if (ref.format == Format.MINIZINC) return null
        val sources = listOf(ref.source to "model") + listOfNotNull(ref.data?.let { it to "data" })
        if (!CorpusFetcher.declaredInputs && sources.all { (source, _) -> isMaterialized(source) }) return null
        return sources.map { (source, role) ->
            declared(source, role) ?: return null
        }.distinct()
    }

    private fun isMaterialized(source: ProblemSource): Boolean = when (source) {
        is ProblemSource.External -> CorpusFetcher.materialized(source.collection, source.relPath) != null
        else -> true
    }

    private fun declared(source: ProblemSource, role: String): BenchInput? {
        if (source !is ProblemSource.External) return null
        val collection = source.collection
        val index = CorpusFetcher.knownIndex(collection)
        val entry = if (index != null) {
            index.entry(CorpusFiles.plainPath(source.relPath))
        } else {
            val view = CorpusFetcher.indexed(collection) ?: return null
            val selected = view.entry(CorpusFetcher.resolve(source) { view.root }) ?: return null
            view.index.entry(CorpusFiles.plainPath(selected.path))
        } ?: return null
        val path = "${collection.id}/${entry.path}"
        val declaredPath = if (portable(path)) {
            path
        } else {
            portableCorpusPath(entry.path.substringAfterLast('/'), entry.sha256)
        }
        return BenchInput(declaredPath, BenchInputRoot.CORPUS, role, entry.sha256)
    }

    private fun materialized(
        ref: ProblemRef,
        inputOnly: Boolean,
        accounting: CorpusCache.Batch?,
    ): List<BenchInput> = buildList {
        fun sourceInput(source: ProblemSource, role: String): Path {
            val file = CorpusFetcher.resolve(source)
            val expected = if (ref.format == Format.MINIZINC) null else indexedContent(source, file)
            return file.toPath().also { add(input(it, role, expected, accounting)) }
        }
        val model = sourceInput(ref.source, "model")
        ref.data?.let { sourceInput(it, "data") }
        if (ref.format == Format.MINIZINC) {
            val collectionIncludes = CorpusFetcher.includeDirs(ref.source).map { it.toPath() }
            val directories = (listOf(model.parent) + collectionIncludes).distinct()
            for (directory in directories) {
                add(input(directory, "include", accounting = accounting))
            }
            val visited = HashSet<Path>()
            fun dependencies(file: Path) {
                val actual = file.toRealPath()
                if (!visited.add(actual)) return
                add(input(actual, "dependency", accounting = accounting))
                for (included in includeNames(Files.readString(actual))) {
                    val name = Path.of(included)
                    require(!name.isAbsolute) { "MiniZinc includes must be relative: $name" }
                    val dependency = (listOf(actual.parent) + directories).map { it.resolve(name) }
                        .firstOrNull(Files::isRegularFile)
                    dependency?.let(::dependencies)
                }
            }
            dependencies(model)
            if (!inputOnly) {
                val runtime = CorpusFetcher.workspaceRoot().toPath().resolve(RUNTIME)
                require(Files.isExecutable(runtime.resolve("bin/minizinc"))) { "Run :klause-bench:prepareLabRuntime" }
                add(input(runtime, "compiler", accounting = accounting))
            }
        }
    }.distinct()

    private fun indexedContent(source: ProblemSource, file: File): CorpusIndex.Entry? {
        val collection = (source as? ProblemSource.External)?.collection ?: return null
        val index = CorpusFetcher.knownIndex(collection) ?: return null
        val relative = file.relativeTo(File(CorpusFetcher.cacheRoot, collection.id)).invariantSeparatorsPath
        return index.entry(CorpusFiles.plainPath(relative))
    }

    internal fun includeNames(source: String): List<String> = buildList {
        var index = 0
        var include = false
        while (index < source.length) {
            when {
                source[index].isWhitespace() -> index++

                source[index] == '%' -> index = source.indexOf('\n', index).takeIf { it >= 0 } ?: source.length

                source.startsWith("/*", index) ->
                    index = source.indexOf("*/", index + 2).takeIf { it >= 0 }?.plus(2) ?: source.length

                source[index] == '"' -> {
                    index++
                    val value = StringBuilder()
                    while (index < source.length && source[index] != '"') {
                        if (source[index] == '\\' && index + 1 < source.length) index++
                        value.append(source[index++])
                    }
                    if (index < source.length && include) add(value.toString())
                    if (index < source.length) index++
                    include = false
                }

                source[index].isLetter() || source[index] == '_' -> {
                    val start = index++
                    while (index < source.length && (source[index].isLetterOrDigit() || source[index] == '_')) index++
                    include = source.substring(start, index) == "include"
                }

                else -> {
                    include = false
                    index++
                }
            }
        }
    }

    private fun portable(path: String): Boolean = path.none { it == ':' || it == '\\' || it.isISOControl() }

    private fun input(
        path: Path,
        role: String,
        expected: CorpusIndex.Entry? = null,
        accounting: CorpusCache.Batch? = null,
    ): BenchInput {
        val actual = path.toRealPath()
        val source = CorpusFetcher.workspaceRoot().toPath().toRealPath()
        val root = if (actual.startsWith(source)) source else CorpusFetcher.cacheRoot.toPath().toRealPath()
        require(actual.startsWith(root)) { "Input outside source and corpus: $actual" }
        val packed = actual.takeIf {
            Files.isRegularFile(it) && CorpusFiles.isCompressed(it.toFile()) &&
                CorpusFiles.formatExtension(it.toFile()) in CorpusFiles.COMPRESSIBLE
        }
        val logical = if (packed == null) {
            actual
        } else {
            actual.resolveSibling(CorpusFiles.plainPath(actual.fileName.toString()))
        }
        val relative = root.relativize(logical).invariantPath()
        fun declare(content: Path): BenchInput {
            val sha256 = if (Files.isRegularFile(content)) hash(content) else null
            if (expected != null) {
                require(sha256 == expected.sha256 && Files.size(content) == expected.bytes) {
                    "Input checksum mismatch: $relative"
                }
            }
            if (!portable(relative)) {
                requireNotNull(sha256) { "Input directory requires a portable name: $relative" }
                val stagedRelative = if (root == source) {
                    portableSourcePath(logical.fileName.toString(), sha256)
                } else {
                    portableCorpusPath(logical.fileName.toString(), sha256)
                }
                val cache = if (root != source) accounting?.cache() ?: CorpusFetcher.cache() else null
                val staged = stage(root, stagedRelative, content, sha256, packed, cache)
                if (cache != null) recordStaged(actual.toFile(), staged, cache, accounting)
                return BenchInput(
                    root.relativize(staged.path).invariantPath(),
                    if (root == source) BenchInputRoot.SOURCE else BenchInputRoot.CORPUS,
                    role,
                    sha256,
                )
            }
            if (packed != null) {
                val cache = if (root != source) accounting?.cache() ?: CorpusFetcher.cache() else null
                copyVerified(content, logical, requireNotNull(sha256), cache = cache)
            }
            return BenchInput(
                relative,
                if (root == source) BenchInputRoot.SOURCE else BenchInputRoot.CORPUS,
                role,
                sha256,
            )
        }
        return if (packed == null) {
            declare(actual)
        } else {
            CorpusFiles.withPlainFile(packed.toFile()) { declare(it.toPath()) }
        }
    }

    private fun recordStaged(
        sourceFile: File,
        staged: Staged,
        cache: CorpusCache,
        accounting: CorpusCache.Batch?,
    ) {
        if (accounting != null) {
            accounting.markUsedUnder(sourceFile)
            accounting.markUsedUnder(staged.path.toFile())
            if (staged.changed) accounting.requestEnforce()
            return
        }
        cache.markUsedUnder(sourceFile)
        cache.markUsedUnder(staged.path.toFile())
        if (staged.changed) cache.enforce()
    }

    internal fun portableCorpusPath(name: String, sha256: String): String =
        "$PORTABLE_CORPUS_DIR/$sha256/input-${portableName(name)}"

    private fun portableSourcePath(name: String, sha256: String): String =
        "klause-bench/build/lab-inputs/$sha256/input-${portableName(name)}"

    private fun portableName(name: String): String = name.map {
        if (it in 'a'..'z' || it in 'A'..'Z' || it in '0'..'9' || it in "._-") it else '_'
    }.joinToString("").takeLast(160)

    private data class Staged(val path: Path, val changed: Boolean)

    private fun stage(
        root: Path,
        stagedRelative: String,
        content: Path,
        sha256: String,
        packed: Path?,
        cache: CorpusCache?,
    ): Staged {
        val staged = root.resolve(stagedRelative)
        Files.createDirectories(staged.parent)
        require(staged.parent.toRealPath().startsWith(root)) { "Input staging escapes root" }
        var changed = copyVerified(content, staged, sha256, cache = cache)
        if (packed != null) {
            val sibling = staged.resolveSibling(staged.fileName.toString() + CorpusFiles.SUFFIX)
            val packedChanged = copyVerified(packed, sibling, sha256, CorpusFiles.SUFFIX, cache = cache) { file ->
                CorpusFiles.open(file.toFile()).use { it.sha256Digest().hex }
            }
            changed = changed || packedChanged
        }
        require(staged.toRealPath().startsWith(root)) { "Input staging escapes root" }
        return Staged(staged, changed)
    }

    private fun copyVerified(
        content: Path,
        target: Path,
        sha256: String,
        suffix: String = ".tmp",
        cache: CorpusCache? = null,
        checksum: (Path) -> String = ::hash,
    ): Boolean {
        fun matches(): Boolean = Files.isRegularFile(target, NOFOLLOW_LINKS) &&
            runCatching { checksum(target) }.getOrNull() == sha256
        if (matches()) return false
        if (cache == null) {
            CorpusFiles.replace(target.toFile(), ".input-", suffix) { pending ->
                Files.copy(content, pending, REPLACE_EXISTING)
                require(checksum(pending) == sha256) { "Input changed while staging: $target" }
            }
            return true
        }
        val staging = CorpusFiles.stagingRoot.toPath()
        Files.createDirectories(staging)
        val pending = Files.createTempFile(staging, ".input-", suffix)
        try {
            Files.copy(content, pending, REPLACE_EXISTING)
            require(checksum(pending) == sha256) { "Input changed while staging: $target" }
            return cache.commitFile(target, pending, Files.size(pending), ::matches)
        } finally {
            Files.deleteIfExists(pending)
        }
    }

    private fun Path.invariantPath(): String = toString().replace(File.separatorChar, '/')

    fun path(input: BenchInput, context: BenchContext): Path {
        val root = requireNotNull(
            if (input.root == BenchInputRoot.SOURCE) context.worktree else context.corpusDirectory,
        ).toRealPath()
        return root.resolve(input.path).toRealPath().also { require(it.startsWith(root)) { "Input escapes its root" } }
    }

    fun verify(case: BenchCase, context: BenchContext, cacheDirectory: Path? = WorkspaceChecksums.directory()) {
        val root = context.worktree ?: context.corpusDirectory ?: context.outputDirectory
        WorkspaceChecksums(root, cacheDirectory).use { checksums ->
            case.inputs.forEachIndexed { index, input ->
                val file = path(input, context)
                input.sha256?.let {
                    require(
                        Files.isRegularFile(file) && checksums.canonicalChecksum(file) == it,
                    ) { "Input checksum mismatch: ${input.path}" }
                }
                case.attributes["inputTree.$index"]?.let { expected ->
                    val cache = System.getenv("LAB_WORKSPACE_CACHE")?.let { storage ->
                        Path.of(storage, "compiler-inputs")
                    }
                    val compiler = cache != null && input.root == BenchInputRoot.SOURCE && input.role == "compiler"
                    val matches = Files.isDirectory(file) && if (compiler) {
                        CompilerInputReceipts(requireNotNull(cache)).matches(file, expected)
                    } else {
                        treeHash(file, cacheDirectory) == expected
                    }
                    require(matches) { "Input tree changed: ${input.path}" }
                }
            }
        }
    }

    fun treeHashes(
        inputs: List<BenchInput>,
        compilerTrees: MutableMap<Path, String> = mutableMapOf(),
    ): Map<String, String> {
        if (inputs.all { it.sha256 != null }) return emptyMap()
        return buildMap {
            inputs.forEachIndexed { index, input ->
                if (input.sha256 != null) return@forEachIndexed
                val root = if (input.root == BenchInputRoot.SOURCE) {
                    CorpusFetcher.workspaceRoot().toPath()
                } else {
                    CorpusFetcher.cacheRoot.toPath()
                }
                val path = root.resolve(input.path)
                if (Files.isDirectory(path)) {
                    val hash = if (input.root == BenchInputRoot.SOURCE && input.role == "compiler") {
                        compilerTrees.getOrPut(path.toRealPath()) { treeHash(path) }
                    } else {
                        treeHash(path)
                    }
                    put("inputTree.$index", hash)
                }
            }
        }
    }

    internal fun treeHash(directory: Path): String = treeHash(directory, WorkspaceChecksums.directory())

    internal fun treeHash(directory: Path, cacheDirectory: Path?): String =
        WorkspaceChecksums(directory, cacheDirectory).use { checksums ->
            val canonical = directory.toRealPath()
            val digest = MessageDigest.getInstance("SHA-256")
            Files.walk(directory).use { files ->
                files.filter(Files::isRegularFile).sorted().forEach { file ->
                    val actual = file.toRealPath()
                    require(actual.startsWith(canonical)) { "Input tree contains an escaping link" }
                    digest.update(directory.relativize(file).toString().replace('\\', '/').toByteArray())
                    digest.update(0.toByte())
                    digest.update(checksums.canonicalChecksum(actual).toByteArray())
                    digest.update(0.toByte())
                }
            }
            HexFormat.of().formatHex(digest.digest())
        }

    private fun hash(path: Path): String = Files.newInputStream(path).use { it.sha256Digest(DEFAULT_BUFFER_SIZE).hex }
}
