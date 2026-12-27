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
    ): List<BenchInput> {
        if (!CorpusFetcher.materializeInputs) {
            return indexed(ref, inputOnly) ?: materialized(ref, inputOnly, accounting)
        }
        val missingPaths = CorpusFetcher.materializeInputPaths
        if (missingPaths != null) {
            val declared = indexed(ref, inputOnly, forceDeclared = true)
            if (declared != null && declared.none { it.root == BenchInputRoot.CORPUS && it.path in missingPaths }) {
                return declared
            }
        }
        return materialized(ref, inputOnly, accounting)
    }

    // The lab fetches each input by content hash for the case that needs it, and verify checks it before the solve.
    // MiniZinc models declare their include directories as checksummed trees only when the lab enables declared trees.
    // When declared inputs are off, locally present sources still materialize so unpacking and staging run locally,
    // while absent indexed sources stay declared instead of fetching the collection.
    internal fun indexed(
        ref: ProblemRef,
        inputOnly: Boolean = false,
        forceDeclared: Boolean = false,
    ): List<BenchInput>? {
        if (ref.format == Format.MINIZINC) return indexedMiniZinc(ref, inputOnly, forceDeclared)
        val sources = listOf(ref.source to "model") + listOfNotNull(ref.data?.let { it to "data" })
        if (!forceDeclared && !CorpusFetcher.declaredInputs && sources.all { (source, _) -> isMaterialized(source) }) {
            return null
        }
        return sources.map { (source, role) ->
            declared(source, role) ?: return null
        }.distinct()
    }

    private fun indexedMiniZinc(ref: ProblemRef, inputOnly: Boolean, forceDeclared: Boolean): List<BenchInput>? {
        if (!forceDeclared && (!CorpusFetcher.declaredInputs || !CorpusFetcher.declaredTrees)) return null
        val modelSource = ref.source as? ProblemSource.External ?: return null
        if (!modelSource.collection.includesWithinDeclaredDirs) return null
        val modelEntry = knownEntry(modelSource) ?: return null
        val modelPath = "${modelSource.collection.id}/${modelEntry.path}"
        if (!portable(modelPath)) return null
        val data = ref.data?.let { declaredMiniZincData(it) ?: return null }
        val modelDir = modelEntry.path.substringBeforeLast('/', "")
        if (modelDir.isEmpty()) return null
        val modelIndex = CorpusFetcher.knownIndex(modelSource.collection) ?: return null
        val (trees, includedFiles) = declaredIncludeTrees(modelSource, modelDir, modelIndex) ?: return null
        val model = BenchInput(modelPath, BenchInputRoot.CORPUS, "model", modelEntry.sha256)
        return buildList {
            add(model)
            if (data != null && data.path != model.path) add(data)
            addAll(trees)
            val existing = mapTo(HashSet()) { it.path }
            for ((relPath, sha256) in includedFiles) {
                val fullPath = "${modelSource.collection.id}/$relPath"
                if (existing.add(fullPath)) {
                    add(BenchInput(fullPath, BenchInputRoot.CORPUS, "dependency", sha256))
                }
            }
            if (!inputOnly) {
                val runtime = CorpusFetcher.workspaceRoot().toPath().resolve(RUNTIME)
                require(Files.isExecutable(runtime.resolve("bin/minizinc"))) { "Run :klause-bench:prepareLabRuntime" }
                add(BenchInput(RUNTIME, BenchInputRoot.SOURCE, "compiler"))
            }
        }
    }

    private fun knownEntry(source: ProblemSource.External): CorpusIndex.Entry? =
        CorpusFetcher.knownIndex(source.collection)?.entry(CorpusFiles.plainPath(source.relPath))

    private fun declaredMiniZincData(source: ProblemSource): BenchInput? {
        val external = source as? ProblemSource.External ?: return null
        val entry = knownEntry(external) ?: return null
        val path = "${external.collection.id}/${entry.path}"
        return if (portable(path)) BenchInput(path, BenchInputRoot.CORPUS, "data", entry.sha256) else null
    }

    private fun declaredIncludeTrees(
        modelSource: ProblemSource.External,
        modelDir: String,
        modelIndex: CorpusIndex,
    ): Pair<List<BenchInput>, Map<String, String>>? {
        val collectionId = modelSource.collection.id
        val includeDirs = (listOf(modelDir) + modelSource.collection.includeDirs.map { it.trim('/') })
            .filter { it.isNotEmpty() }
            .distinct()
        val includedFiles = LinkedHashMap<String, String>()
        val trees = ArrayList<BenchInput>(includeDirs.size)
        for (dir in includeDirs) {
            val prefix = "$dir/"
            val members = modelIndex.files.filter {
                it.path.startsWith(prefix) && it.path != ".git" && !it.path.startsWith(".git/")
            }
            if (members.isEmpty()) continue
            val treePath = "$collectionId/$dir"
            if (!portable(treePath) || members.any { !portable("$collectionId/${it.path}") }) return null
            val treeMembers = LinkedHashMap<String, String>(members.size)
            for (member in members) {
                treeMembers[member.path.removePrefix(prefix)] = member.sha256
                includedFiles[member.path] = member.sha256
            }
            trees.add(BenchInput(treePath, BenchInputRoot.CORPUS, "include", treeSha256(treeMembers)))
        }
        return trees to includedFiles
    }

    private fun isMaterialized(source: ProblemSource): Boolean = when (source) {
        is ProblemSource.External -> CorpusFetcher.materialized(source.collection, source.relPath) != null
        is ProblemSource.MpsRelaxation -> isMaterialized(source.source)
        else -> true
    }

    private fun unwrapDeferredTransform(source: ProblemSource): ProblemSource = when (source) {
        is ProblemSource.MpsRelaxation -> unwrapDeferredTransform(source.source)
        else -> source
    }

    private fun declared(source: ProblemSource, role: String): BenchInput? {
        val raw = unwrapDeferredTransform(source)
        if (raw !is ProblemSource.External) return null
        val collection = raw.collection
        val index = CorpusFetcher.knownIndex(collection)
        val entry = if (index != null) {
            index.entry(CorpusFiles.plainPath(raw.relPath))
        } else {
            val view = CorpusFetcher.indexed(collection) ?: return null
            val selected = view.entry(CorpusFetcher.resolve(raw) { view.root }) ?: return null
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
            val raw = unwrapDeferredTransform(source)
            var file = CorpusFetcher.resolve(raw)
            val expected = if (ref.format == Format.MINIZINC) null else indexedContent(raw, file)
            if (expected != null && CorpusFetcher.materializeInputs && raw is ProblemSource.External &&
                !matchesExpected(file, expected) && CorpusFetcher.refresh(raw.collection)
            ) {
                file = CorpusFetcher.resolve(raw)
            }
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

    private fun matchesExpected(file: File, expected: CorpusIndex.Entry): Boolean {
        val digest = CorpusFiles.open(file).use { it.sha256Digest() }
        return digest.hex == expected.sha256 && digest.bytes == expected.bytes
    }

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
        val declaredTrees = declaredTreeInputs(case.inputs)
        WorkspaceChecksums(root, cacheDirectory).use { checksums ->
            case.inputs.forEachIndexed { index, input ->
                val file = path(input, context)
                input.sha256?.let { expected ->
                    val members = declaredTrees[input]
                    val matches = if (members != null) {
                        Files.isDirectory(file) &&
                            treeSha256(members) == expected &&
                            actualTreeSha256(file, checksums) == expected
                    } else {
                        Files.isRegularFile(file) && checksums.canonicalChecksum(file) == expected
                    }
                    require(matches) {
                        if (members != null) "Input tree changed: ${input.path}"
                        else "Input checksum mismatch: ${input.path}"
                    }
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

    private fun declaredTreeInputs(inputs: List<BenchInput>): Map<BenchInput, Map<String, String>> {
        val declared = inputs.filter { it.sha256 != null }
        if (declared.size < 2) return emptyMap()
        val byRootAndPath = declared.groupBy { it.root to it.path }
        val treeInputs = HashSet<BenchInput>()
        for (entry in declared) {
            var slash = entry.path.lastIndexOf('/')
            while (slash > 0) {
                byRootAndPath[entry.root to entry.path.substring(0, slash)]?.let(treeInputs::addAll)
                slash = entry.path.lastIndexOf('/', slash - 1)
            }
        }
        if (treeInputs.isEmpty()) return emptyMap()
        val trees = treeInputs.associateWith { LinkedHashMap<String, String>() }
        for (entry in declared) {
            if (entry !in treeInputs) recordTreeMembers(entry, byRootAndPath, treeInputs, trees)
        }
        return trees
    }

    private fun recordTreeMembers(
        entry: BenchInput,
        byRootAndPath: Map<Pair<BenchInputRoot, String>, List<BenchInput>>,
        treeInputs: Set<BenchInput>,
        trees: Map<BenchInput, MutableMap<String, String>>,
    ) {
        val sha = requireNotNull(entry.sha256)
        var slash = entry.path.lastIndexOf('/')
        while (slash > 0) {
            val parent = entry.path.substring(0, slash)
            byRootAndPath[entry.root to parent]?.forEach { tree ->
                if (tree in treeInputs) {
                    val prev = trees.getValue(tree).put(entry.path.removePrefix("$parent/"), sha)
                    require(prev == null || prev == sha) { "Declared input checksums differ: ${entry.path}" }
                }
            }
            slash = entry.path.lastIndexOf('/', slash - 1)
        }
    }

    private fun actualTreeSha256(directory: Path, checksums: WorkspaceChecksums): String {
        val canonical = directory.toRealPath()
        val files = LinkedHashMap<String, String>()
        Files.walk(directory).use { stream ->
            stream.filter(Files::isRegularFile).forEach { file ->
                val actual = file.toRealPath()
                require(actual.startsWith(canonical)) { "Input tree contains an escaping link" }
                files[directory.relativize(file).toString().replace('\\', '/')] = checksums.canonicalChecksum(actual)
            }
        }
        return treeSha256(files)
    }

    internal fun treeSha256(files: Map<String, String>): String {
        require(files.isNotEmpty()) { "A declared tree needs at least one file" }
        val digest = MessageDigest.getInstance("SHA-256")
        for ((path, sha) in files.toSortedMap()) {
            digest.update(path.toByteArray(Charsets.UTF_8))
            digest.update(0.toByte())
            digest.update(sha.toByteArray(Charsets.US_ASCII))
            digest.update(0.toByte())
        }
        return HexFormat.of().formatHex(digest.digest())
    }

    private fun hash(path: Path): String = Files.newInputStream(path).use { it.sha256Digest(DEFAULT_BUFFER_SIZE).hex }
}
