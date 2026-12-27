package com.eignex.klause.bench.source

import java.io.File
import java.io.IOException
import java.nio.channels.FileChannel
import java.nio.file.Files
import java.nio.file.LinkOption.NOFOLLOW_LINKS
import java.nio.file.Path
import java.nio.file.StandardCopyOption.ATOMIC_MOVE
import java.nio.file.StandardCopyOption.COPY_ATTRIBUTES
import java.nio.file.StandardOpenOption.CREATE
import java.nio.file.StandardOpenOption.WRITE
import java.util.concurrent.ConcurrentHashMap

internal class CorpusStore(private val root: File, private val workspace: File = root) {
    fun ensure(id: String, fetch: (File) -> Unit): File = locked(id) { cached(id, replace = false, fetch) }

    fun refresh(id: String, fetch: (File) -> Unit): File = locked(id) { cached(id, replace = true, fetch) }

    fun member(
        id: String,
        relative: String,
        install: (Path, Path) -> Unit = { source, destination -> Files.move(source, destination, ATOMIC_MOVE) },
        fetch: (File) -> File,
    ): File = locked(id) {
        require(relative.split('/').none { it.isEmpty() || it == "." || it == ".." })
        require('\\' !in relative)
        val collection = File(root, id)
        if (!present(collection)) {
            collection.mkdirs()
            File(collection, SELECTIVE).writeText("")
        }
        val plainRelative = CorpusFiles.plainPath(relative)
        val plainTarget = if (plainRelative != relative) File(collection, plainRelative).toPath() else null
        val viewPlain = if (plainRelative != relative && root.canonicalFile != workspace.canonicalFile) {
            File(workspace, "$id/$plainRelative").toPath()
        } else {
            null
        }
        if (viewPlain != null && Files.isRegularFile(viewPlain, NOFOLLOW_LINKS)) return@locked viewPlain.toFile()
        val storedTarget = File(collection, relative).toPath()
        val resolvedRelative = if (plainTarget != null && !Files.isRegularFile(storedTarget, NOFOLLOW_LINKS) &&
            Files.isRegularFile(plainTarget, NOFOLLOW_LINKS)
        ) {
            plainRelative
        } else {
            relative
        }
        val target = File(collection, resolvedRelative).toPath()
        if (!Files.isRegularFile(target, NOFOLLOW_LINKS)) {
            val parent = File(root, ".fetch").toPath()
            Files.createDirectories(parent)
            val staging = Files.createTempDirectory(parent, "$id-member-")
            try {
                val source = fetch(staging.toFile()).toPath()
                require(
                    source.toRealPath().startsWith(staging.toRealPath()) && Files.isRegularFile(source, NOFOLLOW_LINKS),
                )
                Files.createDirectories(target.parent)
                require(target.parent.toRealPath().startsWith(collection.toPath().toRealPath()))
                install(source, target)
            } finally {
                remove(staging)
            }
        }
        if (root.canonicalFile == workspace.canonicalFile) return@locked target.toFile()
        val view = File(workspace, id)
        if (!present(view)) {
            view.mkdirs()
            File(view, SELECTIVE).writeText("")
        }
        val copy = File(workspace, "$id/$resolvedRelative").toPath()
        if (!Files.isRegularFile(copy, NOFOLLOW_LINKS)) {
            Files.createDirectories(copy.parent)
            require(copy.parent.toRealPath().startsWith(view.toPath().toRealPath()))
            CorpusFiles.replace(copy.toFile(), ".member-", ".partial") { staging ->
                Files.delete(staging)
                linkOrCopy(target, staging)
            }
        }
        copy.toFile()
    }

    private fun <T> locked(id: String, action: () -> T): T {
        require(id.matches(Regex("[A-Za-z0-9][A-Za-z0-9._-]*")))
        val key = File(root.canonicalFile, id).path
        return synchronized(locks.computeIfAbsent(key) { Any() }) {
            val lock = File(root, ".locks/$id.lock").toPath()
            Files.createDirectories(lock.parent)
            FileChannel.open(lock, CREATE, WRITE).use { channel ->
                channel.lock().use { action() }
            }
        }
    }

    private fun cached(id: String, replace: Boolean, fetch: (File) -> Unit): File {
        val collection = File(root, id)
        if (replace || !present(collection)) {
            val staging = File(root, ".fetch/$id").toPath()
            remove(staging)
            Files.createDirectories(staging)
            try {
                val content = staging.resolve("collection").toFile()
                fetch(content)
                check(present(content)) { "corpus collection '$id' is empty" }
                if (replace) preserveMatchingPlainFiles(collection.toPath(), content.toPath())
                replaceDirectory(content.toPath(), collection.toPath(), staging)
            } finally {
                remove(staging)
            }
        }
        return if (root.canonicalFile == workspace.canonicalFile) collection else materialize(id, collection, replace)
    }

    private fun materialize(id: String, collection: File, replace: Boolean): File {
        val target = File(workspace, id)
        if (!replace && present(target)) return target
        Files.createDirectories(workspace.toPath())
        val staging = Files.createTempDirectory(workspace.toPath(), ".copy-$id-")
        try {
            val content = staging.resolve("collection")
            val source = collection.toPath()
            Files.walk(source).use { paths ->
                paths.forEach { file ->
                    val destination = content.resolve(source.relativize(file))
                    when {
                        Files.isDirectory(file, NOFOLLOW_LINKS) -> Files.createDirectories(destination)
                        Files.isSymbolicLink(file) -> Files.copy(file, destination, NOFOLLOW_LINKS)
                        else -> linkOrCopy(file, destination)
                    }
                }
            }
            if (replace) preserveMatchingPlainFiles(target.toPath(), content)
            replaceDirectory(content, target.toPath(), staging)
        } finally {
            remove(staging)
        }
        return target
    }

    // Keeps plain siblings already staged beside compressed members when their decoded bytes match the refreshed
    // collection, so earlier planned inputs in the same run do not vanish on a mid-plan refresh.
    private fun preserveMatchingPlainFiles(existing: Path, fresh: Path) {
        if (!Files.isDirectory(existing, NOFOLLOW_LINKS)) return
        Files.walk(existing).use { paths ->
            paths.filter { Files.isRegularFile(it, NOFOLLOW_LINKS) && !CorpusFiles.isCompressed(it.toFile()) }
                .forEach { plain ->
                    val target = fresh.resolve(existing.relativize(plain))
                    val packed = target.resolveSibling(target.fileName.toString() + CorpusFiles.SUFFIX)
                    if (!Files.exists(target, NOFOLLOW_LINKS) && Files.isRegularFile(packed, NOFOLLOW_LINKS) &&
                        sameDecodedContent(plain.toFile(), packed.toFile())
                    ) {
                        Files.createDirectories(target.parent)
                        linkOrCopy(plain, target)
                    }
                }
        }
    }

    private fun sameDecodedContent(plain: File, packed: File): Boolean {
        val plainDigest = plain.inputStream().use { it.sha256Digest() }
        val packedDigest = CorpusFiles.open(packed).use { it.sha256Digest() }
        return plainDigest.bytes == packedDigest.bytes && plainDigest.hex == packedDigest.hex
    }

    // Swaps `source` into `target` atomically under the collection lock, restoring `target` if the move fails.
    private fun replaceDirectory(source: Path, target: Path, staging: Path) {
        val previous = staging.resolve("previous")
        val hadPrevious = Files.exists(target, NOFOLLOW_LINKS)
        if (hadPrevious) Files.move(target, previous, ATOMIC_MOVE)
        var moved = false
        try {
            Files.move(source, target, ATOMIC_MOVE)
            moved = true
        } finally {
            if (!moved && hadPrevious && !Files.exists(target, NOFOLLOW_LINKS)) {
                try {
                    Files.move(previous, target, ATOMIC_MOVE)
                } catch (_: IOException) {
                    // Best-effort rollback; preserve the original failure.
                }
            }
        }
    }

    private fun linkOrCopy(source: Path, destination: Path) {
        try {
            Files.createLink(destination, source)
        } catch (_: IOException) {
            Files.copy(source, destination, COPY_ATTRIBUTES)
        } catch (_: UnsupportedOperationException) {
            Files.copy(source, destination, COPY_ATTRIBUTES)
        }
    }

    private fun present(directory: File): Boolean = directory.isDirectory && directory.list()?.isNotEmpty() == true

    private fun remove(path: Path) {
        if (!Files.exists(path, NOFOLLOW_LINKS)) return
        Files.walk(path).use { paths -> paths.sorted(Comparator.reverseOrder()).forEach { Files.delete(it) } }
    }

    companion object {
        const val SELECTIVE = ".selected-members"
        val locks = ConcurrentHashMap<String, Any>()
    }
}
