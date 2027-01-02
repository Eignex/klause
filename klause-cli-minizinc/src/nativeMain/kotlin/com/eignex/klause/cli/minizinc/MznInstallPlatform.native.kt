@file:OptIn(kotlinx.cinterop.ExperimentalForeignApi::class)

package com.eignex.klause.cli.minizinc

import com.eignex.klause.cli.CliIoException
import kotlinx.cinterop.ByteVar
import kotlinx.cinterop.addressOf
import kotlinx.cinterop.alloc
import kotlinx.cinterop.allocArray
import kotlinx.cinterop.convert
import kotlinx.cinterop.memScoped
import kotlinx.cinterop.pointed
import kotlinx.cinterop.ptr
import kotlinx.cinterop.set
import kotlinx.cinterop.toKString
import kotlinx.cinterop.usePinned
import platform.posix.EEXIST
import platform.posix.ENOENT
import platform.posix.F_OK
import platform.posix.S_IFDIR
import platform.posix.S_IFMT
import platform.posix.X_OK
import platform.posix.access
import platform.posix.closedir
import platform.posix.errno
import platform.posix.fclose
import platform.posix.fopen
import platform.posix.free
import platform.posix.fwrite
import platform.posix.getenv
import platform.posix.mkdir
import platform.posix.opendir
import platform.posix.readdir
import platform.posix.readlink
import platform.posix.realpath
import platform.posix.rmdir
import platform.posix.stat
import platform.posix.strerror
import platform.posix.unlink

private const val MAX_PATH_BYTES = 4096
private const val DIR_MODE = 0x1ED // 0755

internal actual fun defaultMiniZincDir(): String {
    val home = getenv("HOME")?.toKString()?.takeIf { it.isNotBlank() }
        ?: throw CliIoException("HOME is not set; pass --dir <path>")
    return "$home/.minizinc"
}

internal actual fun detectSelfExecutablePath(): String? {
    val explicit = getenv("KLAUSE_BIN")?.toKString()?.takeIf { it.isNotBlank() }
    if (explicit != null) return canonicalPath(explicit) ?: explicit

    readProcSelfExe()?.let { return it }
    return findOnPath()
}

private fun readProcSelfExe(): String? = memScoped {
    val buf = allocArray<ByteVar>(MAX_PATH_BYTES)
    val len = readlink("/proc/self/exe", buf, (MAX_PATH_BYTES - 1).convert()).toInt()
    if (len <= 0) return null
    buf[len] = 0.toByte()
    buf.toKString()
}

private fun findOnPath(): String? {
    val rawPath = getenv("PATH")?.toKString() ?: return null
    for (dir in rawPath.split(':')) {
        if (dir.isBlank()) continue
        for (name in listOf("klause", "klause-cli")) {
            val candidate = "$dir/$name"
            if (access(candidate, X_OK) == 0 && !isDirectory(candidate)) {
                return canonicalPath(candidate) ?: candidate
            }
        }
    }
    return null
}

private fun canonicalPath(path: String): String? {
    val resolved = realpath(path, null) ?: return null
    return try {
        resolved.toKString()
    } finally {
        free(resolved)
    }
}

private fun isDirectory(path: String): Boolean = memScoped {
    val info = alloc<stat>()
    if (stat(path, info.ptr) != 0) return false
    (info.st_mode.toInt() and S_IFMT) == S_IFDIR
}

internal actual fun ensureDirectory(path: String) {
    if (path.isEmpty()) return
    val normalized = path.trimEnd('/')
    if (normalized.isEmpty()) return
    var index = if (normalized.startsWith("/")) 1 else 0
    while (index <= normalized.length) {
        val next = normalized.indexOf('/', index).let { if (it < 0) normalized.length else it }
        val prefix = normalized.substring(0, next)
        if (prefix.isNotEmpty() && mkdir(prefix, DIR_MODE.convert()) != 0 && errno != EEXIST) {
            throw CliIoException("cannot create directory `$prefix`: ${posixError()}")
        }
        index = next + 1
    }
}

internal actual fun writeTextFile(path: String, content: String) {
    val parent = path.substringBeforeLast('/', "")
    if (parent.isNotEmpty()) ensureDirectory(parent)
    val file = fopen(path, "wb") ?: throw CliIoException("cannot write `$path`: ${posixError()}")
    try {
        val bytes = content.encodeToByteArray()
        if (bytes.isNotEmpty()) {
            val written = bytes.usePinned { fwrite(it.addressOf(0), 1u, bytes.size.convert(), file) }
            if (written.toLong() != bytes.size.toLong()) {
                throw CliIoException("cannot write `$path`: ${posixError()}")
            }
        }
    } finally {
        fclose(file)
    }
}

internal actual fun deleteFileIfExists(path: String): Boolean {
    if (unlink(path) == 0) return true
    if (errno == ENOENT) return false
    throw CliIoException("cannot remove `$path`: ${posixError()}")
}

internal actual fun deleteDirectoryRecursively(path: String): Boolean {
    if (access(path, F_OK) != 0) return false
    val dir = opendir(path) ?: throw CliIoException("cannot open directory `$path`: ${posixError()}")
    try {
        while (true) {
            val entry = readdir(dir) ?: break
            val name = entry.pointed.d_name.toKString()
            if (name == "." || name == "..") continue
            val child = "$path/$name"
            if (isDirectory(child)) {
                deleteDirectoryRecursively(child)
            } else {
                deleteFileIfExists(child)
            }
        }
    } finally {
        closedir(dir)
    }
    if (rmdir(path) != 0 && errno != ENOENT) {
        throw CliIoException("cannot remove directory `$path`: ${posixError()}")
    }
    return true
}

internal actual fun pathSeparator(): String = "/"

private fun posixError(): String = strerror(errno)?.toKString() ?: "error $errno"
