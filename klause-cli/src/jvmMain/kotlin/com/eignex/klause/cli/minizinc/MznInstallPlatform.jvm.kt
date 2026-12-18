package com.eignex.klause.cli.minizinc

import com.eignex.klause.cli.CliIoException
import com.eignex.util.process.processProperty
import java.io.File
import java.io.IOException
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.Paths

internal actual fun defaultMiniZincDir(): String {
    val isWindows = System.getProperty("os.name").orEmpty().startsWith("Windows", ignoreCase = true)
    if (isWindows) {
        val appData = System.getenv("APPDATA")?.takeIf { it.isNotBlank() }
        if (appData != null) return "$appData\\MiniZinc"
        return "${System.getProperty("user.home")}\\.minizinc"
    }
    return "${System.getProperty("user.home")}/.minizinc"
}

internal actual fun detectSelfExecutablePath(): String? {
    val explicit = processProperty("klause.bin")?.takeIf { it.isNotBlank() }
    if (explicit != null) return File(explicit).canonicalPath

    val jarFile = runCatching {
        MiniZincInstaller::class.java.protectionDomain?.codeSource?.location?.toURI()?.let(::File)
    }.getOrNull()
    if (jarFile != null && jarFile.isFile) {
        val distRoot = jarFile.parentFile?.parentFile
        val isWindows = System.getProperty("os.name").orEmpty().startsWith("Windows", ignoreCase = true)
        val launcherName = if (isWindows) "klause-cli.bat" else "klause-cli"
        val launcher = distRoot?.resolve("bin/$launcherName")
        if (launcher != null && launcher.isFile && (isWindows || launcher.canExecute())) {
            return launcher.canonicalPath
        }
    }
    return findOnPath()
}

private fun findOnPath(): String? {
    val rawPath = System.getenv("PATH") ?: return null
    val isWindows = System.getProperty("os.name").orEmpty().startsWith("Windows", ignoreCase = true)
    val names = if (isWindows) {
        listOf("klause.exe", "klause.bat", "klause-cli.bat")
    } else {
        listOf("klause", "klause-cli")
    }
    for (dir in rawPath.split(File.pathSeparatorChar)) {
        if (dir.isBlank()) continue
        for (name in names) {
            val candidate = File(dir, name)
            if (candidate.isFile && (isWindows || candidate.canExecute())) {
                return candidate.canonicalPath
            }
        }
    }
    return null
}

internal actual fun ensureDirectory(path: String) {
    try {
        Files.createDirectories(Paths.get(path))
    } catch (error: IOException) {
        throw CliIoException("cannot create directory `$path`: ${error.message}", error)
    }
}

internal actual fun writeTextFile(path: String, content: String) {
    try {
        val target = Paths.get(path)
        target.parent?.let(Files::createDirectories)
        Files.writeString(target, content, Charsets.UTF_8)
    } catch (error: IOException) {
        throw CliIoException("cannot write `$path`: ${error.message}", error)
    }
}

internal actual fun deleteFileIfExists(path: String): Boolean = try {
    Files.deleteIfExists(Paths.get(path))
} catch (error: IOException) {
    throw CliIoException("cannot remove `$path`: ${error.message}", error)
}

internal actual fun deleteDirectoryRecursively(path: String): Boolean {
    val root = Paths.get(path)
    if (!Files.exists(root)) return false
    try {
        Files.walk(root).use { stream ->
            val paths = stream.sorted(Comparator.reverseOrder()).toList()
            for (entry: Path in paths) {
                Files.deleteIfExists(entry)
            }
        }
        return true
    } catch (error: IOException) {
        throw CliIoException("cannot remove directory `$path`: ${error.message}", error)
    }
}

internal actual fun pathSeparator(): String = File.separator
