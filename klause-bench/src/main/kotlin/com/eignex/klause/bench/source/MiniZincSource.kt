package com.eignex.klause.bench.source

import java.io.File
import java.nio.file.Files
import java.nio.file.Path

internal fun readMinizincWithIncludes(file: File, includeDirs: List<File>): String = buildString {
    val directories = (listOfNotNull(file.parentFile) + includeDirs).distinct().map { it.toPath() }
    visitMiniZincSources(file.toPath(), directories, staging = false) { path ->
        if (isNotEmpty()) append('\n')
        CorpusFiles.readText(path.toFile()).also { append(it) }
    }
}

// Staging resolves links before following includes and refuses absolute paths. Classification only follows
// relative includes and looks beside the file as named, even when it is a link.
internal fun visitMiniZincSources(model: Path, directories: List<Path>, staging: Boolean, read: (Path) -> String) {
    val visited = HashSet<Path>()
    fun visit(file: Path) {
        val real = if (staging) file.toRealPath() else runCatching { file.toRealPath() }.getOrElse { file.normalize() }
        if (!visited.add(real)) return
        val current = if (staging) real else file
        val search = listOfNotNull(current.parent) + directories
        for (included in includeNames(read(current))) {
            val name = Path.of(included)
            require(!staging || !name.isAbsolute) { "MiniZinc includes must be relative: $name" }
            if (name.isAbsolute) continue
            search.firstNotNullOfOrNull { it.resolve(name).takeIf(Files::isRegularFile) }?.let(::visit)
        }
    }
    visit(model)
}

internal fun includeNames(source: String): List<String> = buildList {
    scanMiniZinc(source, includes = this)
}

internal fun stripMinizincComments(source: String): String = buildString(source.length) {
    scanMiniZinc(source, code = this)
}

private fun scanMiniZinc(source: String, includes: MutableList<String>? = null, code: StringBuilder? = null) {
    var i = 0
    var include = false
    while (i < source.length) {
        val start = i
        val c = source[i++]
        when {
            c == '%' -> i = source.indexOf('\n', i).takeIf { it >= 0 } ?: source.length
            c == '/' && source.getOrNull(i) == '*' -> {
                i = source.indexOf("*/", i + 1).takeIf { it >= 0 }?.plus(2) ?: source.length
                code?.append(' ')
            }
            c == '"' -> {
                val name = if (include) StringBuilder() else null
                while (i < source.length && source[i] != '"') {
                    if (source[i] == '\\' && i + 1 < source.length) i++
                    name?.append(source[i])
                    i++
                }
                if (i < source.length) {
                    if (name != null) includes?.add(name.toString())
                    i++
                }
                code?.append(source, start, i)
                include = false
            }
            includes != null && (c.isLetter() || c == '_') -> {
                while (i < source.length && (source[i].isLetterOrDigit() || source[i] == '_')) i++
                include = i - start == "include".length && source.startsWith("include", start)
            }
            else -> {
                if (!c.isWhitespace()) include = false
                code?.append(c)
            }
        }
    }
}
