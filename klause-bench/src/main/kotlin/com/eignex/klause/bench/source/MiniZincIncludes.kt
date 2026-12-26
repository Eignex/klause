package com.eignex.klause.bench.source

import java.io.File
import java.nio.file.Files
import java.nio.file.Path

internal object MiniZincIncludes {
    fun includeNames(source: String): List<String> = buildList {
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

    // Resolves transitive local relative `include "..."` dependencies inside [collectionRoot], excluding [model] itself
    // and stdlib includes absent from the collection.
    fun resolveLocal(collectionRoot: File, model: File, includeDirs: List<File>): List<String> {
        val canonicalRoot = collectionRoot.toPath().toRealPath()
        val modelReal = model.toPath().toRealPath()
        require(modelReal.startsWith(canonicalRoot)) { "model outside collection root: $model" }
        val baseDirs = (listOfNotNull(modelReal.parent) + includeDirs.map { it.toPath().toRealPath() }).distinct()
        val visited = HashSet<Path>()
        val dependencies = LinkedHashSet<String>()
        fun walk(current: Path) {
            val actual = current.toRealPath()
            if (!visited.add(actual)) return
            if (actual != modelReal) {
                if (!actual.startsWith(canonicalRoot)) return
                val rel = canonicalRoot.relativize(actual).toString().replace(File.separatorChar, '/')
                dependencies.add(CorpusFiles.plainPath(rel))
            }
            val searchDirs = (listOfNotNull(actual.parent) + baseDirs).distinct()
            val text = CorpusFiles.readText(actual.toFile())
            for (included in includeNames(text)) {
                val rel = runCatching { Path.of(included) }.getOrNull() ?: continue
                if (rel.isAbsolute) continue
                val target = searchDirs.asSequence()
                    .map { it.resolve(rel).normalize() }
                    .firstOrNull { candidate ->
                        candidate.startsWith(canonicalRoot) && Files.isRegularFile(candidate) &&
                            !Files.isSymbolicLink(candidate)
                    }
                if (target != null) walk(target)
            }
        }
        walk(modelReal)
        return dependencies.sorted()
    }
}
