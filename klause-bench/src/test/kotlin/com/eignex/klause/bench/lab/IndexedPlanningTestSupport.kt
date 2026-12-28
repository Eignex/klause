package com.eignex.klause.bench.lab

import com.eignex.klause.bench.catalog.Category
import com.eignex.klause.bench.catalog.ExternalCollection
import com.eignex.klause.bench.catalog.FetchMethod
import com.eignex.klause.bench.catalog.Format
import com.eignex.klause.bench.source.CorpusSelection
import com.eignex.klause.bench.withSystemProperties
import com.eignex.lab.bench.BenchInput
import java.io.File
import java.nio.file.Files
import java.security.MessageDigest
import java.util.HexFormat

// Fetching this collection fails at once, so a plan that touches its bytes fails the test.
internal val collection = ExternalCollection(
    "indexed-fixture",
    "unused",
    "test",
    "indexed planning fixture",
    FetchMethod.Tar,
)

internal val files = mapOf(
    "set/family-a/one.cnf" to "p cnf 1 1\n-1 0\n",
    "set/family-a/two.cnf" to "p cnf 1 1\n1 0\n",
    "set/family-b/three.cnf" to "p cnf 1 2\n1 0\n-1 0\n",
    "set/README" to "not an instance",
)

internal fun select() = CorpusSelection.select(
    collection,
    CorpusSelection.Layout.Flat("set", "cnf"),
    CorpusSelection.Selection(),
    Category.SAT,
    format = Format.DIMACS,
)

internal fun planned(cache: File, declared: Boolean): List<BenchInput> = withProperties(cache, declared) {
    select().flatMap { LabInputs.resolve(it, inputOnly = true) }
}

internal fun write(collectionRoot: File) {
    for ((path, text) in files) File(collectionRoot, path).apply { parentFile.mkdirs() }.writeText(text)
}

internal fun sha256(text: String) =
    HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(text.toByteArray()))

internal fun <T> withProperties(cache: File, declared: Boolean, block: () -> T): T = withSystemProperties(
    "klause.bench.corpusCache" to cache.path,
    "klause.bench.declaredInputs" to declared.toString(),
    block = block,
)

internal fun withCache(block: (File) -> Unit) {
    val root = Files.createTempDirectory("indexed-planning").toFile()
    try {
        block(root)
    } finally {
        root.deleteRecursively()
    }
}
