package com.eignex.klause.bench.profile

import com.eignex.klause.bench.catalog.Catalog
import com.eignex.klause.bench.metric.sha256
import com.eignex.klause.bench.report.Reports
import com.eignex.klause.bench.source.CorpusFetcher
import com.eignex.klause.bench.source.CorpusFiles
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.util.collections.IntDisjointSet
import kotlinx.serialization.json.Json
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import java.io.File
import java.util.Base64

internal object MpsPackedComponentCensus {
    @JvmStatic
    @Suppress("TooGenericExceptionCaught") // Keep independent parser and identity refusals in the census.
    fun main(args: Array<String>) {
        require(args.size == 1 && args[0].startsWith("batch64="))
        val requests = Json.decodeFromString<List<List<String>>>(
            Base64.getDecoder().decode(args[0].substringAfter('=')).decodeToString(),
        )
        val catalog = Catalog.uncapped("miplib2017").problems.associateBy { it.name }
        val out = File(requireNotNull(System.getenv("OUT"))).apply { mkdirs() }
        out.resolve("source-shapes.jsonl").bufferedWriter().use { writer ->
            for ((name, hash) in requests) {
                val shape = try {
                    val file = CorpusFetcher.resolve(catalog.getValue(name).source)
                    check(file.length() <= 512L * 1024L && sha256(file.readBytes()) == hash)
                    val bytes = CorpusFiles.open(file).use { it.readNBytes(16 * 1024 * 1024 + 1) }
                    require(bytes.size <= 16 * 1024 * 1024)
                    val identity = sha256(bytes)
                    val model = Mps.parse(bytes.decodeToString())
                    shape(model, name, hash, identity)
                } catch (failure: Exception) {
                    buildJsonObject {
                        put("problem", name)
                        put("expectedPacked", hash)
                        put("outcome", failure::class.simpleName)
                    }
                }
                writer.appendLine(shape.toString())
                writer.flush()
            }
        }
    }

    private fun shape(model: MpsModel, name: String, packed: String, plain: String): JsonObject {
        val n = model.variables.size
        val m = model.constraints.size
        val connected = IntDisjointSet(n)
        val leaders = IntArray(m) { -1 }
        val present = BooleanArray(n)
        for ((index, row) in model.constraints.withIndex()) {
            val head = row.indices.firstOrNull() ?: row.indicator?.column ?: continue
            leaders[index] = head
            present[head] = true
            row.indicator?.column?.let {
                present[it] = true
                connected.union(head, it)
            }
            for (column in row.indices) {
                present[column] = true
                connected.union(head, column)
            }
        }
        val rows = IntArray(n)
        val columns = IntArray(n)
        for (leader in leaders) if (leader >= 0) rows[connected.find(leader)]++
        for (column in present.indices) if (present[column]) columns[connected.find(column)]++
        return buildJsonObject {
            put("outcome", "parsed")
            put("revision", Reports.readGitSha())
            put("problem", name)
            put("packed", packed)
            put("decoded", plain)
            put("rows", m)
            put("columns", n)
            put("reals", model.variables.count { !it.integer })
            put("openColumns", model.variables.count { it.lower == null || it.upper == null })
            put("rowComponents", rows.count { it != 0 })
            put("substantialComponents", rows.indices.count { rows[it] >= 4 && columns[it] >= 4 })
            put("largestRows", rows.maxOrNull() ?: 0)
            put("largestColumns", columns.maxOrNull() ?: 0)
        }
    }
}
