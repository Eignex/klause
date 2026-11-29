package com.eignex.klause.bench.profile

import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpDoubleView
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.sun.management.ThreadMXBean
import kotlinx.serialization.json.add
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import kotlinx.serialization.json.putJsonArray
import java.lang.management.ManagementFactory
import java.nio.ByteBuffer
import java.nio.file.Files
import java.nio.file.Path
import java.security.MessageDigest
import java.util.HexFormat
import kotlin.random.Random

@Volatile
private var latestModel: LpModel? = null

private data class MatrixShape(val columns: Int, val rows: Int, val width: Int)

fun main(args: Array<String>) {
    require(args.size == 3)
    val shape = when (args[0]) {
        "row-sparse" -> MatrixShape(columns = 8_192, rows = 16_384, width = 12)
        "wide-sparse" -> MatrixShape(columns = 65_536, rows = 4_096, width = 6)
        else -> error("Unknown matrix shape")
    }
    val seed = args[1].toInt()
    val random = Random(seed)
    val builder = LpBuilder()
    repeat(shape.columns) { column ->
        builder.addRealVar(if (column % 16 == 0) -1.0 else 0.0, 8.0)
    }
    repeat(shape.rows) { row ->
        val start = random.nextInt(shape.columns)
        val stride = 1 + 2 * random.nextInt(shape.columns / 2)
        val terms = IntArray(shape.width + 1) { (start + it * stride) and (shape.columns - 1) }
        terms[shape.width] = terms[row % shape.width]
        val values = DoubleArray(terms.size) { 0.125 * random.nextInt(1, 64) }
        if (row % 4 == 0) values[shape.width] = -values[row % shape.width]
        val relation = if (row % 8 == 0) Relation.GE else Relation.LE
        builder.addRealRow(terms, values, relation, 64.0)
    }

    val warmup = 100
    val measurements = 50
    val bean = ManagementFactory.getThreadMXBean() as ThreadMXBean
    check(bean.isThreadAllocatedMemoryEnabled)
    repeat(warmup) { latestModel = builder.build(Sense.MINIMIZE) }
    val nanos = LongArray(measurements)
    val bytes = LongArray(measurements)
    repeat(measurements) { index ->
        val allocated = bean.currentThreadAllocatedBytes
        val start = System.nanoTime()
        latestModel = builder.build(Sense.MINIMIZE)
        nanos[index] = System.nanoTime() - start
        bytes[index] = bean.currentThreadAllocatedBytes - allocated
    }

    val view = checkNotNull(latestModel?.doubleView)
    val report = buildJsonObject {
        put("shape", args[0])
        put("seed", seed)
        put("rows", shape.rows)
        put("columns", shape.columns)
        put("rawTerms", shape.rows * (shape.width + 1))
        put("nnz", view.colVal.size)
        put("digest", fingerprint(view))
        put("warmupBuilds", warmup)
        put("timedBuilds", measurements)
        put("medianNanos", nanos.sortedArray()[measurements / 2])
        put("medianBytes", bytes.sortedArray()[measurements / 2])
        putJsonArray("nanos") { nanos.forEach { add(it) } }
        putJsonArray("bytes") { bytes.forEach { add(it) } }
    }
    Files.writeString(Path.of(args[2]), "$report\n")
}

private fun fingerprint(view: LpDoubleView): String {
    val digest = MessageDigest.getInstance("SHA-256")
    val word = ByteBuffer.allocate(Long.SIZE_BYTES)
    fun update(value: Long) {
        word.putLong(0, value)
        digest.update(word.array())
    }

    view.colPtr.forEach { update(it.toLong()) }
    view.rowIdx.forEach { update(it.toLong()) }
    view.colVal.forEach { update(it.toRawBits()) }
    view.rhs.forEach { update(it.toRawBits()) }
    view.cost.forEach { update(it.toRawBits()) }
    view.upper.forEach { update(it.toRawBits()) }
    view.loShift.forEach { update(it.toRawBits()) }
    view.hasUpper.forEach { update(if (it) 1 else 0) }
    update(view.objConstant.toRawBits())
    update(if (view.inexactCoefficients) 1 else 0)
    return HexFormat.of().formatHex(digest.digest())
}
