package com.eignex.klause.portfolio

import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.Invariant

internal expect val sheepCensus: Boolean
internal expect fun sheepHeapCheckpoint(phase: String, detail: String = "")
internal expect fun sheepBackingBytes(array: Any?): Long
internal expect fun sheepIntArrayBytes(length: Int): Long
internal expect fun sheepCachedWeights(factor: Factor): LongArray?
internal expect fun sheepSignedBackingBytes(invariant: Invariant): Long

internal class SheepOwner(private val name: String) {
    var backing = 0L
    var scratch = 0L
    var signed = 0L
    var newSourceWeights = 0L
    var fullRows = 0L
    var wakeupRows = 0L
    var scored = 0
    var other = 0
    val id = hashCode()

    fun array(array: Any?, temporary: Boolean = false) {
        val bytes = sheepBackingBytes(array)
        if (temporary) scratch += bytes else backing += bytes
    }

    fun row(array: IntArray?, wakeup: Boolean) {
        val bytes = sheepBackingBytes(array)
        if (wakeup) wakeupRows += bytes else fullRows += bytes
    }

    fun invariant(value: Invariant) {
        val bytes = sheepSignedBackingBytes(value)
        if (bytes >= 0L) {
            signed += bytes
            scored++
        } else {
            other++
        }
    }

    fun report(phase: String) = sheepHeapCheckpoint(
        phase, "owner=$name id=$id backingBytes=$backing scratchBytes=$scratch signedBackingBytes=$signed " +
            "signedInvariants=$scored otherInvariants=$other inducedSourceWeightsBytes=$newSourceWeights " +
            "fullRowBytes=$fullRows wakeupRowBytes=$wakeupRows",
    )
}

internal fun sheepWidths(owner: SheepOwner?, field: String, counts: IntArray) {
    if (owner == null || counts.isEmpty()) return
    val widest = counts.max()
    val widths = IntArray(widest + 1)
    var entries = 0L
    var bytes = 0L
    for (width in counts) {
        widths[width]++
        entries += width
    }
    for (width in 1..widest) {
        if (widths[width] != 0) bytes += widths[width].toLong() * sheepIntArrayBytes(width)
    }
    sheepHeapCheckpoint(
        "row-widths",
        "id=${owner.id} field=$field rows=${counts.size} empty=${widths[0]} " +
            "entries=$entries max=$widest rowBytes=$bytes widths=" +
            widths.indices.filter { widths[it] != 0 }.joinToString(",") { "$it:${widths[it]}" },
    )
}
