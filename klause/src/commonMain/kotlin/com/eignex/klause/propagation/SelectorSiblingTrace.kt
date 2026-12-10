package com.eignex.klause.propagation

internal class SelectorSiblingTrace(private val log: (String) -> Unit) {
    private class Row(val ordinal: Int, val level: Int) {
        var exited = false
        var recordedSiblingUse = false
    }

    private var next = 0
    private val rows = mutableMapOf<Int, Row>()

    fun admit(factor: Int, level: Int, row: IntegerConflictRow) {
        if (next >= 64) {
            if (next == 64) {
                log("truncated")
                next++
            }
            return
        }
        val ordinal = next++
        rows[factor] = Row(ordinal, level)
        log("admit id=$ordinal level=$level factor=$factor terms=${row.variables.size} " +
            "direction=${row.directionHash} bound=${row.bound}")
    }

    fun backtrack(level: Int) {
        for (row in rows.values) {
            if (!row.exited && level < row.level) {
                row.exited = true
                log("exit id=${row.ordinal} level=$level")
            }
        }
    }

    fun use(factor: Int, level: Int, deductions: Long, conflict: Boolean) {
        val row = rows[factor] ?: return
        if (!row.exited || row.recordedSiblingUse) return
        row.recordedSiblingUse = true
        log("use id=${row.ordinal} level=$level factor=$factor deductions=$deductions conflict=$conflict")
    }

    fun remap(base: Int, remap: IntArray) {
        val previous = rows.toMap()
        rows.clear()
        for ((factor, row) in previous) {
            val mapped = remap[factor - base]
            if (mapped >= 0) rows[base + mapped] = row
        }
    }
}
