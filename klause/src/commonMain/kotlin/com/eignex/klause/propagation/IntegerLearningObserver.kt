package com.eignex.klause.propagation

internal interface IntegerLearningObserver {
    fun analyzed(factor: Int, work: Long, nanos: Long, row: IntegerConflictRow?, decline: String?)
    fun admitted(row: IntegerConflictRow)
    fun used(row: IntegerConflictRow)
}
