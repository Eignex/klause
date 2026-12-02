package com.eignex.klause.lp.engine

import jdk.jfr.Event
import jdk.jfr.Label
import jdk.jfr.Name
import jdk.jfr.StackTrace

@Name("klause.FirstPivotBoundary")
@Label("Klause first pivot boundary")
@StackTrace(false)
internal class FirstPivotBoundaryEvent : Event() {
    @JvmField var boundary = ""
    @JvmField var depth = -1
    @JvmField var pivots = 0
}

internal actual fun recordPivotBoundary(boundary: String, depth: Int, pivots: Int) {
    val event = FirstPivotBoundaryEvent()
    event.boundary = boundary
    event.depth = depth
    event.pivots = pivots
    event.commit()
}
