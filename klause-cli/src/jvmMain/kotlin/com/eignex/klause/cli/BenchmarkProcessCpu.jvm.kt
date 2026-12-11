package com.eignex.klause.cli

import com.sun.management.OperatingSystemMXBean
import java.lang.management.ManagementFactory

private val cpuBean = ManagementFactory.getOperatingSystemMXBean() as? OperatingSystemMXBean

internal actual fun benchmarkProcessCpuNanos(): Long? = cpuBean?.processCpuTime?.takeIf { it >= 0L }
