package com.eignex.klause.cli

import com.eignex.klause.util.ExecutionControl

internal actual fun withBenchmarkProcessCpuLimit(limitMs: Long, solve: (ExecutionControl) -> Unit): Unit =
    usageError("bench-process-cpu-ms requires the JVM CLI")
