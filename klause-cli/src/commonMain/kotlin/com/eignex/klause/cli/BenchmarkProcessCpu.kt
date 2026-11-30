package com.eignex.klause.cli

import com.eignex.klause.util.ExecutionControl

internal expect fun withBenchmarkProcessCpuLimit(limitMs: Long, solve: (ExecutionControl) -> Unit)
