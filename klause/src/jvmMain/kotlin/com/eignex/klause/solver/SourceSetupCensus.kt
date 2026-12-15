package com.eignex.klause.solver

import java.lang.management.ManagementFactory
import javax.management.ObjectName

internal actual fun sourceSetupCensus(stage: String, factors: Int) {
    if (factors < 1_000_000) return
    val histogram = ManagementFactory.getPlatformMBeanServer().invoke(
        ObjectName("com.sun.management:type=DiagnosticCommand"),
        "gcClassHistogram",
        arrayOf(emptyArray<String>()),
        arrayOf("[Ljava.lang.String;"),
    ) as String
    System.err.println("SOURCE_SETUP_CENSUS $stage factors=$factors")
    for (line in histogram.lineSequence()) {
        if (line.contains("Total") || line.contains("PseudoBoolean") ||
            line.contains("LinearForm") || line.contains("SingletonList") ||
            line.contains("PropagationProjection") || line.contains("ScoringProjection") ||
            line.contains("RelaxationProjection") ||
            line.contains(".theory.Encoder;") || line.contains("FactorExecutionCapabilities")
        ) System.err.println(line)
    }
}
