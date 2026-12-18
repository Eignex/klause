package com.eignex.klause.bench.metric

import java.security.MessageDigest
import java.util.Locale

internal object ComponentSignatures {
    fun fromStats(stats: Map<String, String>): Map<String, String> {
        if (stats.isEmpty()) return emptyMap()
        val out = LinkedHashMap<String, String>()
        stats["presolvedModelSignature"]?.let { out["presolvedModel"] = it }
        stats["presolveOutcomesSignature"]?.let { out["presolveOutcomes"] = it }
        stats["presolveChargesSignature"]?.let { out["presolveCharges"] = it }
        for ((key, value) in stats.entries.sortedBy { it.key }) {
            if (key.startsWith(PASS_PREFIX)) {
                out["presolve.pass.${key.removePrefix(PASS_PREFIX)}"] = value
            }
        }
        for ((key, value) in stats.entries.sortedBy { it.key }) {
            if (key.startsWith(STAGE_PREFIX)) {
                out["presolve.stage.${key.removePrefix(STAGE_PREFIX)}"] = value
            }
        }
        digestGroup("klause-lp-v1", stats.filterKeys(::isLpCounter))?.let { out["lp"] = it }
        digestGroup("klause-core-guided-v1", stats.filterKeys(::isCoreGuidedCounter))?.let { out["coreGuided"] = it }
        digestGroup("klause-companions-v1", stats.filterKeys(::isCompanionCounter))?.let { out["companions"] = it }
        digestGroup("klause-search-v1", stats.filterKeys(::isSearchCounter))?.let { out["search"] = it }
        return out
    }

    private fun digestGroup(tag: String, entries: Map<String, String>): String? {
        if (entries.isEmpty()) return null
        val digest = MessageDigest.getInstance("SHA-256")
        fun feed(text: String) {
            val bytes = text.toByteArray(Charsets.UTF_8)
            val n = bytes.size
            digest.update(
                byteArrayOf(
                    (n ushr 24).toByte(),
                    (n ushr 16).toByte(),
                    (n ushr 8).toByte(),
                    n.toByte(),
                ),
            )
            digest.update(bytes)
        }
        feed(tag)
        for ((key, value) in entries.entries.sortedBy { it.key }) {
            feed(key)
            feed(value)
        }
        return digest.digest().joinToString("") { "%02x".format(Locale.ROOT, it) }
    }

    private fun isTimingKey(key: String): Boolean =
        key.endsWith("Ms") || key.endsWith("Ns") || key.endsWith("Time") ||
            key.endsWith("Seconds") || key.contains("Millis") || key.contains("Nanos") ||
            key.endsWith("_Ns") || key.endsWith("_Ms")

    private fun isLpCounter(key: String): Boolean = !isTimingKey(key) &&
        !key.startsWith("lpHarvest") &&
        (key.startsWith("lp") || key.startsWith("numericalCut"))

    private fun isCoreGuidedCounter(key: String): Boolean = !isTimingKey(key) &&
        (key.startsWith("coreGuided") || key.startsWith("coreQuery") ||
            key.startsWith("coreInstalled") || key.startsWith("corePropagation"))

    private fun isCompanionCounter(key: String): Boolean = !isTimingKey(key) &&
        (key.startsWith("finiteCompanion") || key.startsWith("finiteNumerical") ||
            key.startsWith("finiteJoint") || key.startsWith("jointRepair") ||
            key.startsWith("numericalExternalCompletion"))

    private fun isSearchCounter(key: String): Boolean = !isTimingKey(key) &&
        (key in SEARCH_EXACT_KEYS || SEARCH_PREFIXES.any { key.startsWith(it) })

    private const val PASS_PREFIX = "presolvePassSignature_"
    private const val STAGE_PREFIX = "presolveStageSignature_"

    private val SEARCH_EXACT_KEYS = setOf(
        "nodes", "failures", "conflicts", "restarts", "propagations", "lsMoves", "lsIncumbentObjective",
        "nodeBudgetLimit", "nodeBudgetSpent", "nodeBudgetRemaining", "solvePipeline", "reportedBackend",
    )

    private val SEARCH_PREFIXES = listOf(
        "nativeLearning", "sharedLearning", "learningSourceRefutation",
        "nativePropagation", "nativeInprocess", "nativePrivateRebuild", "nativeFactor",
        "booleanProof.", "open", "nra", "nia", "quadratic", "transcendental", "lsBoardRestart",
        "valueSupport", "valueProbe",
    )
}
