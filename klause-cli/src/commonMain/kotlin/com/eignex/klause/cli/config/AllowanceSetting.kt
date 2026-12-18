package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError

internal sealed interface AllowanceSetting {
    data object Automatic : AllowanceSetting
    data object Unlimited : AllowanceSetting
    data class Remaining(val units: Long) : AllowanceSetting
}

internal fun extractAllowanceSetting(params: List<String>, key: String): Pair<AllowanceSetting, List<String>> {
    val entries = params.filter { it.startsWith("$key=") }
    val settings = entries.map { entry ->
        val raw = entry.substringAfter('=')
        when (raw.lowercase()) {
            "auto" -> AllowanceSetting.Automatic
            "unlimited" -> AllowanceSetting.Unlimited
            else -> {
                val units = raw.toLongOrNull()
                if (units == null || units < 0L) {
                    usageError("engine param `$key` expects auto, unlimited or a non-negative integer, got `$raw`")
                }
                AllowanceSetting.Remaining(units)
            }
        }
    }.distinct()
    if (settings.size > 1) usageError("engine param `$key` cannot be set to conflicting values")
    val remaining = if (entries.isEmpty()) params else params.filterNot { it.startsWith("$key=") }
    return (settings.singleOrNull() ?: AllowanceSetting.Automatic) to remaining
}
