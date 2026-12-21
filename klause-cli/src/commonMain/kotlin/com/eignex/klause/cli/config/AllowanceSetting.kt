package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError

internal sealed interface AllowanceSetting {
    data object Automatic : AllowanceSetting
    data object Unlimited : AllowanceSetting
    data class Remaining(val units: Long) : AllowanceSetting
}

internal fun allowanceSetting(key: String, entries: List<String>): AllowanceSetting {
    val settings = entries.map { raw ->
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
    return settings.singleOrNull() ?: AllowanceSetting.Automatic
}
