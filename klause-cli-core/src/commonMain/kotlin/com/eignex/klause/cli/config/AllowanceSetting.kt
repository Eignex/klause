package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.usageError

@InternalKlauseApi
sealed interface AllowanceSetting {
    @InternalKlauseApi
    data object Automatic : AllowanceSetting

    @InternalKlauseApi
    data object Unlimited : AllowanceSetting

    @InternalKlauseApi
    data class Remaining(val units: Long) : AllowanceSetting
}

@InternalKlauseApi
fun allowanceSetting(key: String, owned: Map<String, List<String>>, parse: (String) -> Long?): AllowanceSetting {
    val settings = owned[key].orEmpty().map { raw ->
        if (raw.lowercase() == "auto") {
            AllowanceSetting.Automatic
        } else {
            parse(raw)?.let { AllowanceSetting.Remaining(it) } ?: AllowanceSetting.Unlimited
        }
    }.distinct()
    if (settings.size > 1) usageError("engine param `$key` cannot be set to conflicting values")
    return settings.singleOrNull() ?: AllowanceSetting.Automatic
}
