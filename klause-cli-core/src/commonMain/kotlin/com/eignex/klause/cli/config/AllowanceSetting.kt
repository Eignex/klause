package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.usageError
import com.eignex.klause.solver.source.ExecutionOption

@InternalKlauseApi
sealed interface AllowanceSetting {
    @InternalKlauseApi
    data object Automatic : AllowanceSetting

    @InternalKlauseApi
    data object Unlimited : AllowanceSetting

    @InternalKlauseApi
    data class Remaining(val units: Long) : AllowanceSetting
}

internal fun allowanceSetting(option: ExecutionOption<Long?>, owned: Map<String, List<String>>): AllowanceSetting {
    val settings = owned[option.id].orEmpty().map { raw ->
        if (raw.lowercase() == "auto") {
            AllowanceSetting.Automatic
        } else {
            option.read(raw)?.let { AllowanceSetting.Remaining(it) } ?: AllowanceSetting.Unlimited
        }
    }.distinct()
    if (settings.size > 1) usageError("engine param `${option.id}` cannot be set to conflicting values")
    return settings.singleOrNull() ?: AllowanceSetting.Automatic
}
