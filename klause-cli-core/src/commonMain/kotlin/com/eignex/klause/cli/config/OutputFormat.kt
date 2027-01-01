package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.usageError

@InternalKlauseApi
enum class OutputFormat(val id: String, val aliases: List<String> = emptyList()) {
    AUTO("auto"),
    JSON("json"),
    HUMAN("human", listOf("plain")),
    STATUS("status", listOf("quiet")),
}

internal fun outputFormatIds(): String = OutputFormat.entries.joinToString(" | ") { it.id }

internal fun parseOutputFormat(raw: String): OutputFormat {
    val needle = raw.lowercase()
    return OutputFormat.entries.firstOrNull { needle == it.id || needle in it.aliases }
        ?: usageError("--output expects ${outputFormatIds()}, got `$raw`")
}
