package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError
import kotlin.math.roundToLong

// Accepts bare non-negative integer milliseconds (`5000`) or duration tokens (`500ms`, `30s`, `2m`, `1h`, `1m30s`).
internal fun parseDurationMillis(raw: String, flagName: String = "-t"): Long {
    val text = raw.trim()
    if (text.isEmpty()) usageError("$flagName expects milliseconds or a duration (e.g. 5000, 30s, 2m), got `$raw`")
    text.toLongOrNull()?.let { millis ->
        if (millis < 0L) usageError("$flagName expects a non-negative duration, got `$raw`")
        return millis
    }
    if (!DURATION_PATTERN.matches(text)) {
        usageError("$flagName expects milliseconds or a duration (e.g. 5000, 30s, 2m), got `$raw`")
    }
    var total = 0.0
    for (match in DURATION_PART.findAll(text)) {
        val value = match.groupValues[1].toDoubleOrNull()
            ?: usageError("$flagName expects milliseconds or a duration (e.g. 5000, 30s, 2m), got `$raw`")
        val unit = match.groupValues[2].lowercase()
        val factor = when (unit) {
            "ms" -> 1.0
            "s" -> 1_000.0
            "m" -> 60_000.0
            "h" -> 3_600_000.0
            else -> usageError("$flagName unknown duration unit `$unit` in `$raw`")
        }
        total += value * factor
        if (!total.isFinite() || total > Long.MAX_VALUE.toDouble()) {
            usageError("$flagName duration overflows milliseconds: `$raw`")
        }
    }
    return total.roundToLong()
}

private val DURATION_PART = Regex("([0-9]+(?:\\.[0-9]+)?)(ms|s|m|h)", RegexOption.IGNORE_CASE)
private val DURATION_PATTERN = Regex("^(?:[0-9]+(?:\\.[0-9]+)?(?:ms|s|m|h))+$", RegexOption.IGNORE_CASE)
