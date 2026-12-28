package com.eignex.klause.cli.command

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.defaultEngine
import com.eignex.klause.cli.usageError
import com.github.ajalt.clikt.core.parse

private val SUBCOMMANDS = setOf("solve", "minizinc", "params", "formats", "completions")
private val HELP_FLAGS = setOf("-h", "--help")
private val LEGACY_BOOL_FLAGS = mapOf(
    "--source-tolerance-envelope" to "--no-source-tolerance-envelope",
)

// Routes direct shorthand (`klause [options] <file>`) to `solve` and normalizes legacy `flag true|false` pairs.
internal fun parseCliCommand(args: Array<String>): CliAction {
    val rootArgs = prepareRootArgs(args)
    if (rootArgs.size == 2 && rootArgs.first() == "solve") {
        val file = rootArgs.last()
        // A lone path needs only the solve defaults. Leave options and argument files to Clikt.
        if (file.isNotEmpty() && !file.startsWith('-') && !file.startsWith('@')) {
            defaultEngine() // Validate the environment just as constructing the engine options does.
            return CliAction.Solve(CliOptions(inputPath = file))
        }
    }
    var result: CliAction? = null
    val root = KlauseRootCommand { result = it }
    root.parse(rootArgs)
    return checkNotNull(result) { "CLI command completed without an action" }
}

internal fun parseSolveOptions(args: Array<String>): CliOptions {
    var captured: CliOptions? = null
    val cmd = SolveCommand { action -> captured = (action as CliAction.Solve).options }
    cmd.parse(normalizeBooleanValueArgs(args) + "placeholder.fzn")
    return checkNotNull(captured).copy(inputPath = null)
}

private fun prepareRootArgs(args: Array<String>): List<String> {
    if (args.isEmpty()) return emptyList()
    val first = args[0]
    // Root-level `--help` / `-h` wins over `--version` (GNU convention).
    if (first !in SUBCOMMANDS && args.all { it in HELP_FLAGS || it == "--version" }) {
        return if (args.any { it in HELP_FLAGS }) listOf("--help") else listOf("--version")
    }
    return when (first) {
        "solve" -> listOf("solve") + normalizeBooleanValueArgs(args.copyOfRange(1, args.size))
        in SUBCOMMANDS -> args.toList()
        else -> listOf("solve") + normalizeBooleanValueArgs(args)
    }
}

// Rewrites legacy `--flag true|false` and `--flag=true|false` into modern `--flag` / `--no-flag`.
internal fun normalizeBooleanValueArgs(args: Array<String>): List<String> {
    val out = ArrayList<String>(args.size)
    var i = 0
    var ended = false
    while (i < args.size) {
        val token = args[i]
        if (ended) {
            out += token
            i++
            continue
        }
        if (token == "--") {
            ended = true
            out += token
            i++
            continue
        }
        val eq = token.indexOf('=')
        if (eq > 0) {
            val name = token.substring(0, eq)
            val negated = LEGACY_BOOL_FLAGS[name]
            if (negated != null) {
                val raw = token.substring(eq + 1)
                out += when (raw.lowercase()) {
                    "true" -> name
                    "false" -> negated
                    else -> usageError("$name expects true or false")
                }
                i++
                continue
            }
        }
        val negated = LEGACY_BOOL_FLAGS[token]
        if (negated != null) {
            val next = args.getOrNull(i + 1)?.lowercase()
            if (next == "true" || next == "false") {
                out += if (next == "true") token else negated
                i += 2
                continue
            }
        }
        out += token
        i++
    }
    return out
}
