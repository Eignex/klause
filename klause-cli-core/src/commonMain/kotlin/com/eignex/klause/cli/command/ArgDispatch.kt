package com.eignex.klause.cli.command

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliHelpSpec
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.usageError
import com.github.ajalt.clikt.core.parse

private val CORE_SUBCOMMANDS = setOf("solve", "params", "formats", "completions")
private val HELP_FLAGS = setOf("-h", "--help")
private val LEGACY_BOOL_FLAGS = mapOf("--source-tolerance-envelope" to "--no-source-tolerance-envelope")

// Routes direct shorthand (`klause [options] <file>`) to `solve` and normalizes legacy `flag true|false` pairs.
@InternalKlauseApi
fun parseCliCommand(args: Array<String>, profile: CliProfile): CliAction {
    var result: CliAction? = null
    val root = KlauseRootCommand(profile) { result = it }
    val rootArgs = prepareRootArgs(args, CORE_SUBCOMMANDS + root.registeredSubcommandNames())
    if (rootArgs.size == 2 && rootArgs.first() == "solve") {
        val file = rootArgs.last()
        // A lone path needs only the solve defaults. Leave options and argument files to Clikt.
        if (file.isNotEmpty() && !file.startsWith('-') && !file.startsWith('@')) {
            profile.validateEnv() // Validate the environment just as constructing the engine options does.
            return CliAction.Solve(CliOptions(inputPath = file))
        }
    }
    root.parse(rootArgs)
    return checkNotNull(result) { "CLI command completed without an action" }
}

@InternalKlauseApi
fun parseSolveOptions(args: Array<String>): CliOptions {
    var captured: CliOptions? = null
    val cmd = SolveCommand(emptyList(), CliHelpSpec()) { captured = (it as CliAction.Solve).options }
    cmd.parse(normalizeBooleanValueArgs(args) + "placeholder.fzn")
    return checkNotNull(captured).copy(inputPath = null)
}

private fun prepareRootArgs(args: Array<String>, subcommands: Set<String>): List<String> {
    if (args.isEmpty()) return emptyList()
    val first = args[0]
    // Root-level `--help` / `-h` wins over `--version` (GNU convention).
    if (first !in subcommands && args.all { it in HELP_FLAGS || it == "--version" }) {
        return if (args.any { it in HELP_FLAGS }) listOf("--help") else listOf("--version")
    }
    return when (first) {
        "solve" -> listOf("solve") + normalizeBooleanValueArgs(args.copyOfRange(1, args.size))
        in subcommands -> args.toList()
        else -> listOf("solve") + normalizeBooleanValueArgs(args)
    }
}

// Rewrites legacy `--flag true|false` and `--flag=true|false` into modern `--flag` / `--no-flag`.
internal fun normalizeBooleanValueArgs(args: Array<String>): List<String> {
    val out = ArrayList<String>(args.size)
    var i = 0
    var ended = false
    while (i < args.size) {
        val token = args[i++]
        if (ended || token == "--") {
            if (token == "--") ended = true
            out += token
            continue
        }
        val eq = token.indexOf('=')
        val inlineNegated = if (eq > 0) LEGACY_BOOL_FLAGS[token.substring(0, eq)] else null
        if (inlineNegated != null) {
            out += when (token.substring(eq + 1).lowercase()) {
                "true" -> token.substring(0, eq)
                "false" -> inlineNegated
                else -> usageError("${token.substring(0, eq)} expects true or false")
            }
            continue
        }
        val negated = LEGACY_BOOL_FLAGS[token]
        val next = if (negated != null) args.getOrNull(i)?.lowercase() else null
        if (negated != null && (next == "true" || next == "false")) {
            out += if (next == "true") token else negated
            i++
        } else {
            out += token
        }
    }
    return out
}
