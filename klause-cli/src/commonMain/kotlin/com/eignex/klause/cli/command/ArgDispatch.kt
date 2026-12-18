package com.eignex.klause.cli.command

import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.usageError
import com.eignex.util.process.printErrorLine
import com.github.ajalt.clikt.core.CoreCliktCommand
import com.github.ajalt.clikt.core.parse

private val SUBCOMMANDS = setOf("solve", "fzn", "minizinc", "params", "formats", "completions")
private val HELP_FLAGS = setOf("-h", "--help")
private val LEGACY_BOOL_FLAGS = mapOf(
    "--source-tolerance-envelope" to "--no-source-tolerance-envelope",
    "--pin-absent-optional-values" to "--no-pin-absent-optional-values",
)

// Routes direct shorthand (`klause [options] <file>`) to `solve`, normalizes legacy `flag true|false` pairs,
// and applies permissive unknown-flag filtering exclusively to `fzn`.
internal fun parseCliCommand(
    args: Array<String>,
    diagnostic: (String) -> Unit = ::printErrorLine,
): CliAction {
    var result: CliAction? = null
    val root = KlauseRootCommand { result = it }
    val prepared = prepareRootArgs(args, root, diagnostic)
    root.parse(prepared)
    return checkNotNull(result) { "CLI command completed without an action" }
}

internal fun parseSolveOptions(args: Array<String>): CliOptions {
    var captured: CliOptions? = null
    val cmd = SolveCommand { action -> captured = (action as CliAction.Solve).options }
    val normalized = normalizeBooleanValueArgs(args) + "placeholder.fzn"
    cmd.parse(normalized)
    return checkNotNull(captured).copy(inputPath = null)
}

internal fun parseFznOptions(
    args: Array<String>,
    diagnostic: (String) -> Unit = ::printErrorLine,
): CliOptions {
    var captured: CliOptions? = null
    val cmd = FznCommand { action -> captured = (action as CliAction.Solve).options }
    val filtered = filterUnknownFznFlags(normalizeBooleanValueArgs(args) + "placeholder.fzn", cmd, diagnostic)
    cmd.parse(filtered)
    return checkNotNull(captured).copy(inputPath = null)
}

private fun prepareRootArgs(
    args: Array<String>,
    root: KlauseRootCommand,
    diagnostic: (String) -> Unit,
): List<String> {
    if (args.isEmpty()) return emptyList()
    val first = args[0]
    // Root-level `--help` / `-h` wins over `--version` (GNU convention).
    if (first !in SUBCOMMANDS && args.all { it in HELP_FLAGS || it == "--version" }) {
        return if (args.any { it in HELP_FLAGS }) listOf("--help") else listOf("--version")
    }
    return when (first) {
        "solve" -> listOf("solve") + normalizeBooleanValueArgs(args.copyOfRange(1, args.size))

        "fzn" -> {
            val fznCommand = root.registeredSubcommands().first { it.commandName == "fzn" }
            val normalized = normalizeBooleanValueArgs(args.copyOfRange(1, args.size))
            listOf("fzn") + filterUnknownFznFlags(normalized, fznCommand, diagnostic)
        }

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

// MiniZinc may pass standard flags Klause does not implement; drop unknown flags only in `fzn` mode,
// reading the known flag tables straight from the Clikt command so the two can never drift.
internal fun filterUnknownFznFlags(
    args: List<String>,
    command: CoreCliktCommand,
    diagnostic: (String) -> Unit = ::printErrorLine,
): List<String> {
    val knownValue = HashSet<String>()
    val knownFlag = HashSet<String>(HELP_FLAGS)
    for (opt in command.registeredOptions()) {
        val allNames = opt.names + opt.secondaryNames
        if (opt.nvalues.last == 0) {
            knownFlag.addAll(allNames)
        } else {
            knownValue.addAll(allNames)
        }
    }

    val out = ArrayList<String>(args.size)
    var i = 0
    var ended = false
    while (i < args.size) {
        val token = args[i]
        when {
            ended || token == "-" || !token.startsWith("-") -> {
                out += token
                i++
            }

            token == "--" -> {
                ended = true
                out += token
                i++
            }

            token.startsWith("--") -> {
                val eq = token.indexOf('=')
                val name = if (eq >= 0) token.substring(0, eq) else token
                when {
                    name in knownValue -> {
                        out += token
                        if (eq < 0 && i + 1 < args.size) {
                            out += args[i + 1]
                            i += 2
                        } else {
                            i++
                        }
                    }

                    name in knownFlag -> {
                        out += token
                        i++
                    }

                    else -> {
                        diagnostic("$CLI_NAME: ignoring unknown flag $name")
                        // If a bare unknown option is followed by a value token and another positional (the model
                        // file) still appears later, drop the value token with the unknown flag.
                        if (eq < 0 &&
                            i + 1 < args.size &&
                            !args[i + 1].startsWith("-") &&
                            hasLaterPositional(args, i + 2, knownValue)
                        ) {
                            i += 2
                        } else {
                            i++
                        }
                    }
                }
            }

            else -> {
                val kept = StringBuilder()
                var j = 1
                var consumedNext = false
                while (j < token.length) {
                    val name = "-" + token[j]
                    when {
                        name in knownValue -> {
                            val rest = token.substring(j + 1)
                            if (kept.isEmpty()) {
                                out += if (rest.isNotEmpty()) token else name
                            } else {
                                out += "-$kept"
                                out += if (rest.isNotEmpty()) "$name$rest" else name
                            }
                            if (rest.isEmpty() && i + 1 < args.size) {
                                out += args[i + 1]
                                consumedNext = true
                            }
                            kept.clear()
                            break
                        }

                        name in knownFlag -> {
                            kept.append(token[j])
                            j++
                        }

                        else -> {
                            diagnostic("$CLI_NAME: ignoring unknown flag $name")
                            j++
                        }
                    }
                }
                if (kept.isNotEmpty()) out += "-$kept"
                i += if (consumedNext) 2 else 1
            }
        }
    }
    return out
}

private fun hasLaterPositional(args: List<String>, startIndex: Int, knownValue: Set<String>): Boolean {
    var k = startIndex
    while (k < args.size) {
        val token = args[k]
        if (token == "--") return k + 1 < args.size
        if (token == "-" || !token.startsWith("-")) return true
        if (token.startsWith("--")) {
            val eq = token.indexOf('=')
            val name = if (eq >= 0) token.substring(0, eq) else token
            k += if (eq < 0 && name in knownValue) 2 else 1
        } else {
            val takesValue = token.length == 2 && token in knownValue
            k += if (takesValue) 2 else 1
        }
    }
    return false
}
