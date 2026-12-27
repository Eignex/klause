package com.eignex.klause.bench.source

import com.eignex.klause.ir.ObjectiveSense
import java.io.File
import java.io.InterruptedIOException
import java.io.PushbackReader

internal object SmtObjective {
    fun read(file: File): ObjectiveSense? = CorpusFiles.open(file).bufferedReader().use { input ->
        val reader = PushbackReader(input, 1)
        val state = ScanState()
        var depth = 0
        var head = false
        var next = reader.next()
        while (next >= 0) {
            when (val char = next.toChar()) {
                ';' -> reader.skipLineComment()
                '"', '|' -> {
                    reader.skipQuoted(char)
                    head = false
                }
                '(' -> {
                    depth++
                    head = depth == 1
                }
                ')' -> {
                    if (depth > 0) depth--
                    head = false
                }
                else -> if (head && !char.isWhitespace()) {
                    val command = reader.command(char)
                    head = false
                    if (state.onCommand(command, reader)) return@use state.result()
                }
            }
            next = reader.next()
        }
        state.result()
    }

    private class ScanState {
        private val objectives = ArrayDeque<Pair<Long, ObjectiveSense>>()
        private var scopeDepth = 0L
        private var lastCheckedObjective: ObjectiveSense? = null
        private var seenCheckSat = false

        fun result(): ObjectiveSense? = if (seenCheckSat) lastCheckedObjective else objectives.lastOrNull()?.second

        fun onCommand(command: String, reader: PushbackReader): Boolean {
            when (command) {
                "minimize" -> objectives.addLast(scopeDepth to ObjectiveSense.MINIMIZE)
                "maximize" -> objectives.addLast(scopeDepth to ObjectiveSense.MAXIMIZE)
                "push" -> {
                    val count = reader.readOptionalCount()
                    scopeDepth = if (Long.MAX_VALUE - scopeDepth < count) Long.MAX_VALUE else scopeDepth + count
                }
                "pop" -> {
                    val count = reader.readOptionalCount()
                    scopeDepth = (scopeDepth - count).coerceAtLeast(0L)
                    while (objectives.isNotEmpty() && objectives.last().first > scopeDepth) {
                        objectives.removeLast()
                    }
                }
                "reset", "reset-assertions" -> {
                    scopeDepth = 0L
                    objectives.clear()
                }
                "check-sat", "check-sat-assuming" -> {
                    seenCheckSat = true
                    lastCheckedObjective = objectives.lastOrNull()?.second
                }
                "exit" -> return true
            }
            return false
        }
    }

    private fun PushbackReader.command(first: Char): String {
        val token = StringBuilder().append(first)
        while (true) {
            val next = next()
            if (next < 0) break
            val char = next.toChar()
            if (char.isWhitespace() || char in "();\"|") {
                unread(next)
                break
            }
            if (token.length < 20) token.append(char)
        }
        return token.toString()
    }

    private fun PushbackReader.readOptionalCount(): Long {
        while (true) {
            val next = next()
            if (next < 0) return 1L
            val char = next.toChar()
            when {
                char == ';' -> skipLineComment()
                char.isWhitespace() -> continue
                char == ')' -> {
                    unread(next)
                    return 1L
                }
                char in '0'..'9' -> return readNumeral(char)
                else -> {
                    unread(next)
                    return 1L
                }
            }
        }
    }

    private fun PushbackReader.readNumeral(first: Char): Long {
        val token = StringBuilder().append(first)
        while (true) {
            val next = next()
            if (next < 0) break
            val char = next.toChar()
            if (char.isWhitespace() || char in "();\"|") {
                unread(next)
                break
            }
            token.append(char)
        }
        return token.toString().toLongOrNull() ?: Long.MAX_VALUE
    }

    private fun PushbackReader.skipLineComment() {
        while (true) {
            val comment = next()
            if (comment < 0 || comment == '\n'.code || comment == '\r'.code) break
        }
    }

    private fun PushbackReader.skipQuoted(quote: Char) {
        while (true) {
            val next = next()
            if (next < 0) return
            if (next != quote.code) continue
            if (quote == '|') return
            val following = next()
            if (following == '"'.code) continue
            if (following >= 0) unread(following)
            return
        }
    }

    private fun PushbackReader.next(): Int {
        if (Thread.currentThread().isInterrupted) throw InterruptedIOException("SMT objective scan interrupted")
        return read()
    }
}
