package com.eignex.klause.bench.source

import com.eignex.klause.ir.ObjectiveSense
import java.io.File
import java.io.InterruptedIOException

internal class SmtObjective private constructor() : SmtScanner() {
    private val objectives = ArrayDeque<Pair<Long, ObjectiveSense>>()
    private var scope = 0L
    private var checked: ObjectiveSense? = null
    private var seenCheck = false
    private var exited = false
    private var head = false
    private var pendingScope: String? = null

    override fun tokenLimit(first: Char): Int = when {
        head -> commandLimit
        pendingScope != null -> if (first in '0'..'9') Int.MAX_VALUE else 1
        else -> 0
    }

    override fun openList() {
        finishCommand()
        head = depth == 0
    }

    override fun closeList() = finishCommand()

    private fun finishCommand() {
        head = false
        if (pendingScope != null) adjustScope(1L)
    }

    override fun atom(text: String) {
        if (pendingScope != null) {
            val numeral = text.isNotEmpty() && text[0] in '0'..'9'
            adjustScope(if (numeral) text.toLongOrNull() ?: Long.MAX_VALUE else 1L)
        }
        if (!head) return
        head = false
        when (text) {
            "minimize" -> objectives.addLast(scope to ObjectiveSense.MINIMIZE)
            "maximize" -> objectives.addLast(scope to ObjectiveSense.MAXIMIZE)
            "push", "pop" -> pendingScope = text
            "reset", "reset-assertions" -> {
                scope = 0L
                objectives.clear()
            }
            "check-sat", "check-sat-assuming" -> {
                seenCheck = true
                checked = objectives.lastOrNull()?.second
            }
            "exit" -> exited = true
        }
    }

    private fun adjustScope(count: Long) {
        if (pendingScope == "push") {
            scope = if (Long.MAX_VALUE - scope < count) Long.MAX_VALUE else scope + count
        } else {
            scope = (scope - count).coerceAtLeast(0L)
            while (objectives.isNotEmpty() && objectives.last().first > scope) objectives.removeLast()
        }
        pendingScope = null
    }

    companion object {
        fun read(file: File): ObjectiveSense? = CorpusFiles.open(file).bufferedReader().use { input ->
            val scanner = SmtObjective()
            while (!scanner.exited) {
                if (Thread.currentThread().isInterrupted) throw InterruptedIOException("SMT objective scan interrupted")
                val next = input.read()
                if (next < 0) break
                scanner.feed(next.toChar())
            }
            scanner.finish()
            scanner.finishCommand()
            if (scanner.seenCheck) scanner.checked else scanner.objectives.lastOrNull()?.second
        }
    }
}
