package com.eignex.klause.bench.metric

import com.eignex.klause.bench.source.SmtScanner

internal class SmtResponseScanner(
    private val status: (String) -> Unit = {},
    private val model: (Long, Long) -> Unit = { _, _ -> },
) : SmtScanner() {
    private var start = 0L
    private var candidate = false
    private var prefix = false
    private var declarations = 0
    private var declarationHead = false

    override fun tokenLimit(first: Char): Int = if (depth <= 1 || (depth == 2 && declarationHead)) 17 else 0

    override fun openList() {
        when (depth) {
            0 -> {
                start = offset
                candidate = true
                prefix = false
                declarations = 0
            }
            1 -> {
                declarations++
                declarationHead = true
            }
            2 -> if (declarationHead) candidate = false
        }
    }

    override fun closeList() {
        if (depth == 2 && declarationHead) candidate = false
        if (depth == 1 && candidate) model(start, offset + 1)
    }

    override fun atom(text: String) {
        when (depth) {
            0 -> if (text == "sat" || text == "unsat" || text == "unknown") status(text)
            1 -> if (text == "model" && !prefix && declarations == 0) prefix = true else candidate = false
            2 -> if (declarationHead) {
                if (text != "define-fun" && text != "define-fun-rec" && text != "define-funs-rec") candidate = false
                declarationHead = false
            }
        }
    }
}
