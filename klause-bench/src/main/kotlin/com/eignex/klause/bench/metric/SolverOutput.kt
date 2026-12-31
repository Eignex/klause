package com.eignex.klause.bench.metric

import java.io.BufferedReader
import java.io.File

internal sealed interface SolverOutput {
    fun reader(): BufferedReader

    data class Text(val value: String) : SolverOutput {
        override fun reader(): BufferedReader = value.reader().buffered()
    }

    data class Spool(val file: File) : SolverOutput {
        override fun reader(): BufferedReader = file.bufferedReader()
    }
}
