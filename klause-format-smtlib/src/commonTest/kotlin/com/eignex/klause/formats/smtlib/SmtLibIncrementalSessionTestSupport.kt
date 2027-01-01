package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtProbeLimits
import kotlin.test.assertEquals

internal fun nativeReplies(script: String): List<String> {
    val (fallbackCalls, replies) = runSession(script) { error("snapshot fallback must not run for this script") }
    assertEquals(0, fallbackCalls)
    return replies
}

// The incremental path decides what it accepts here, so an `unknown` reply comes from the fallback.
internal fun repliesWithUnknownFallback(script: String): List<String> =
    runSession(script) { SmtSessionResult("unknown") }.second

internal fun runSession(
    script: String,
    handoffLimits: SmtProbeLimits = SmtProbeLimits.Handoff,
    enumerates: Boolean = false,
    fallback: () -> SmtSessionResult,
): Pair<Int, List<String>> {
    var fallbackCalls = 0
    val replies = ArrayList<String>()
    SmtLibSession.forIncremental(
        handoffLimits = handoffLimits,
        fallbackSolve = {
            fallbackCalls++
            fallback()
        },
        respond = replies::add,
        enumerates = enumerates,
    ).use { it.execute(SExprReader(script)) }
    return fallbackCalls to replies
}

// Every pigeon takes a hole of its own. One decision neither refutes four in three holes nor seats three.
internal fun pigeonScript(pigeons: Int, holes: Int): String = buildString {
    appendLine("(declare-const n Int) (assert (< 0 n 9))")
    for (pigeon in 0 until pigeons) {
        for (hole in 0 until holes) appendLine("(declare-const p_${pigeon}_$hole Bool)")
        appendLine((0 until holes).joinToString(" ", "(assert (or ", "))") { "p_${pigeon}_$it" })
    }
    for (hole in 0 until holes) {
        for (first in 0 until pigeons) {
            for (second in first + 1 until pigeons) {
                appendLine("(assert (or (not p_${first}_$hole) (not p_${second}_$hole)))")
            }
        }
    }
}
