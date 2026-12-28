package com.eignex.klause.formats.smtlib

import kotlin.test.assertEquals

internal fun nativeReplies(script: String): List<String> {
    val (fallbackCalls, replies) = runSession(script) { error("snapshot fallback must not run for this script") }
    assertEquals(0, fallbackCalls)
    return replies
}

// The incremental path decides what it accepts here, so an `unknown` reply comes from the fallback.
internal fun repliesWithUnknownFallback(script: String): List<String> =
    runSession(script) { SmtSessionResult("unknown") }.second

private fun runSession(script: String, fallback: () -> SmtSessionResult): Pair<Int, List<String>> {
    var fallbackCalls = 0
    val replies = ArrayList<String>()
    SmtLibSession.forIncremental(
        fallbackSolve = {
            fallbackCalls++
            fallback()
        },
        respond = replies::add,
    ).use { it.execute(SExprReader(script)) }
    return fallbackCalls to replies
}
