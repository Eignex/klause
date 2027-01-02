package com.eignex.klause.config

import com.eignex.klause.InternalKlauseApi

// The effort level that [id] spells; no token names [default].
@InternalKlauseApi
inline fun <E> emphasisOf(id: String?, levels: List<E>, default: E, spells: (E, String) -> Boolean): E? {
    val token = id?.trim()?.lowercase()
    return if (token.isNullOrEmpty()) default else levels.firstOrNull { spells(it, token) }
}

// Parses an effort level with `+x` / `-x` deltas, `all`, or a bare list that forces exactly those switches on.
// The two forms without a level take [listEmphasis]; null means the spec is empty.
@InternalKlauseApi
inline fun <E : Any, S> parseEmphasisSpec(
    spec: String?,
    levelOf: (String) -> E?,
    listEmphasis: E,
    switches: List<S>,
    noun: String,
    switchOf: (String) -> S,
): Pair<E, Map<S, Boolean>>? {
    val source = spec?.trim()?.lowercase().orEmpty()
    if (source.isEmpty()) return null
    if (source == "all") return listEmphasis to switches.associateWith { true }
    val tokens = source.split(",").map { it.trim() }.filter { it.isNotEmpty() }
    val emphasis = levelOf(tokens.first())
    if (emphasis == null) {
        val enabled = tokens.map { switchOf(it) }.toSet()
        return listEmphasis to switches.associateWith { it in enabled }
    }
    return emphasis to tokens.drop(1).associate { token ->
        check(token[0] == '+' || token[0] == '-') { "after an emphasis, `$token` must be +<$noun> or -<$noun>" }
        switchOf(token.substring(1)) to (token[0] == '+')
    }
}
