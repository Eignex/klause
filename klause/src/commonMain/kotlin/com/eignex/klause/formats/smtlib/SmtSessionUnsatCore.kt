package com.eignex.klause.formats.smtlib

internal fun <T> quickXplainUnsatCore(
    candidates: List<T>,
    isUnsat: (List<T>) -> Boolean,
    checkpoint: () -> Unit,
): List<T> {
    if (candidates.isEmpty()) return emptyList()
    checkpoint()
    if (isUnsat(emptyList())) return emptyList()
    if (candidates.size == 1) return candidates
    // Each recursive call keeps the invariant that background + remaining is proven unsat.
    // Because elements are dropped only after an explicit unsat probe, an incomplete unknown
    // probe conservatively retains candidates rather than returning an unsound subset.
    fun search(background: List<T>, added: Boolean, remaining: List<T>): List<T> {
        checkpoint()
        if (added && isUnsat(background)) return emptyList()
        if (remaining.size == 1) return remaining
        val split = remaining.size / 2
        val first = remaining.subList(0, split)
        val second = remaining.subList(split, remaining.size)
        val secondCore = search(background + first, added = true, remaining = second)
        val firstCore = search(background + secondCore, added = secondCore.isNotEmpty(), remaining = first)
        return firstCore + secondCore
    }
    return search(emptyList(), added = false, remaining = candidates)
}

internal fun topLevelAssertionName(term: SExpr): String? {
    val list = term as? SExpr.SList ?: return null
    if ((list.items.firstOrNull() as? SExpr.Atom)?.text != "!") return null
    var index = 2
    while (index < list.items.size) {
        val keyword = (list.items[index++] as? SExpr.Atom)?.text ?: return null
        val value = list.items.getOrNull(index)?.takeUnless { it is SExpr.Atom && it.text.startsWith(':') }
        if (value != null) index++
        if (keyword == ":named") return (value as? SExpr.Atom)?.text
    }
    return null
}

internal fun containsPartialLog(expression: SExpr): Boolean {
    val work = ArrayDeque<SExpr>()
    work.addLast(expression)
    while (work.isNotEmpty()) {
        when (val node = work.removeLast()) {
            is SExpr.Atom -> Unit
            is SExpr.SList -> {
                if ((node.items.firstOrNull() as? SExpr.Atom)?.text?.let(::smtSessionSymbol) == "log") return true
                node.items.forEach(work::addLast)
            }
        }
    }
    return false
}

internal fun formatSmtStatistics(statistics: List<Pair<String, String>>): String {
    if (statistics.isEmpty()) return "()"
    return statistics.joinToString(" ", "(", ")") { (key, value) ->
        "${smtStatisticKeyword(key)} ${smtStatisticValue(value)}"
    }
}

private fun smtStatisticKeyword(raw: String): String {
    val body = raw.removePrefix(":")
    val sanitized = buildString(body.length) {
        for (character in body) {
            append(if (character in 'a'..'z' || character in 'A'..'Z' || character in '0'..'9' ||
                character in "~!@$%^&*_-+=<>.?/") character else '-')
        }
    }
    val initial = sanitized.firstOrNull()
    val validInitial = initial != null && (initial in 'a'..'z' || initial in 'A'..'Z' ||
        initial in "~!@$%^&*_-+=<>.?/")
    return if (validInitial) ":$sanitized" else ":stat-$sanitized"
}

private fun smtStatisticValue(raw: String): String {
    if (isSmtNumeral(raw) || isSmtDecimal(raw)) return raw
    return smtSessionString(raw)
}

internal fun isSmtNumeral(text: String): Boolean =
    text.isNotEmpty() && text.all { it in '0'..'9' } && (text.length == 1 || text[0] != '0')

private fun isSmtDecimal(text: String): Boolean {
    val dot = text.indexOf('.')
    if (dot <= 0 || dot >= text.lastIndex) return false
    val integer = text.substring(0, dot)
    val fraction = text.substring(dot + 1)
    return isSmtNumeral(integer) && fraction.isNotEmpty() && fraction.all { it in '0'..'9' }
}
