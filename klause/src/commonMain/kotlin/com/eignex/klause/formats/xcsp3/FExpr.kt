package com.eignex.klause.formats.xcsp3

/** Parsed XCSP3 intension expression tree. */
sealed interface FExpr {
    /** Numeric literal. */
    data class Num(
        /** Literal value. */
        val value: Int,
    ) : FExpr

    /** Variable reference. */
    data class Ref(
        /** Referenced variable name. */
        val name: String,
    ) : FExpr

    /** Function call. */
    data class Call(
        /** Function name. */
        val fn: String,
        /** Argument expressions. */
        val args: List<FExpr>,
    ) : FExpr

    /** Integer set literal `{v1, v2, lo..hi, …}`, used as the right side of `in`. */
    data class SetLit(
        /** Members in source order, including duplicates. Use [intervals] for sets too large for a list. */
        val values: List<Int>,
    ) : FExpr {
        /** Read-only list of sorted, disjoint and non-adjacent inclusive intervals. */
        val intervals: List<IntRange>
            get() = (values as? SetIntervalValues)?.normalized ?: normalizeSetIntervals(values.map { it..it })

        override fun equals(other: Any?): Boolean = other is SetLit && when {
            values is SetIntervalValues -> values.sameMembers(other.values)
            other.values is SetIntervalValues -> other.values.sameMembers(values)
            else -> values == other.values
        }

        // An expression can be a cache key even when its source set is wider than a List.
        override fun hashCode(): Int = intervals.hashCode()

        override fun toString(): String = "SetLit(intervals=$intervals)"
    }

    /** Parser entry points. */
    companion object {
        /** Parse text into an [FExpr] tree. */
        fun parse(s: String): FExpr = Parser(s).parseFull()

        /** True when [text] uses only scalar `%<digits>` group placeholders, so it can be parsed once and
         *  filled per row by [substitute]. A `%...` splice, `%i..%j` range or bare `%` expands to a token
         *  list that only string expansion can place. */
        fun isScalarTemplate(text: String): Boolean {
            var i = 0
            while (i < text.length) {
                if (text[i] != '%') {
                    i++
                    continue
                }
                if (text.startsWith("...", i + 1)) return false
                var j = i + 1
                while (j < text.length && text[j].isDigit()) j++
                if (j == i + 1) return false // a bare '%'
                if (text.startsWith("..%", j)) return false // a `%i..%j` range
                i = j
            }
            return true
        }

        /** Substitute the scalar `%<digits>` placeholder [Ref]s in [template] with [tokens] — each token
         *  parsed as an [FExpr] — reproducing the tree of an expanded-then-parsed instance. An out-of-range
         *  index keeps its placeholder verbatim, exactly as string expansion leaves it. [template] must
         *  satisfy [isScalarTemplate]. */
        fun substitute(template: FExpr, tokens: List<String>): FExpr = when (template) {
            is Ref -> {
                val idx = placeholderIndex(template.name)
                if (idx < 0) {
                    template
                } else {
                    tokens.getOrNull(idx)?.let(::parseToken) ?: template
                }
            }

            is Call -> {
                val fnIdx = placeholderIndex(template.fn)
                val fn = if (fnIdx >= 0) tokens.getOrNull(fnIdx) ?: template.fn else template.fn
                Call(fn, template.args.map { substitute(it, tokens) })
            }

            is Num, is SetLit -> template
        }

        // Fast path for plain variable references and integers; calls and sets fall back to full parsing.
        private fun parseToken(token: String): FExpr {
            if (token.isNotEmpty() && token.all(::isTokenChar)) {
                return token.toIntOrNull()?.let { Num(it) } ?: Ref(token)
            }
            return parse(token)
        }

        private fun isTokenChar(c: Char): Boolean = c.isLetterOrDigit() || c in "_-[]%"

        // The index `i` of a `%i` placeholder `Ref` name, or `-1` for an ordinary variable reference.
        private fun placeholderIndex(name: String): Int {
            if (name.length < 2 || name[0] != '%') return -1
            for (k in 1 until name.length) if (!name[k].isDigit()) return -1
            return name.substring(1).toInt()
        }
    }

    private class Parser(val s: String) {
        var pos = 0

        fun parseFull(): FExpr {
            val e = parseExpr()
            skipWs()
            require(pos >= s.length) { "trailing input in '$s' at $pos" }
            return e
        }

        fun parseExpr(): FExpr {
            skipWs()
            if (pos < s.length && s[pos] == '{') return parseSet()
            val tok = readToken()
            skipWs()
            return if (pos < s.length && s[pos] == '(') {
                pos++
                val args = ArrayList<FExpr>()
                skipWs()
                require(pos < s.length) { "expected ')' in '$s'" }
                if (s[pos] != ')') {
                    while (true) {
                        args.add(parseExpr())
                        skipWs()
                        if (pos < s.length && s[pos] == ',') {
                            pos++
                            continue
                        }
                        break
                    }
                }
                skipWs()
                require(pos < s.length && s[pos] == ')') { "expected ')' in '$s'" }
                pos++
                Call(tok, args)
            } else {
                tok.toIntOrNull()?.let { Num(it) } ?: Ref(tok)
            }
        }

        private fun parseSet(): FExpr {
            val end = s.indexOf('}', pos + 1)
            require(end >= 0) { "expected '}' in '$s'" }
            val intervals = parseSetIntervals(s.substring(pos + 1, end))
            pos = end + 1
            return SetLit(SetIntervalValues(intervals))
        }

        private fun readToken(): String {
            val start = pos
            // `%` lets a group's scalar template parse its `%i` placeholders as `Ref`s (`substitute` then
            // replaces them per instance); a real expression never contains `%` (modulo is `mod`).
            while (pos < s.length && isTokenChar(s[pos])) pos++
            require(pos > start) { "expected token in '$s' at $pos" }
            return s.substring(start, pos)
        }

        private fun skipWs() {
            while (pos < s.length && s[pos].isWhitespace()) pos++
        }
    }
}
