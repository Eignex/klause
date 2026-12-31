package com.eignex.klause.formats.xcsp3

import com.eignex.util.io.CharReader
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

/** Minimal XML element tree for XCSP3 parsing. */
class XmlElement(
    /** Element tag name. */
    val tag: String,
    /** Attributes by name. */
    val attributes: Map<String, String>,
    /** Direct child elements. */
    val children: List<XmlElement>,
    private val directText: String,
) {
    /** Concatenated text under this element and its descendants. */
    val textContent: String by lazy(LazyThreadSafetyMode.NONE) {
        if (children.isEmpty()) directText else directText + children.joinToString("") { it.textContent }
    }

    // Cached because substituteParams runs once per `<args>` row on a shared group template.
    private val directTextHasPercent: Boolean by lazy(LazyThreadSafetyMode.NONE) { '%' in directText }

    /** Attribute [name], or empty string if absent. */
    fun attr(name: String): String = attributes[name].orEmpty()

    /** First direct child with [tag], or null. */
    fun child(tag: String): XmlElement? = children.firstOrNull { it.tag == tag }

    /** Substitute `%i`, `%i..%j` (parameter range) and `%...` placeholders for group-template
     *  instantiation. Per the XCSP3 convention, `%...` denotes the parameters **not** explicitly
     *  referenced elsewhere in the template ([usedIndices]); with none referenced it is all of them. */
    fun substituteParams(tokens: List<String>, usedIndices: Set<Int> = emptySet()): XmlElement = XmlElement(
        tag,
        attributes,
        children.map { it.substituteParams(tokens, usedIndices) },
        // A `%`-free text is reused verbatim, so a large template literal is not rescanned per row.
        if (!directTextHasPercent) directText else expandParams(directText, tokens, usedIndices),
    )

    /** Parameter indices explicitly referenced (`%i` / `%i..%j`) in this element and its descendants —
     *  the complement of what `%...` expands to. */
    fun explicitParamIndices(): Set<Int> = buildSet { collectExplicitParams(this) }

    private fun collectExplicitParams(into: MutableSet<Int>) {
        if (directTextHasPercent) collectExplicitParams(directText, into)
        for (child in children) child.collectExplicitParams(into)
    }
}

// Reports each placeholder of [text] with its extent and indices: `%i` has no `hi` and `%...` neither index, both given
// as -1. A lone `%` is text. Hand-scanned to avoid a regex per instantiation.
private inline fun scanParams(text: String, reference: (from: Int, to: Int, lo: Int, hi: Int) -> Unit) {
    var from = text.indexOf('%')
    while (from >= 0) {
        val end = digitsEnd(text, from + 1)
        var to = from + 1
        if (text.startsWith("...", from + 1)) {
            to = from + 4
            reference(from, to, -1, -1)
        } else if (end > from + 1) {
            val lo = text.substring(from + 1, end).toInt()
            val rangeEnd = if (text.startsWith("..%", end)) digitsEnd(text, end + 3) else -1
            val isRange = rangeEnd > end + 3
            to = if (isRange) rangeEnd else end
            reference(from, to, lo, if (isRange) text.substring(end + 3, rangeEnd).toInt() else -1)
        }
        from = text.indexOf('%', to)
    }
}

private fun digitsEnd(text: String, from: Int): Int {
    var end = from
    while (end < text.length && text[end].isDigit()) end++
    return end
}

// An out-of-range `%i` is left verbatim.
private fun expandParams(text: String, tokens: List<String>, usedIndices: Set<Int>): String {
    val sb = StringBuilder(text.length)
    var copied = 0
    scanParams(text) { from, to, lo, hi ->
        sb.append(text, copied, from)
        when {
            lo < 0 -> appendJoined(sb, tokens.indices.filter { it !in usedIndices }, tokens)
            hi >= 0 -> appendJoined(sb, lo..hi, tokens)
            lo < tokens.size -> sb.append(tokens[lo])
            else -> sb.append(text, from, to)
        }
        copied = to
    }
    return sb.append(text, copied, text.length).toString()
}

private fun appendJoined(sb: StringBuilder, indices: Iterable<Int>, tokens: List<String>) {
    var first = true
    for (idx in indices) {
        val t = tokens.getOrNull(idx) ?: continue
        if (!first) sb.append(' ')
        sb.append(t)
        first = false
    }
}

private fun collectExplicitParams(text: String, into: MutableSet<Int>) {
    scanParams(text) { _, _, lo, hi ->
        if (hi >= 0) {
            into.addAll(lo..hi)
        } else if (lo >= 0) {
            into.add(lo)
        }
    }
}

/** Parse a single XML document, returning its root element. */
fun parseXml(src: String): XmlElement = XmlReader(src).parseDocument()

// Streams through a forward-only CharReader, so a huge document is never held whole. parseElement materializes
// one bounded subtree (a var decl, a constraint, a group template, an `<args>` row); the cursor methods walk the
// top level element by element so the containers themselves are never materialized.
internal class XmlReader(private val reader: CharReader) {
    private val openElements = ArrayDeque<String>()

    constructor(src: String) : this(CharReader(StringCharSource(src)))

    constructor(source: CharSource) : this(CharReader(source))

    fun parseDocument(): XmlElement {
        seekRoot()
        return parseElement().also {
            skipMisc()
            require(reader.eof()) { "unexpected content after root element" }
        }
    }

    private fun seekRoot() {
        skipMisc()
        require(!reader.eof() && reader.peek() == '<'.code) { "expected root element" }
    }

    // Leaves the cursor inside the root, returning its tag name and reporting each attribute.
    fun openRoot(onAttribute: ((String, String) -> Unit)? = null): String {
        seekRoot()
        val tag = peekTagName()
        require(enterPeeked(onAttribute)) { "root element must not be empty" }
        return tag
    }

    // The next child's tag name with the cursor left at its `<`, or null after consuming the open element's
    // closing tag.
    fun nextChildTag(): String? {
        if (hasChild(openElements.lastOrNull(), null)) return peekTagName()
        openElements.removeLast()
        return null
    }

    // Streamed containers skip inter-element whitespace. Materialized elements retain direct text.
    private fun hasChild(tag: String?, text: StringBuilder?): Boolean {
        while (true) {
            if (text == null) skipWs()
            require(!reader.eof()) { "unterminated element <$tag>" }
            when {
                reader.peek() != '<'.code -> {
                    if (text == null) error("unexpected text between child elements")
                    text.append(readText('<'.code))
                }
                matches("<!--") -> skipUntilAfter("-->")
                matches("<?") -> skipUntilAfter("?>")
                matches(CDATA_OPEN) -> {
                    repeat(CDATA_OPEN.length) { reader.advance() }
                    skipUntilAfter("]]>", text)
                }
                matches("</") -> {
                    reader.advance()
                    reader.advance()
                    val closeName = readName()
                    require(closeName == tag) { "mismatched closing tag </$closeName> for <$tag>" }
                    skipWs()
                    expect('>')
                    return false
                }
                else -> return true
            }
        }
    }

    fun materializeChild(): XmlElement = parseElement()

    // Consumes the peeked child's start tag, leaving the cursor inside it. False for a self-closing element,
    // which is then fully consumed.
    fun enterPeeked(onAttribute: ((String, String) -> Unit)? = null): Boolean {
        expect('<')
        val tag = readName()
        val entered = readAttributes({ "unterminated start tag" }) { name, value -> onAttribute?.invoke(name, value) }
        if (entered) openElements.addLast(tag)
        return entered
    }

    // Reads the rest of a start tag. False for a self-closing element.
    private inline fun readAttributes(unterminated: () -> String, onAttribute: (String, String) -> Unit): Boolean {
        while (true) {
            skipWs()
            require(!reader.eof()) { unterminated() }
            val c = reader.peek()
            if (c == '/'.code && reader.peek(1) == '>'.code) {
                reader.advance()
                reader.advance()
                return false
            }
            if (c == '>'.code) {
                reader.advance()
                return true
            }
            val name = readName()
            skipWs()
            expect('=')
            skipWs()
            onAttribute(name, readAttrValue())
        }
    }

    // Skip prolog, comments, doctype, and whitespace.
    private fun skipMisc() {
        while (!reader.eof()) {
            when {
                reader.peek().toChar().isWhitespace() -> reader.advance()
                matches("<?") -> skipUntilAfter("?>")
                matches("<!--") -> skipUntilAfter("-->")
                matches("<!") -> skipUntilAfter(">")
                else -> return
            }
        }
    }

    private fun parseElement(): XmlElement {
        expect('<')
        val tag = readName()
        val attrs = LinkedHashMap<String, String>()
        if (!readAttributes({ "unterminated start tag <$tag" }) { name, value -> attrs[name] = value }) {
            return XmlElement(tag, attrs, emptyList(), "")
        }
        val text = StringBuilder()
        val children = ArrayList<XmlElement>()
        while (hasChild(tag, text)) children.add(parseElement())
        return XmlElement(tag, attrs, children, text.toString())
    }

    private fun readName(): String {
        skipWs()
        return scanName("name", { reader.peek() }, { reader.advance() })
    }

    // Lookahead leaves the cursor at the opening bracket.
    private fun peekTagName(): String {
        var offset = 1
        return scanName("tag name", { reader.peek(offset) }, { offset++ })
    }

    private inline fun scanName(label: String, peek: () -> Int, advance: () -> Unit): String {
        val sb = StringBuilder()
        while (true) {
            val c = peek()
            if (c < 0 || c.toChar().isWhitespace() || c.toChar() in NAME_STOP) break
            sb.append(c.toChar())
            advance()
        }
        require(sb.isNotEmpty()) { "expected a $label" }
        return sb.toString()
    }

    private fun readAttrValue(): String {
        val q = reader.peek()
        require(q == '"'.code || q == '\''.code) { "expected quoted attribute value" }
        reader.advance()
        val value = readText(q)
        require(!reader.eof()) { "unterminated attribute value" }
        reader.advance()
        return value
    }

    private fun readText(delimiter: Int): String {
        val raw = StringBuilder()
        while (!reader.eof() && reader.peek() != delimiter) appendCurrent(raw)
        return decodeEntities(raw.toString())
    }

    private fun expect(c: Char) {
        require(!reader.eof() && reader.peek() == c.code) { "expected '$c'" }
        reader.advance()
    }

    private fun skipWs() {
        while (!reader.eof() && reader.peek().toChar().isWhitespace()) reader.advance()
    }

    private fun matches(lit: String): Boolean {
        for (i in lit.indices) if (reader.peek(i) != lit[i].code) return false
        return true
    }

    private fun skipUntilAfter(lit: String, text: StringBuilder? = null) {
        while (!reader.eof()) {
            if (matches(lit)) {
                repeat(lit.length) { reader.advance() }
                return
            }
            if (text == null) reader.advance() else appendCurrent(text)
        }
        throw IllegalArgumentException("unterminated '$lit'")
    }

    // Append the character under the cursor and consume it — the streaming analogue of a substring capture.
    private fun appendCurrent(sb: StringBuilder) {
        sb.append(reader.peek().toChar())
        reader.advance()
    }

    private fun decodeEntities(text: String): String {
        val first = text.indexOf('&')
        if (first < 0) return text
        val out = StringBuilder(text.length)
        var from = 0
        var amp = first
        while (amp >= 0) {
            out.append(text, from, amp)
            val semi = text.indexOf(';', amp + 1)
            require(semi >= 0) { "unterminated entity reference" }
            val entity = text.substring(amp + 1, semi)
            out.append(
                when (entity) {
                    "lt" -> '<'
                    "gt" -> '>'
                    "quot" -> '"'
                    "apos" -> '\''
                    "amp" -> '&'
                    else -> decodeNumericEntity(entity)
                },
            )
            from = semi + 1
            amp = text.indexOf('&', from)
        }
        out.append(text, from, text.length)
        return out.toString()
    }

    private fun decodeNumericEntity(entity: String): Char {
        val value = when {
            entity.startsWith("#x") -> entity.substring(2).toIntOrNull(16)
            entity.startsWith('#') -> entity.substring(1).toIntOrNull()
            else -> null
        } ?: throw IllegalArgumentException("unknown entity '&$entity;'")
        require(value in 0..0xffff && value !in 0xd800..0xdfff) { "invalid character entity '&$entity;'" }
        return value.toChar()
    }

    private companion object {
        private const val CDATA_OPEN = "<![CDATA["
        private const val NAME_STOP = "=/><"
    }
}
