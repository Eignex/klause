package com.eignex.klause.bench.source

import java.io.BufferedReader
import java.io.Writer

// Pure-Kotlin port of David M. Gay's Netlib `emps` decoder expanding MPC-compressed LP files into standard MPS.
internal object NetlibEmps {
    private const val TRTAB =
        "!\"#\$%&'()*+,-./0123456789;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^_`abcdefghijklmnopqrstuvwxyz{|}~"

    private val INV_TRTAB = IntArray(256) { 92 }.apply {
        for (i in TRTAB.indices) this[TRTAB[i].code] = i
    }

    private val BOUND_TYPES = arrayOf("UP", "LO", "FX", "FR", "MI", "PL")

    fun expand(input: BufferedReader, output: Writer, replaceBlanks: Boolean = true) {
        Decoder(input, output, replaceBlanks).run()
    }

    private class Decoder(
        private val input: BufferedReader,
        private val output: Writer,
        private val replaceBlanks: Boolean,
    ) {
        private val chkBuf = CharArray(76)
        private var ncs = 1
        private var canEnd = false
        private var nline = 0L
        private var nrow = 0
        private var cn = 0
        private var kmax = -1
        private var names = emptyArray<String>()
        private var numbers = emptyArray<String>()

        fun run() {
            chkBuf[0] = ' '
            var line = rdline() ?: return
            while (true) {
                kmax = -1
                ncs = 1
                while (!line.startsWith("NAME")) {
                    line = rdline() ?: return
                }
                canEnd = false
                output.write(line)
                output.write("\n")
                ncs = 1

                val stat1 = requireNotNull(rdline()) { "premature end of file in MPC statistics" }
                val stat2 = requireNotNull(rdline()) { "premature end of file in MPC statistics" }
                val s1 = stat1.trim().split(WHITESPACE).mapNotNull(String::toLongOrNull)
                val s2 = stat2.trim().split(WHITESPACE).mapNotNull(String::toLongOrNull)
                require(s1.size == 8 && s2.size == 3) { "bad MPC statistics lines: '$stat1' / '$stat2'" }
                nrow = s1[0].toInt()
                val ncol = s1[1].toInt()
                val nz = s1[3]
                val rhsnz = s1[5]
                val ranz = s1[7]
                val bdnz = s2[1]
                val ns = s2[2].toInt()

                ncs = 1
                cn = nrow
                names = Array(nrow + ncol + 1) { "" }
                numbers = Array(ns + 1) { "" }

                val cursor = LineCursor()
                for (i in 1..ns) {
                    if (!cursor.hasMore()) cursor.reset(requireNotNull(rdline()))
                    numbers[i] = exform(cursor)
                }
                kmax = ns

                for (i in 1..nrow) {
                    val rowLine = requireNotNull(rdline()) { "premature end of file in MPC rows" }
                    if (i == 1) output.write("ROWS\n")
                    require(rowLine.isNotEmpty()) { "empty row line at line $nline" }
                    val rowType = rowLine[0]
                    val rawRowName = rowLine.substring(1)
                    val rowName = if (replaceBlanks) rawRowName.replace(' ', '_') else rawRowName
                    output.write(" ")
                    output.write(rowType.code)
                    output.write("  ")
                    output.write(rowName)
                    output.write("\n")
                    namstore(i, rowName)
                }

                colout("COLUMNS", nz, 1)
                colout("RHS", rhsnz, 2)
                colout("RANGES", ranz, 3)
                colout("BOUNDS", bdnz, 4)

                if (ncs > 1) checkline()
                output.write("ENDATA\n")

                canEnd = true
                ncs = 1
                line = rdline() ?: return
            }
        }

        private fun colout(head: String, totalNz: Long, what: Int) {
            if (totalNz == 0L) {
                if (what <= 2) {
                    output.write(head)
                    output.write("\n")
                }
                return
            }
            var first = true
            var k = 0
            val cursor = LineCursor()
            var curCol = ""
            var row0 = ""
            var row1 = ""
            var rc1 = ""
            var rc2 = ""
            var remaining = totalNz
            while (remaining-- > 0L) {
                if (!cursor.hasMore()) cursor.reset(requireNotNull(rdline()))
                if (first) {
                    output.write(head)
                    output.write("\n")
                    first = false
                }
                var n: Int
                while (true) {
                    n = exindx(cursor)
                    if (n != 0) break
                    if (k != 0) {
                        writePair1(curCol, row0, rc1)
                        k = 0
                    }
                    val rawColName = cursor.rest()
                    val colName = if (replaceBlanks) {
                        if (rawColName.isEmpty()) head else rawColName.replace(' ', '_')
                    } else {
                        rawColName
                    }
                    curCol = colName.take(8)
                    if (what == 1) namstore(++cn, colName)
                    cursor.reset(requireNotNull(rdline()))
                }
                if (what >= 4) {
                    require(n in 1..6) { "bad bound type index $n at line $nline" }
                    if (!cursor.hasMore()) cursor.reset(requireNotNull(rdline()))
                    val colIdx = nrow + exindx(cursor)
                    row0 = namfetch(colIdx)
                    val btIdx = n - 1
                    if (n >= 4) {
                        output.write(" ")
                        output.write(BOUND_TYPES[btIdx])
                        output.write(" ")
                        writeFixed8(curCol)
                        output.write("  ")
                        output.write(row0.take(8))
                        output.write("\n")
                        continue
                    }
                    if (!cursor.hasMore()) cursor.reset(requireNotNull(rdline()))
                    rc1 = exform(cursor)
                    output.write(" ")
                    output.write(BOUND_TYPES[btIdx])
                    output.write(" ")
                    writeFixed8(curCol)
                    output.write("  ")
                    writeFixed8(row0)
                    output.write("  ")
                    output.write(rc1.take(15))
                    output.write("\n")
                } else {
                    if (k == 0) row0 = namfetch(n) else row1 = namfetch(n)
                    if (!cursor.hasMore()) cursor.reset(requireNotNull(rdline()))
                    if (k != 0) {
                        rc2 = exform(cursor)
                        writePair2(curCol, row0, rc1, row1, rc2)
                        k = 0
                    } else {
                        rc1 = exform(cursor)
                        k = 1
                    }
                }
            }
            if (k != 0) writePair1(curCol, row0, rc1)
        }

        private fun writePair1(col: String, row: String, value: String) {
            output.write("    ")
            writeFixed8(col)
            output.write("  ")
            writeFixed8(row)
            output.write("  ")
            output.write(value.take(15))
            output.write("\n")
        }

        private fun writePair2(col: String, row0: String, val0: String, row1: String, val1: String) {
            output.write("    ")
            writeFixed8(col)
            output.write("  ")
            writeFixed8(row0)
            output.write("  ")
            writeFixed15(val0)
            writeFixed8(row1)
            output.write("  ")
            output.write(val1.take(15))
            output.write("\n")
        }

        private fun writeFixed8(s: String) {
            val len = s.length.coerceAtMost(8)
            output.write(s, 0, len)
            repeat(8 - len) { output.write(' '.code) }
        }

        private fun writeFixed15(s: String) {
            val len = s.length.coerceAtMost(15)
            output.write(s, 0, len)
            repeat(15 - len) { output.write(' '.code) }
        }

        private fun namstore(index: Int, value: String) {
            require(index in 1 until names.size) { "MPC name index $index out of range" }
            names[index] = value.take(8)
        }

        private fun namfetch(index: Int): String {
            require(index in 1 until names.size) { "MPC name index $index out of range" }
            return names[index]
        }

        private fun checkchar(line: String) {
            var x = 0
            for (i in line.indices) {
                val c = tr(line[i])
                x = if ((x and 1) != 0) (x ushr 1) + c + 16384 else (x ushr 1) + c
            }
            chkBuf[ncs++] = TRTAB[x % 92]
        }

        private fun checkline() {
            canEnd = false
            while (true) {
                val expected = String(chkBuf, 0, ncs)
                nline++
                val actual = input.readLine()?.trimEnd('\r')
                    ?: error("premature end of file reading MPC checksum at line $nline")
                if (actual == expected) {
                    ncs = 1
                    return
                }
                if (actual.startsWith(':') && ncs <= 71) {
                    checkchar(actual)
                    output.write(actual, 1, actual.length - 1)
                    output.write("\n")
                    continue
                }
                error("MPC checksum mismatch at line $nline: expected '$expected', got '$actual'")
            }
        }

        private fun rdline(): String? {
            while (true) {
                nline++
                val line = input.readLine()?.trimEnd('\r')
                if (line == null) {
                    if (canEnd) return null
                    error("premature end of file at line $nline")
                }
                checkchar(line)
                if (ncs >= 72) checkline()
                if (line.startsWith(':')) {
                    output.write(line, 1, line.length - 1)
                    output.write("\n")
                    continue
                }
                return line
            }
        }

        private fun exindx(cursor: LineCursor): Int {
            var k = tr(cursor.nextChar())
            require(k < 46) { "bad MPC index at line $nline" }
            if (k >= 23) return k - 23
            var x = k
            while (true) {
                k = tr(cursor.nextChar())
                x = x * 46 + k
                if (k >= 46) return x - 46
            }
        }

        private fun exform(cursor: LineCursor): String {
            var k = tr(cursor.peekChar())
            if (k < 46) {
                val idx = exindx(cursor)
                require(idx in 1..kmax) { "MPC number index $idx > kmax=$kmax at line $nline" }
                return numbers[idx]
            }
            cursor.nextChar()
            val sbuf = StringBuilder(32)
            val db = CharArray(32)
            var d = 0
            k -= 46
            val nelim: Int
            if (k >= 23) {
                sbuf.append('-')
                k -= 23
                nelim = 11
            } else {
                nelim = 12
            }
            if (k >= 11) {
                k -= 11
                db[d++] = '.'
                var x: Long
                if (k >= 6) {
                    x = (k - 6).toLong()
                } else {
                    x = k.toLong()
                    while (true) {
                        val next = tr(cursor.nextChar())
                        x = x * 46L + next
                        if (next >= 46) {
                            x -= 46L
                            break
                        }
                    }
                }
                if (x == 0L) {
                    db[d++] = '0'
                } else {
                    while (x != 0L) {
                        db[d++] = ('0'.code + (x % 10L).toInt()).toChar()
                        x /= 10L
                    }
                }
                while (d > 0) sbuf.append(db[--d])
            } else {
                var ex = tr(cursor.nextChar()) - 50
                var x = tr(cursor.nextChar()).toLong()
                var y = 0L
                while (--k >= 0) {
                    if (x >= 100_000_000L) {
                        y = x
                        x = tr(cursor.nextChar()).toLong()
                    } else {
                        x = x * 92L + tr(cursor.nextChar())
                    }
                }
                if (y != 0L) {
                    while (x > 1L) {
                        db[d++] = ('0'.code + (x % 10L).toInt()).toChar()
                        x /= 10L
                    }
                    while (true) {
                        db[d++] = ('0'.code + (y % 10L).toInt()).toChar()
                        if (y < 10L) break
                        y /= 10L
                    }
                } else if (x != 0L) {
                    while (true) {
                        db[d++] = ('0'.code + (x % 10L).toInt()).toChar()
                        if (x < 10L) break
                        x /= 10L
                    }
                } else {
                    db[d++] = '0'
                }
                var nd = d + ex
                if (ex > 0 && (nd < nelim || ex < 3)) {
                    while (d > 0) sbuf.append(db[--d])
                    while (ex-- > 0) sbuf.append('0')
                    sbuf.append('.')
                } else if (ex <= 0 && nd >= 0) {
                    while (--nd >= 0) sbuf.append(db[--d])
                    sbuf.append('.')
                    while (d > 0) sbuf.append(db[--d])
                } else if (ex <= 0 && ex > -nelim) {
                    sbuf.append('.')
                    while (++nd <= 0) sbuf.append('0')
                    while (d > 0) sbuf.append(db[--d])
                } else {
                    ex += d - 1
                    if (ex == -10) {
                        ex = -9
                    } else {
                        if (ex > 9 && ex <= d + 8) {
                            do {
                                sbuf.append(db[--d])
                            } while (--ex > 9)
                        }
                        sbuf.append(db[--d])
                    }
                    sbuf.append('.')
                    while (d > 0) sbuf.append(db[--d])
                    sbuf.append('E')
                    if (ex < 0) {
                        sbuf.append('-')
                        ex = -ex
                    }
                    var ed = 0
                    while (ex != 0) {
                        db[ed++] = ('0'.code + ex % 10).toChar()
                        ex /= 10
                    }
                    while (ed > 0) sbuf.append(db[--ed])
                }
            }
            val raw = sbuf.toString()
            return if (raw.length < 12) " ".repeat(12 - raw.length) + raw else raw
        }

        private fun tr(c: Char): Int = INV_TRTAB[c.code and 0xFF]
    }

    private class LineCursor {
        private var line = ""
        private var pos = 0

        fun reset(next: String) {
            line = next
            pos = 0
        }

        fun hasMore(): Boolean = pos < line.length

        fun peekChar(): Char = if (pos < line.length) line[pos] else '\u0000'

        fun nextChar(): Char = if (pos < line.length) line[pos++] else '\u0000'

        fun rest(): String = if (pos < line.length) line.substring(pos) else ""
    }

    private val WHITESPACE = Regex("""\s+""")
}
