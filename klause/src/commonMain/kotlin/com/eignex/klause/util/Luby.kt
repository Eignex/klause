package com.eignex.klause.util

// The Luby restart sequence 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, … (Luby, Sinclair, Zuckerman,
// "Optimal speedup of Las Vegas algorithms", IPL 1993, https://doi.org/10.1016/0020-0190(93)90029-9),
// universally optimal up to a log factor for Las Vegas algorithms with an unknown runtime distribution.
// Knuth's reluctant-doubling form (TAOCP Vol. 4B §7.2.2.2): O(1) per step, starting at the first term.
internal class LubyIterator {
    private var u = 1L
    private var v = 1L

    val value: Long get() = v

    fun advance() {
        if ((u and -u) == v) {
            u += 1
            v = 1
        } else {
            v *= 2
        }
    }

    fun reset() {
        u = 1
        v = 1
    }
}
