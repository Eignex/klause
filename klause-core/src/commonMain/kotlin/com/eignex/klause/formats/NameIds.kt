package com.eignex.klause.formats

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.MutableIntObjectMap

// Compare character ranges directly so repeated names allocate nothing.
@InternalKlauseApi
class NameIds {
    private class Entry(val name: String, val id: Int, val next: Entry?)
    private val byHash = MutableIntObjectMap<Entry>()
    var size = 0
        private set

    fun idOf(text: String, from: Int = 0, to: Int = text.length): Int = lookup(text, from, to, insert = false)

    fun intern(text: String, from: Int = 0, to: Int = text.length): Int = lookup(text, from, to, insert = true)

    private fun lookup(text: String, from: Int, to: Int, insert: Boolean): Int {
        var hash = 0
        for (i in from until to) hash = 31 * hash + text[i].code
        val head = byHash[hash]
        var entry = head
        while (entry != null) {
            val name = entry.name
            if (name.length == to - from && text.regionMatches(from, name, 0, name.length)) return entry.id
            entry = entry.next
        }
        if (!insert) return -1
        byHash.put(hash, Entry(text.substring(from, to), size, head))
        return size++
    }
}
