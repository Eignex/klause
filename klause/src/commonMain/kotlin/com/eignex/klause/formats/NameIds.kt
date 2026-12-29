package com.eignex.klause.formats

// Dense ids for names in first-occurrence order, keyed on character ranges so that a repeated name allocates nothing.
// The range hash is our own because String.hashCode is not guaranteed identical across Kotlin targets.
internal class NameIds(sizeHint: Int = 0) {
    private var slotName = arrayOfNulls<String>(tableSize(sizeHint))
    private var slotId = IntArray(slotName.size)

    var size = 0
        private set

    // -1 for a name not seen.
    fun idOf(text: String, from: Int = 0, to: Int = text.length): Int {
        val slot = slotOf(text, from, to)
        return if (slotName[slot] == null) -1 else slotId[slot]
    }

    fun intern(text: String, from: Int = 0, to: Int = text.length): Int {
        val slot = slotOf(text, from, to)
        if (slotName[slot] != null) return slotId[slot]
        val id = size++
        slotName[slot] = text.substring(from, to)
        slotId[slot] = id
        if (size * 3 >= slotName.size * 2) grow()
        return id
    }

    // The slot that holds the name, or the free one it belongs in.
    private fun slotOf(text: String, from: Int, to: Int): Int {
        var hash = 0
        for (i in from until to) hash = 31 * hash + text[i].code
        val mask = slotName.size - 1
        var slot = (hash xor (hash ushr 16)) and mask
        while (true) {
            val name = slotName[slot] ?: return slot
            if (name.length == to - from && text.regionMatches(from, name, 0, name.length)) return slot
            slot = (slot + 1) and mask
        }
    }

    private fun grow() {
        val names = slotName
        val ids = slotId
        slotName = arrayOfNulls(names.size shl 1)
        slotId = IntArray(slotName.size)
        for (i in names.indices) {
            val name = names[i] ?: continue
            val slot = slotOf(name, 0, name.length)
            slotName[slot] = name
            slotId[slot] = ids[i]
        }
    }

    private companion object {
        fun tableSize(sizeHint: Int): Int {
            var cap = 16
            val want = sizeHint + (sizeHint shr 1) + 1 // ~1.5x headroom to keep the load factor low
            while (cap in 1 until want) cap = cap shl 1
            return cap
        }
    }
}
