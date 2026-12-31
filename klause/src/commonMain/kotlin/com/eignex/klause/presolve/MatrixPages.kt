package com.eignex.klause.presolve

// Only the coordinator freezes a version. Descendants copy the page table and detach a page on
// its first write. The serial matrix never freezes, so it always owns its pages.
internal class MatrixPages<T : Any> {
    private class Page(val owner: Any, val values: Array<Any?>)

    private val pages = ArrayList<Page>()
    private var owner = Any()
    var size = 0
        private set

    fun freeze() {
        owner = Any()
    }

    fun copyInto(dest: MatrixPages<T>) {
        dest.pages.addAll(pages)
        dest.size = size
    }

    @Suppress("UNCHECKED_CAST")
    operator fun get(slot: Int): T? = pages[slot / WIDTH].values[slot % WIDTH] as T?

    operator fun set(slot: Int, value: T?) {
        val index = slot / WIDTH
        val page = pages[index]
        val target = if (page.owner === owner) page else {
            Page(owner, page.values.copyOf()).also { pages[index] = it }
        }
        target.values[slot % WIDTH] = value
    }

    fun add(value: T?) {
        if (size % WIDTH == 0) pages.add(Page(owner, arrayOfNulls(WIDTH)))
        this[size++] = value
    }

    fun removeLast() {
        if (--size % WIDTH == 0) pages.removeAt(pages.lastIndex) else this[size] = null
    }

    companion object {
        const val WIDTH = 256
    }
}
