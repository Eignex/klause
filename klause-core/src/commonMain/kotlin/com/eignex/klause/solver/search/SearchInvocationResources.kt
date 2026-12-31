package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.orFailureOf

@InternalKlauseApi
class SearchInvocationResources : AutoCloseable {
    private val resources = ArrayList<AutoCloseable>()
    private var closed = false

    fun <T : AutoCloseable> own(resource: T): T {
        check(!closed) { "search invocation is closed" }
        if (resources.none { it === resource }) resources += resource
        return resource
    }

    fun ownComponent(component: SearchComponent) {
        if (component is AutoCloseable) own(component)
    }

    override fun close() = closeAfter(null)

    // Every owner must release even when an earlier cleanup fails.
    fun closeAfter(primary: Throwable?) {
        if (closed) return
        closed = true
        var failure = primary
        while (resources.isNotEmpty()) {
            val resource = resources.removeAt(resources.lastIndex)
            failure = failure.orFailureOf { resource.close() }
        }
        if (primary == null) failure?.let { throw it }
    }
}
