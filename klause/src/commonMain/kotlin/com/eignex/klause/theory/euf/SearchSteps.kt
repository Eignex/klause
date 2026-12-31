package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.collections.IntArrayList

// Pays for one step of a loop and says whether to leave it. The poll reads the clock once in a while, so a loop may
// call this on every turn.
internal fun SearchContext.cancelledAfterStep(): Boolean {
    val cancellation = executionControls.cancellation
    cancellation.charge(1L)
    return cancellation.pollStop()
}

// Checks the indices below [count], which may grow meanwhile, and goes on past what a check publishes. [check] answers
// null when it published nothing. A result that ends the leaf check also ends the pass.
internal inline fun publishAll(count: () -> Int, check: (Int) -> ComponentCheck?): ComponentCheck? {
    var published: ComponentCheck? = null
    var index = 0
    while (index < count()) {
        val result = check(index++) ?: continue
        if (result !is ComponentCheck.Feasible) return result
        published = result
    }
    return published
}

// Work items of [width] integers, each queued at the decision level that raised it.
internal class IntLevelQueue(private val width: Int = 1) {
    private val items = IntArrayList()
    private val levels = IntArrayList()
    private var head = 0

    fun isEmpty(): Boolean = head == levels.size
    fun isNotEmpty(): Boolean = head < levels.size
    fun atHead(part: Int = 0): Int = items[head * width + part]
    val level: Int get() = levels[head]

    fun containsFirst(item: Int): Boolean {
        for (i in head until levels.size) if (items[i * width] == item) return true
        return false
    }

    fun advance() {
        head++
        if (isEmpty()) clear()
    }

    fun add(item: Int, level: Int) {
        items.add(item)
        levels.add(level)
    }

    fun add(first: Int, second: Int, level: Int) {
        items.add(first)
        items.add(second)
        levels.add(level)
    }

    // An item that [visit] leaves by returning from the caller stays at the head.
    inline fun drain(context: SearchContext, visit: (Int) -> Unit): ComponentResult {
        while (isNotEmpty()) {
            if (context.cancelledAfterStep()) return ComponentResult.Indeterminate
            visit(atHead())
            advance()
        }
        return ComponentResult.Consistent
    }

    private fun clear() {
        items.clear()
        levels.clear()
        head = 0
    }

    fun retractAbove(decisionLevel: Int) {
        var end = levels.size
        while (end > head && levels[end - 1] > decisionLevel) end--
        if (end < levels.size) {
            items.truncateTo(end * width)
            levels.truncateTo(end)
        }
        if (levels.size == head) clear()
    }
}
