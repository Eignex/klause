package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi

// Label lookup and ordered-pool construction for typed arm catalogs: A is the arm type and R its recipe.
@InternalKlauseApi
class ArmCatalog<A, R>(
    private val all: List<A>,
    private val label: (A) -> String,
    private val role: (A) -> ArmRole,
    private val make: (A) -> R,
) {
    private fun fromLabel(name: String): A = all.firstOrNull { label(it) == name }
        ?: error("unknown arm '$name' (have ${all.joinToString { label(it) }})")

    fun byLabel(name: String): R = make(fromLabel(name))

    fun factory(name: String): RankedRecipe<R> = factory(fromLabel(name))

    fun factory(arm: A): RankedRecipe<R> = RankedRecipe(role(arm)) { make(arm) }

    fun prioritize(order: List<A>, lead: List<A>): List<A> = buildList(order.size) {
        lead.filterTo(this) { it in order }
        order.filterTo(this) { it !in lead }
    }

    fun labels(order: List<A>): List<String> = order.map(label)

    fun ranked(order: List<A>): List<R> = order.map(make)
}
