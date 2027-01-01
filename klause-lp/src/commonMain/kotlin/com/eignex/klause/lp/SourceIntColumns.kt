package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem

// The root-propagation fold once the bake has run, the declaration before it: presolve relaxes a source
// model whose bake is deferred. Node-invariant; a per-node bound comes from the propagation session, and
// reading a root box where the live one is meant loses every decision above the node. Whether the
// endpoints are the model's own is `statesLowerBound` / `statesUpperBound`.
@InternalKlauseApi
fun Problem.rootDomainOf(v: Int): IntDomain = finiteIntDomain(v)

// Copies the whole table; read one column through `rootDomainOf`.
@InternalKlauseApi
fun Problem.rootDomainsOf(): Array<IntDomain> = finiteIntDomains()

// A side closed by an invented box bounds the search, not the model, so a row or cut leaning on it cannot
// be published as globally valid. A bound proved by the root fold or presolve counts as stated.
// `Problem.withIntDomains` cannot tell invention from proof: it boxes a wide column while keeping the wide
// bound, and separating those needs provenance the source model does not carry.
@InternalKlauseApi
fun Problem.statesLowerBound(v: Int): Boolean = intBounds.hasLower(v)

@InternalKlauseApi
fun Problem.statesUpperBound(v: Int): Boolean = intBounds.hasUpper(v)

@InternalKlauseApi
fun Problem.statesBothBounds(v: Int): Boolean = statesLowerBound(v) && statesUpperBound(v)

@InternalKlauseApi
fun Problem.statesBothBounds(vars: IntArray): Boolean = vars.all { statesBothBounds(it) }

// A `{0, 1}` box over a column the source left open is a search restriction, not a binary declaration.
@InternalKlauseApi
fun Problem.statesBinary(v: Int): Boolean =
    statesBothBounds(v) && rootDomainOf(v).let { it.min == 0L && it.max == 1L }

// For derivations whose validity rests on a sign rather than on the endpoint's value.
@InternalKlauseApi
fun Problem.statesLowerBoundAtLeast(v: Int, floor: Long): Boolean =
    statesLowerBound(v) && rootDomainOf(v).min >= floor

// A size estimate must decline exactly where the build declines, so the box and the stated-bounds reading
// travel together. Built once per model and shared across its factors, since the table read copies.
@InternalKlauseApi
class RootBoxes(
    val problem: Problem,
    private val domains: Array<IntDomain> = problem.rootDomainsOf(),
    val tuning: LpTuning = LpTuning.DEFAULT,
) {

    fun domain(v: Int): IntDomain = domains[v]

    fun statesBothBounds(v: Int): Boolean = problem.statesBothBounds(v)

    fun statesBothBounds(vars: IntArray): Boolean = problem.statesBothBounds(vars)
}

@InternalKlauseApi
suspend fun SequenceScope<Unit>.prepareRootBoxes(
    problem: Problem,
    tuning: LpTuning = LpTuning.DEFAULT,
): RootBoxes {
    val domains = arrayOfNulls<IntDomain>(problem.numIntVars)
    yield(Unit)
    for (v in domains.indices) {
        domains[v] = problem.rootDomainOf(v)
        if ((v + 1) % 256 == 0) yield(Unit)
    }
    @Suppress("UNCHECKED_CAST")
    return RootBoxes(problem, domains as Array<IntDomain>, tuning)
}

@InternalKlauseApi
suspend fun SequenceScope<Unit>.prepareStatesBothBounds(problem: Problem, vars: IntArray): Boolean {
    for ((position, v) in vars.withIndex()) {
        if (!problem.statesBothBounds(v)) return false
        if ((position + 1) % 256 == 0) yield(Unit)
    }
    return true
}

// How many values the domains of `vars` list together, or null when one is open or the count is outside `1..limit`.
@InternalKlauseApi
suspend fun SequenceScope<Unit>.prepareValueCells(boxes: RootBoxes, vars: IntArray, limit: Int): Long? {
    if (!prepareStatesBothBounds(boxes.problem, vars)) return null
    var cells = 0L
    for ((position, v) in vars.withIndex()) {
        val span = boxes.domain(v).spanOrNull(limit.toLong() - cells) ?: return null
        cells += span.size.toLong()
        if ((position + 1) % 256 == 0) yield(Unit)
    }
    return cells.takeIf { it in 1L..limit }
}

@InternalKlauseApi
fun RelaxationBuilder.valueCellsOrNull(vars: IntArray, limit: Int): Long? {
    if (!statesBothBounds(vars)) return null
    var cells = 0L
    for (v in vars) {
        val span = rootDomain(v).spanOrNull(limit.toLong() - cells) ?: return null
        cells += span.size.toLong()
    }
    return cells.takeIf { it in 1L..limit }
}
