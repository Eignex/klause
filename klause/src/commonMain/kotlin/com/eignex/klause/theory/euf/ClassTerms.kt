package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.util.collections.MutableIntIntMap

// One registered term per congruence class and term kind, so that merging two classes links a single pair of terms
// rather than every pair. The links form a spanning tree over the registered terms of a class.
internal class ClassTerms(
    private val cc: CongruenceClosureComponent,
    kinds: Int,
    private val owner: LiteralSplitComponent,
) {
    private val termOfRep = Array(kinds) { MutableIntIntMap() }
    private val anchors = ClassAnchorTrail()
    private val lateTerms = ArrayList<LateTerm>()
    private var following = false

    // Pairs of registered terms that congruence made equal and whose equality literal is still to be asserted.
    val pendingLinks = ArrayList<Link>()

    // Follows [cc] from the first term on, so that an unused component adds no listener.
    fun register(term: Int, kind: Int) {
        if (!following) {
            following = true
            cc.addMergeListener { absorbedRep, survivingRep -> merge(absorbedRep, survivingRep, owner.currentLevel) }
            cc.addRetractListener { decisionLevel ->
                owner.clearSplit()
                retract(decisionLevel)
            }
        }
        val level = owner.currentLevel
        index(term, kind, level)
        if (level > 0) lateTerms.add(LateTerm(term, kind, minSeenLevel = level))
    }

    private fun index(term: Int, kind: Int, level: Int) {
        val rep = cc.representative(term)
        val terms = termOfRep[kind]
        val existing = terms.getOrDefault(rep, -1)
        if (existing < 0) {
            anchors.index(terms, rep, term, level)
        } else if (existing != term) {
            pendingLinks.add(Link(existing, term, kind))
        }
    }

    private fun merge(absorbedRep: Int, survivingRep: Int, level: Int) {
        for (kind in termOfRep.indices) {
            val terms = termOfRep[kind]
            if (terms.size == 0) continue
            val moved = terms.getOrDefault(absorbedRep, -1)
            if (moved < 0) continue
            val previous = terms.getOrDefault(survivingRep, -1)
            if (previous >= 0 && moved != previous) pendingLinks.add(Link(moved, previous, kind))
            anchors.merge(terms, absorbedRep, survivingRep, moved, previous, level)
        }
    }

    private fun retract(decisionLevel: Int) {
        pendingLinks.clear()
        anchors.retract(decisionLevel)
        lateTerms.retractLate(decisionLevel) { index(it.term, it.kind, decisionLevel) }
    }

    // Asserts the equality literal that [literalOf] gives for each pending link. The links are dropped whatever the
    // result, a non-local return from [literalOf] included.
    inline fun assertLinks(context: SearchContext, literalOf: (Link) -> Int?): ComponentResult {
        try {
            var next = 0
            while (next < pendingLinks.size) {
                if (context.cancelled()) return ComponentResult.Indeterminate
                val link = pendingLinks[next++]
                if (!linked(link)) continue
                val literal = literalOf(link) ?: return ComponentResult.Indeterminate
                val result = assertEquality(context, literal, link.termA, link.termB) ?: continue
                if (result !is ComponentResult.Consistent) return result
            }
            return ComponentResult.Consistent
        } finally {
            pendingLinks.clear()
        }
    }

    fun linked(link: Link): Boolean = cc.areEqual(link.termA, link.termB)

    // Asserts [literal], the equality of two terms that congruence made equal, or returns null without a proof of it.
    fun assertEquality(context: SearchContext, literal: Int, termA: Int, termB: Int): ComponentResult? {
        val truth = context.litTruth(literal)
        if (truth == true) return ComponentResult.Consistent
        val proof = cc.explainEquality(termA, termB) ?: return null
        return context.implyProven(literal, proof, falsified = truth != null)
    }

    class Link(val termA: Int, val termB: Int, val kind: Int)

    private class LateTerm(val term: Int, val kind: Int, override var minSeenLevel: Int) : LateEntry
}

// A class keeps its own anchor when both sides have one. Only the absorbed entry and a newly occupied
// destination need undoing. Each owner replays late registrations after restoring its maps.
internal class ClassAnchorTrail {
    private class Change(
        val level: Int,
        val terms: MutableIntIntMap,
        val remove: Int,
        val restore: Int = -1,
        val value: Int = -1,
    )

    private val changes = ArrayList<Change>()

    fun index(terms: MutableIntIntMap, rep: Int, term: Int, level: Int) {
        terms.put(rep, term)
        if (level > 0) changes.add(Change(level, terms, rep))
    }

    fun merge(terms: MutableIntIntMap, from: Int, to: Int, moved: Int, kept: Int, level: Int) {
        if (moved < 0) return
        terms.remove(from)
        if (kept < 0) terms.put(to, moved)
        if (level > 0) changes.add(Change(level, terms, if (kept < 0) to else -1, from, moved))
    }

    fun retract(level: Int) {
        while (changes.isNotEmpty() && changes.last().level > level) {
            val change = changes.removeAt(changes.lastIndex)
            if (change.remove >= 0) change.terms.remove(change.remove)
            if (change.restore >= 0) change.terms.put(change.restore, change.value)
        }
    }
}
