package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchContext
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
    private val undoStack = ArrayList<Undo>()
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
            terms.put(rep, term)
            if (level > 0) undoStack.add(Undo.Index(level, kind, rep))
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
            terms.remove(absorbedRep)
            if (previous < 0) terms.put(survivingRep, moved)
            undoStack.add(Undo.Merge(level, kind, absorbedRep, survivingRep, moved, previous))
        }
    }

    private fun retract(decisionLevel: Int) {
        pendingLinks.clear()
        while (undoStack.isNotEmpty() && undoStack.last().level > decisionLevel) {
            val undo = undoStack.removeAt(undoStack.lastIndex)
            val terms = termOfRep[undo.kind]
            when (undo) {
                is Undo.Index -> terms.remove(undo.rep)

                is Undo.Merge -> {
                    if (undo.previous < 0) {
                        terms.remove(undo.survivingRep)
                    } else {
                        terms.put(undo.survivingRep, undo.previous)
                    }
                    terms.put(undo.absorbedRep, undo.moved)
                }
            }
        }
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
        val assigned = context.boolValue(literal ushr 1)
        val positive = (literal and 1) == 0
        if (assigned == positive) return ComponentResult.Consistent
        val proof = cc.explainEquality(termA, termB) ?: return null
        return context.implyProven(literal, proof, falsified = assigned != null)
    }

    class Link(val termA: Int, val termB: Int, val kind: Int)

    private class LateTerm(val term: Int, val kind: Int, override var minSeenLevel: Int) : LateEntry

    private sealed interface Undo {
        val level: Int
        val kind: Int

        class Index(override val level: Int, override val kind: Int, val rep: Int) : Undo
        class Merge(
            override val level: Int,
            override val kind: Int,
            val absorbedRep: Int,
            val survivingRep: Int,
            val moved: Int,
            val previous: Int,
        ) : Undo
    }
}
