package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.floor

internal class LpPassiveValueChoice(
    private val applyAdvice: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
    private val pairSiblings: Boolean = false,
    withholdFirstOrder: Boolean = false,
) {
    private var nomination: SearchDecision? = null
    private var nominationStamp = -1
    private var changed = false
    private var withholdNextChange = withholdFirstOrder

    var nominationApplied = false
        private set

    val hasNomination: Boolean get() = nomination != null

    fun clear() {
        nomination = null
        changed = false
        nominationApplied = false
    }

    fun select(
        variable: VarRef,
        point: Double,
        alternatives: List<SearchDecision>,
        history: LpDirectionalHistory,
        stamp: Int,
        cutoff: Double = Double.POSITIVE_INFINITY,
        fresh: () -> Boolean,
    ): List<SearchDecision> {
        clear()
        if (alternatives.size != 2) return alternatives
        if (pairSiblings && (variable !is VarRef.IntVar || alternatives.first() !is SearchDecision.IntAtMost)) {
            return alternatives
        }
        charge(20L)
        observe("PASSIVE_VALUE_CHECK")
        if (!fresh()) return alternatives.also { observe("PASSIVE_VALUE_STALE") }
        val preferUp = (
            if (pairSiblings) true.takeIf { history.preferPairedUpperChild(variable, point, cutoff) }
            else history.preferGainDirection(variable, point, cutoff)
        ) ?: return alternatives.also { observe("PASSIVE_VALUE_NO_PROPOSAL") }
        val down: SearchDecision
        val up: SearchDecision
        when (variable) {
            is VarRef.Bool -> {
                down = SearchDecision.Bool((variable.varId shl 1) or 1)
                up = SearchDecision.Bool(variable.varId shl 1)
            }
            is VarRef.IntVar -> {
                down = SearchDecision.IntAtMost(variable.varId, floor(point).toLong())
                up = SearchDecision.IntAtLeast(variable.varId, floor(point).toLong() + 1L)
            }
        }
        if (alternatives != listOf(down, up) && alternatives != listOf(up, down)) return alternatives
        if (!fresh()) return alternatives.also { observe("PASSIVE_VALUE_STALE") }
        val proposal = if (preferUp) up else down
        changed = proposal != alternatives.first()
        val withhold = changed && withholdNextChange
        nominationApplied = applyAdvice && !withhold
        nomination = if (nominationApplied) proposal else alternatives.first()
        nominationStamp = stamp
        observe("PASSIVE_VALUE_COMPARED")
        observe(if (changed) "PASSIVE_VALUE_PROPOSAL_CHANGED" else "PASSIVE_VALUE_PROPOSAL_AGREED")
        observe(if (nominationApplied) "PASSIVE_VALUE_CONSUMED" else "PASSIVE_VALUE_WITHHELD")
        if (!fresh()) return alternatives.also {
            clear()
            observe("PASSIVE_VALUE_STALE")
        }
        if (withhold) withholdNextChange = false
        return if (nominationApplied && changed) alternatives.reversed() else alternatives
    }

    internal inline fun commit(decision: SearchDecision, stamp: Int, crossinline fresh: () -> Boolean): Boolean {
        val expected = nomination ?: return false
        charge(4L)
        observe("PASSIVE_VALUE_COMMIT_CHECK")
        val accepted = expected == decision && nominationStamp == stamp && fresh()
        val wasChanged = changed
        val applied = nominationApplied
        clear()
        if (!accepted) return false
        observe(if (applied) "PASSIVE_VALUE_COMMITTED" else "PASSIVE_VALUE_COMMIT_WITHHELD")
        if (wasChanged) observe(if (applied) "PASSIVE_VALUE_COMMIT_CHANGED"
        else "PASSIVE_VALUE_COMMIT_WITHHELD_CHANGED")
        return wasChanged
    }
}
