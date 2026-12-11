package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.floor

internal class OrdinaryIncidentForecast {
    class Frame(
        val ordinary: SearchDecision,
        val deferred: SearchDecision,
        val optimalPoint: Boolean,
        val farkas: OrdinaryFarkasCensus.Reading?,
    )

    private class Pending(val frame: Frame, val owner: LpExactState, val stamp: Int)

    private var pending: Pending? = null

    fun clear() {
        pending = null
    }

    @Suppress("LongParameterList")
    fun observe(
        variable: VarRef,
        point: Double,
        alternatives: List<SearchDecision>,
        session: PropagationSession,
        cutoff: Double,
        owner: LpExactState,
        stamp: Int,
        relaxation: LpRelaxation,
        optimalPoint: Boolean,
        farkasCensus: OrdinaryFarkasCensus?,
        value: (VarRef) -> Double,
        current: () -> Boolean,
    ) {
        clear()
        if (cutoff != Double.POSITIVE_INFINITY || !current() ||
            !matchesSplit(variable, point, alternatives)
        ) return
        val ordinary = alternatives[0]
        val deferred = alternatives[1]
        val cancelled = { !current() }
        val farkas = farkasCensus?.inspect(variable, point, relaxation, session, value, cancelled)
        if (!current()) return
        pending = Pending(Frame(ordinary, deferred, optimalPoint, farkas), owner, stamp)
    }

    fun commit(decision: SearchDecision, stamp: Int, owner: LpExactState?, current: () -> Boolean): Frame? {
        val candidate = pending ?: return null
        clear()
        if (decision !== candidate.frame.ordinary || stamp != candidate.stamp ||
            owner !== candidate.owner || !current()
        ) return null
        return candidate.frame
    }

    private fun matchesSplit(variable: VarRef, point: Double, alternatives: List<SearchDecision>): Boolean {
        if (alternatives.size != 2 || !point.isFinite() || abs(point) >= DOUBLE_INTEGER_LIMIT) return false
        val lower = floor(point)
        val fraction = point - lower
        if (fraction <= FRACTION_TOLERANCE || fraction >= 1.0 - FRACTION_TOLERANCE) return false
        val down: SearchDecision
        val up: SearchDecision
        when (variable) {
            is VarRef.Bool -> {
                if (lower != 0.0) return false
                down = SearchDecision.Bool(Lit.make(variable.varId, false))
                up = SearchDecision.Bool(Lit.make(variable.varId, true))
            }
            is VarRef.IntVar -> {
                down = SearchDecision.IntAtMost(variable.varId, lower.toLong())
                up = SearchDecision.IntAtLeast(variable.varId, lower.toLong() + 1L)
            }
        }
        return (alternatives[0] == down && alternatives[1] == up) ||
            (alternatives[0] == up && alternatives[1] == down)
    }

}

private const val FRACTION_TOLERANCE = 1e-6
private const val DOUBLE_INTEGER_LIMIT = 9_007_199_254_740_992.0
