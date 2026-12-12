package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.lp.compactRelaxationSupported
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd

// Keep source comparisons and their effective semantics while leaving Boolean channel factors to
// the ordinary harvest. Bounds from this relaxation transfer to the unchanged source.
internal class CompactHarvestRelaxation(
    private val engine: LpEngine,
    private val token: ExecutionControl,
    private val offer: Long,
) {
    var spent = 0L
        private set
    private val stop = token or ExecutionControl { spent >= offer }

    fun prepare(parent: LpRelaxation): LpRelaxation? {
        val source = engine.problem
        if (source.numBoolVars == 0 || engine.projections?.builtInRelaxation == false ||
            source.numFactors.toLong() > offer - spent || stop()
        ) return null
        val retained = IntArrayList()
        var rows = 0L
        for ((index, factor) in source.factors.withIndex()) {
            if (stop()) return null
            charge(1L)
            if (factor !is Linear && factor !is ExactLinear && factor !is ExactLinearInterval) continue
            val sides = (factor.linearForm as? LinearForm.Conjunction)?.rows ?: continue
            charge(sides.sumOf { 2L + 4L * it.size })
            if (stop() || sides.isEmpty()) continue
            if (sides.any { it.activator != LinearRow.ALWAYS || it.strict || it.relation == LinearOp.NE ||
                    !it.compactRelaxationSupported()
                }
            ) continue
            rows += sides.size
            retained.add(index)
        }
        if (rows < 2L || rows > parent.model.m / 2L || stop()) return null
        charge(2L * retained.size + source.numBoolVars + source.numIntVars)
        if (stop()) return null
        val factors = retained.toIntArray()
        val view = source.withFactors(Array(factors.size) { source.factors[factors[it]] })
        val projections = engine.projections?.projected(view, factors)
        val relaxer = CpToLpRelaxation(view, objective = null, deferred = true, projections = projections,
            reuseSourceTemplates = false)
        return try {
            var prepared: LpRelaxation? = null
            relaxer.prepareBuild(RootDomains(source), stop, onWork = { charge(it * LpNodeOverhead.BUILD) }) {
                prepared = it
            }.forEach { }
            prepared?.takeUnless { stop() || it.model.m > parent.model.m / 2 }
        } catch (_: LpAssemblyCancelled) {
            null
        } catch (_: CheckedLongOverflowException) {
            null
        }
    }

    private fun charge(work: Long) {
        spent = saturatedAdd(spent, work)
        token.charge(work)
        engine.noteRootOverhead(work)
    }
}
