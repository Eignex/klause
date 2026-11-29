package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.exactBasisReplayProbe
import com.eignex.klause.theory.qflra.QfLraSystem
import com.eignex.klause.theory.qflra.toExactLpModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import com.eignex.util.process.printErrorLine

/** Run the constructed exact basis replay through parsed SMT-LIB source authority. */
fun replayExactBasisSource(open: () -> CharSource, cancellation: ExecutionControl): Map<String, String>? {
    val parsed = SmtLib.parse(open, cancellation = cancellation)
    val problem = parsed.source.originalSource as? Problem ?: return null
    if (problem.numBoolVars != 0 || problem.numIntVars != 0 || parsed.objective != null) return null
    val state = LpExactState(QfLraSystem(problem).build { null }.toExactLpModel())
    printErrorLine("basis-replay-source n=${state.model.n} m=${state.model.m}")
    val working = state.toWorkingModel() ?: return null
    val checked = exactBasisReplayProbe(working, null, cancellation) ?: return null
    val point = checked.witness?.primal ?: return null
    return parsed.realVarNames.mapValues { (_, id) -> smtRealTerm(point[id].toString()) }
}
