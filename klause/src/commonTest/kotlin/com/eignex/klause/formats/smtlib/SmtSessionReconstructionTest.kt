package com.eignex.klause.formats.smtlib

import com.eignex.klause.solution.Sample
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtSessionReconstructionTest {
    @Test
    fun `session capture preserves shared binary datatype dag without exponential traversal`() {
        val leaf = SmtValue.Real("0.5")
        var shared: SmtValue = SmtValue.Application("node", listOf(leaf, leaf))
        repeat(27) { shared = SmtValue.Application("node", listOf(shared, shared)) }
        val declaration = SmtSourceDeclaration("x", emptyList(), SmtSort.Uninterpreted("T"))
        val base = admitSmt("(declare-const flag Bool) (assert flag)")
        val problem = base.copy(
            sourceBindings = listOf(SmtSourceBinding(declaration, SmtReconstruction { shared })),
        )
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 5_000L }, WorkMeter { work += it })

        problem.reconstructSessionModel(Sample(booleanArrayOf(true), longArrayOf()), control)

        assertTrue(work < 5_000L)
    }

    @Test
    fun `incremental session solves and validates depth twenty six shared binary datatype dag`() {
        val depth = 26
        val script = buildString {
            appendLine("(declare-datatype T ((leaf) (node (l T) (r T))))")
            appendLine("(declare-const x T)")
            append("(assert (= x ")
            for (i in 0..depth) {
                val rhs = if (i == 0) "leaf" else "(node t${i - 1} t${i - 1})"
                append("(let ((t$i $rhs)) ")
            }
            append("t$depth")
            repeat(depth + 1) { append(')') }
            appendLine("))")
            appendLine("(check-sat)")
        }

        val (replies, work) = boundedNativeReplies(script, limit = 100_000L)

        assertEquals(listOf("sat"), replies)
        assertTrue(work < 100_000L)
    }

    @Test
    fun `incremental session preserves shared binary datatype dag beside extensional arrays`() {
        val depth = 10
        val script = buildString {
            appendLine("(declare-datatype T ((leaf) (node (l T) (r T))))")
            appendLine("(declare-const x T)")
            appendLine("(declare-const a (Array T Int))")
            append("(assert (= x ")
            for (i in 0..depth) {
                val rhs = if (i == 0) "leaf" else "(node t${i - 1} t${i - 1})"
                append("(let ((t$i $rhs)) ")
            }
            append("t$depth")
            repeat(depth + 1) { append(')') }
            appendLine("))")
            appendLine("(assert (= (select a x) 7))")
            appendLine("(check-sat)")
        }

        val (replies, work) = boundedNativeReplies(script, limit = 100_000L)

        assertEquals(listOf("sat"), replies)
        assertTrue(work < 100_000L)
    }

    private fun boundedNativeReplies(script: String, limit: Long): Pair<List<String>, Long> {
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= limit }, WorkMeter { work += it })
        val replies = ArrayList<String>()
        SmtLibSession.forIncremental(
            fallbackSolve = { error("snapshot fallback must not run for this script") },
            respond = replies::add,
            cancellation = control,
            queryControls = { SmtIncrementalQueryControls(cancellation = control) },
        ).use { it.execute(SExprReader(script)) }
        return replies to work
    }
}
