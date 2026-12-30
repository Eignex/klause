package com.eignex.klause.formats.smtlib

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SmtSessionValidationTest {
    @Test
    fun `failed assertions should preserve the scoped product in the next snapshot`() {
        val replies = ArrayList<String>()
        val sources = ArrayList<SmtLibProblem>()
        val session = SmtLibSession.forSnapshots({
            sources += it.parse().admit()
            SmtSessionResult("unknown")
        }, replies::add)

        session.execute(SExprReader("""
            (declare-const x Int)
            (define-fun square ((v Int)) Int (* v v))
            (assert (= (square x) 4))
            (assert (= (square missing) 9))
            (check-sat)
        """.trimIndent()))

        assertEquals(2, replies.size)
        assertTrue(replies.first().startsWith("(error "))
        assertEquals("unknown", replies.last())
        val source = sources.single()
        val product = source.model.factors.filterIsInstance<Product>().single()
        assertEquals(source.intVarNames.getValue("x"), product.a)
        assertEquals(product.a, product.b)
        assertTrue(source.model.intBounds.isOpenUpper(product.result))
    }

    @Test
    fun `named assumption terms introduce definitions without retaining the assumption`() {
        val (replies, snapshots) = recordSession("""
            (check-sat-assuming ((! true :named label)))
            (assert label)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat", "sat"), replies)
        assertTrue("(define-fun label () Bool true)" in snapshots.last())
        assertTrue("(assert true)" !in snapshots.last())
    }

    @Test
    fun `closed named terms in recursive definitions enter the command scope`() {
        val replies = sessionReplies("""
            (define-fun-rec f ((x Int)) Int (ite (! true :named ready) 0 (f x)))
            (assert ready)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat"), replies)
    }

    @Test
    fun `named terms cannot capture match variables with global names`() {
        val replies = sessionReplies("""
            (declare-const y Int)
            (declare-datatype D ((box (field Int))))
            (define-fun f ((x D)) Int (match x (((box y) (! y :named captured)))))
            (assert (= captured 0))
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(2, replies.size)
        assertTrue(replies.all { it.startsWith("(error ") })
    }

    @Test
    fun `invalid assertions preserve the previous checked model`() {
        val replies = sessionReplies("""
            (set-option :produce-models true)
            (declare-const p Bool)
            (check-sat)
            (assert 1)
            (get-model)
        """.trimIndent()) { SmtSessionResult("sat", trueModel) }

        assertEquals("sat", replies[0])
        assertTrue(replies[1].startsWith("(error "))
        assertEquals(trueModel.render(), replies[2])
    }

    @Test
    fun `later declarations cannot repair an earlier undefined assertion`() {
        val (replies, snapshots) = recordSession("(assert p) (declare-const p Bool) (check-sat)") {
            SmtSessionResult("sat")
        }

        assertTrue(replies[0].startsWith("(error "))
        assertEquals("sat", replies[1])
        assertTrue("(assert p)" !in snapshots.single())
    }

    @Test
    fun `named definitions survive global assertion scopes`() {
        val replies = sessionReplies("""
            (set-option :global-declarations true)
            (set-option :produce-assignments true)
            (push 1)
            (assert (! true :named label))
            (pop 1)
            (check-sat)
            (get-assignment)
        """.trimIndent()) { SmtSessionResult("sat", trueModel) }

        assertEquals(listOf("sat", "((label true))"), replies)
    }

    @Test
    fun `named value query definitions survive global scope pops`() {
        val (replies, snapshots) = recordSession("""
            (set-option :global-declarations true)
            (set-option :produce-models true)
            (push 1)
            (check-sat)
            (get-value ((! true :named label)))
            (pop 1)
            (assert label)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat", trueModel) }

        assertEquals(listOf("sat", "(((! true :named label) true))", "sat"), replies)
        assertTrue("(define-fun label () Bool true)" in snapshots.last())
        assertTrue("(assert label)" in snapshots.last())
    }

    @Test
    fun `named Boolean and arithmetic terms keep their distinct assignment roles`() {
        val replies = sessionReplies("""
            (set-option :produce-assignments true)
            (assert (! (= (! 1 :named one) 1) :named proposition))
            (check-sat)
            (get-assignment)
        """.trimIndent()) { SmtSessionResult("sat", trueModel) }

        assertEquals(listOf("sat", "((proposition true))"), replies)
    }

    @Test
    fun `malformed model queries preserve the checked interpretation`() {
        val replies = sessionReplies("""
            (set-option :produce-models true)
            (declare-const p Bool)
            (check-sat)
            (get-value ((not p p)))
            (get-value (p))
        """.trimIndent()) { SmtSessionResult("sat", trueModel) }

        assertTrue(replies[1].startsWith("(error "))
        assertEquals("((p true))", replies[2])
    }

    @Test
    fun `metadata does not override solver identity or unknown option defaults`() {
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add,
            version = "1.2.3", authors = "Example Authors")

        session.execute(SExprReader("""
            (set-info :name "arbitrary metadata")
            (set-info :custom "metadata")
            (get-info :name)
            (get-info :version)
            (get-info :authors)
            (get-info :custom)
            (get-option :random-seed)
            (set-option :unknown-option 0)
            (get-option :reproducible-resource-limit)
        """.trimIndent()))

        assertEquals(listOf("(:name \"klause\")", "(:version \"1.2.3\")",
            "(:authors \"Example Authors\")", "unsupported", "0", "unsupported", "0"), replies)
    }

    @Test
    fun `many declarations and assertions stay within a linear work budget`() {
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 25_000L }, WorkMeter { work += it })
        val replies = ArrayList<String>()
        val session = SmtLibSession({ SmtSessionResult("sat") }, replies::add, control)
        val script = buildString {
            append("(set-logic QF_LRA)\n")
            for (index in 0 until 300) {
                append("(declare-const x$index Real)\n")
            }
            for (index in 0 until 300) {
                append("(assert (>= x$index 0.0))\n")
            }
            append("(check-sat)\n")
        }

        session.execute(SExprReader(script))

        assertEquals(listOf("sat"), replies)
    }

    @Test
    fun `failed commands roll back partial named definitions`() {
        val replies = sessionReplies("""
            (assert (and (! true :named temp) 1))
            (declare-const temp Bool)
            (assert temp)
            (check-sat-assuming ((! 1 :named bad_assume)))
            (declare-const bad_assume Bool)
            (assert bad_assume)
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(3, replies.size)
        assertTrue(replies[0].startsWith("(error "))
        assertTrue(replies[1].startsWith("(error "))
        assertEquals("sat", replies[2])
    }

    @Test
    fun `recursive definitions reject named labels referencing the recursive symbol`() {
        val replies = sessionReplies("""
            (define-fun-rec f ((x Int)) Int (+ (! (f 0) :named bad) x))
            (declare-const f Int)
            (declare-const bad Int)
            (assert (= f bad))
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(2, replies.size)
        assertTrue(replies[0].startsWith("(error "))
        assertEquals("sat", replies[1])
    }

    @Test
    fun `popped named definitions can be redeclared when declarations are scoped`() {
        val replies = sessionReplies("""
            (push 1)
            (assert (! true :named label))
            (pop 1)
            (declare-const label Int)
            (assert (= label 1))
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat"), replies)
    }

    @Test
    fun `named value queries can reference model abstract values without leaking them`() {
        val model = object : SmtSessionModel {
            override fun render(): String = "()"
            override fun evaluate(term: SExpr): String = "true"
            override fun abstractValues(): Map<String, SmtSort> = mapOf("@u0" to SmtSort.Uninterpreted("U"))
        }
        val replies = sessionReplies("""
            (set-option :produce-models true)
            (declare-sort U 0)
            (check-sat)
            (get-value ((! (= @u0 @u0) :named same_u0)))
            (get-value (same_u0))
            (assert (= @u0 @u0))
        """.trimIndent()) { SmtSessionResult("sat", model) }

        assertEquals("sat", replies[0])
        assertEquals("(((! (= @u0 @u0) :named same_u0) true))", replies[1])
        assertEquals("((same_u0 true))", replies[2])
        assertTrue(replies[3].startsWith("(error "))
    }

    @Test
    fun `popping a scope should release datatype sort and operator names for redeclaration`() {
        val replies = sessionReplies("""
            (push 1)
            (declare-datatype Color ((red) (green)))
            (declare-const c Color)
            (assert ((_ is red) c))
            (check-sat)
            (pop 1)
            (declare-datatype Color ((red) (blue)))
            (declare-const c Color)
            (assert (match c ((red true) (blue false))))
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(listOf("sat", "sat"), replies)
    }

    @Test
    fun `failed datatype declaration should not retain sort or operator names`() {
        val replies = sessionReplies("""
            (declare-datatypes ((Loop 0)) (((loop (next Loop)))))
            (declare-datatype Loop ((base)))
            (declare-const x Loop)
            (assert (= x base))
            (check-sat)
        """.trimIndent()) { SmtSessionResult("sat") }

        assertEquals(2, replies.size)
        assertTrue(replies[0].startsWith("(error "))
        assertEquals("sat", replies[1])
    }

    @Test
    fun `large get value batches over many declarations should stay within a linear work budget`() {
        val count = 200
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 60_000L }, WorkMeter { work += it })
        val replies = ArrayList<String>()
        val sourceCommands = buildList {
            for (i in 0 until count) {
                add(SExpr.SList(listOf(SExpr.Atom("declare-const"), SExpr.Atom("x$i"), SExpr.Atom("Int"))))
            }
        }
        val entries = List(count) { i ->
            SmtSourceDeclaration("x$i", emptyList(), SmtSort.Int) to SmtValue.Integer(i.toString())
        }
        val unread = object : SmtModelValues {
            override fun checkpoint(units: Long) = Unit
            override fun boolean(name: String): Boolean = error(name)
            override fun integer(name: String): String = error(name)
            override fun real(name: String): String = error(name)
            override fun value(name: String): SmtValue = error(name)
        }
        val session = SmtLibSession.forSnapshots({
            SmtSessionResult("sat", SmtFixedModel(sourceCommands, SmtSourceModel(entries), unread, control))
        }, replies::add, control)
        val script = buildString {
            appendLine("(set-option :produce-models true)")
            for (i in 0 until count) appendLine("(declare-const x$i Int)")
            appendLine("(check-sat)")
            append("(get-value (")
            for (i in 0 until count) append(" x$i")
            appendLine("))")
            for (i in 0 until 50) appendLine("(get-value (x$i))")
        }

        session.execute(SExprReader(script))

        assertEquals(52, replies.size)
        assertEquals("sat", replies[0])
        assertTrue(replies[1].startsWith("((x0 0) (x1 1)"))
        assertEquals("((x49 49))", replies.last())
        assertTrue(work < 60_000L)
    }

    @Test
    fun `model abstract values and query definitions should invalidate when the model changes`() {
        val sort = SmtSort.Uninterpreted("U")
        var checkIndex = 0
        val replies = sessionReplies("""
            (set-option :produce-models true)
            (declare-sort U 0)
            (declare-const a U)
            (push 1)
            (check-sat)
            (get-value ((! (= @u0 a) :named same_u0)))
            (get-value (same_u0))
            (pop 1)
            (check-sat)
            (get-value (@u0))
            (get-value (same_u0))
            (get-value (@u1))
            (assert (= a a))
            (check-sat)
            (get-value (@u1))
            (get-value (@u2))
        """.trimIndent()) {
            val id = "@u${checkIndex++}"
            SmtSessionResult(
                "sat",
                object : SmtSessionModel {
                    override fun render(): String = "()"
                    override fun evaluate(term: SExpr): String = id
                    override fun abstractValues(): Map<String, SmtSort> = mapOf(id to sort)
                },
            )
        }

        assertEquals("sat", replies[0])
        assertEquals("(((! (= @u0 a) :named same_u0) @u0))", replies[1])
        assertEquals("((same_u0 @u0))", replies[2])
        assertEquals("sat", replies[3])
        assertTrue(replies[4].startsWith("(error "))
        assertTrue(replies[5].startsWith("(error "))
        assertEquals("((@u1 @u1))", replies[6])
        assertEquals("sat", replies[7])
        assertTrue(replies[8].startsWith("(error "))
        assertEquals("((@u2 @u2))", replies[9])
    }
}
