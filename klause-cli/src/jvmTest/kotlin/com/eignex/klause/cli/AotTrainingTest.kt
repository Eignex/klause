package com.eignex.klause.cli

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AotTrainingTest {
    @Test
    fun `splitGroups separates argument groups and ignores empty segments`() {
        val groups = AotTraining.splitGroups(arrayOf("::", "a.smt2", "-t", "1000", "::", "::", "b.cnf", "::"))

        assertEquals(listOf(listOf("a.smt2", "-t", "1000"), listOf("b.cnf")), groups)
    }

    @Test
    fun `run suppresses solver stdout and succeeds when every group exits zero`() {
        val seen = mutableListOf<List<String>>()
        var ok = false

        val stdout = captureStdout {
            ok = AotTraining.run(arrayOf("first.smt2", "::", "second.cnf", "-t", "1000")) { args ->
                seen += args.toList()
                println("solver output")
                0
            }
        }

        assertTrue(ok)
        assertEquals("", stdout)
        assertEquals(listOf(listOf("first.smt2"), listOf("second.cnf", "-t", "1000")), seen)
    }

    @Test
    fun `run reports failing groups on stderr and returns false`() {
        var ok = true

        val stderr = captureStderr {
            ok = AotTraining.run(arrayOf("ok.cnf", "::", "bad.smt2", "--exact")) { args ->
                if (args.first() == "bad.smt2") 2 else 0
            }
        }

        assertFalse(ok)
        assertTrue("bad.smt2 --exact" in stderr, stderr)
    }
}
