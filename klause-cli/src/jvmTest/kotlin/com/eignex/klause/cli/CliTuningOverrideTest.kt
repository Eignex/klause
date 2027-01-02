package com.eignex.klause.cli
import com.eignex.klause.cli.command.CliAction
import com.eignex.klause.cli.command.parseCliCommand
import com.eignex.klause.cli.command.parseSolveOptions
import com.eignex.klause.cli.config.resolveParams
import com.eignex.klause.config.PipelineConfigException
import com.github.ajalt.clikt.core.PrintHelpMessage
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CliTuningOverrideTest {
    @Test
    fun `tune flag should stay hidden from user help and params output`() {
        val help = assertFailsWith<PrintHelpMessage> {
            parseCliCommand(arrayOf("solve", "--help"))
        }
        val helpText = help.context?.command?.getFormattedHelp(help).orEmpty()
        assertFalse("--tune" in helpText, helpText)

        val paramsOutput = (parseCliCommand(arrayOf("params")) as CliAction.Output).text
        assertFalse("--tune" in paramsOutput, paramsOutput)
        assertFalse("polish-max-rounds" in paramsOutput, paramsOutput)
    }

    @Test
    fun `cli should reject invalid tune overrides cleanly`() {
        val source = sourceFile(".cnf", "p cnf 1 1\n1 0\n")

        assertFailsWith<PipelineConfigException> {
            parseSolveOptions(arrayOf("--tune", "bnb.nonexistent=1")).resolveParams()
        }
        refusedCli("--tune", "bnb.nonexistent=1", source.absolutePath)
        refusedCli(
            "--tune", "bnb.polish-max-rounds=3",
            "--tune", "bnb.polish-max-rounds=5",
            source.absolutePath,
        )
    }

    @Test
    fun `cli should accept valid tune overrides across finite and smtlib modes`() {
        val cnf = sourceFile(".cnf", "p cnf 1 1\n1 0\n")
        val cnfOut = acceptedCli("--tune", "bnb.polish-max-rounds=6", cnf.absolutePath)
        assertTrue("s SATISFIABLE" in cnfOut.lines(), cnfOut)

        val smt = sourceFile(".smt2", "(declare-const x Int) (assert (>= x 2)) (check-sat)")
        val smtOut = acceptedCli("--tune", "bnb.polish-max-rounds=6", smt.absolutePath)
        assertTrue("sat" in smtOut.lines(), smtOut)

        refusedCli("--tune", "bnb.polish-required-decrease=0.0", smt.absolutePath)
    }
}
