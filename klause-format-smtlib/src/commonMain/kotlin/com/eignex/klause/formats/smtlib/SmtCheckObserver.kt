package com.eignex.klause.formats.smtlib

/** Follows the checks of a session, whichever solver answers them. */
interface SmtCheckObserver {
    /** A check command begins. It ends without [answered] when the command is an error. */
    fun started() {}

    /** Complete the [result] of a check. Its answer is printed next, including one for an interrupted script. */
    fun answered(result: SmtSessionResult): SmtSessionResult = result

    /** Leaves every result as it is. */
    companion object None : SmtCheckObserver
}
