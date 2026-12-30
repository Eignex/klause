package com.eignex.klause.formats.smtlib

import com.eignex.klause.theory.smt.SmtTerm
import com.eignex.klause.theory.smt.SmtTermSession

// The condition under which a branch is reached that [condition] selects where [outer] holds, or null when it always
// is. Only an unselected branch leaves its terms without a value, so this is what guards the domain of a function.
internal fun smtBranchGuard(session: SmtTermSession, outer: SmtTerm?, condition: SmtTerm): SmtTerm? {
    val reached = if (outer == null) condition else session.and(listOf(outer, condition))
    val literal = session.resolveRootLiteral(session.boolLiteralOf(reached))
    return if (literal == session.trueLiteral) null else session.boolTermOf(literal)
}
