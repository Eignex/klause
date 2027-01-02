package com.eignex.klause.solver.theory
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.util.numbers.parseBigInt

internal fun SourceMapping.lift(assignment: OpenTheoryAssignment): OpenTheoryAssignment =
    rebuild.lift(assignment, source.numBoolVars, source.numIntVars)

// The open lane's half of the reconstruction: the steps live in the presolve layer, and a witness cannot be
// written through, so the recovered values ride along in a wrapper.
//
// `numBoolVars` and `numIntVars` count the columns before the elimination, and `assignment` is asked for
// every one of them, including the eliminated ones a pass leaves in place and unconstrained.
//
// Integers are materialized only when a step reads or recovers one, so literal-only reconstruction costs no
// parsing.
internal fun SourceRebuilds.lift(
    assignment: OpenTheoryAssignment,
    numBoolVars: Int,
    numIntVars: Int,
): OpenTheoryAssignment {
    if (isEmpty) return assignment
    val bools = BooleanArray(numBoolVars) { assignment.boolValue(it) }
    if (!touchesInts) {
        rebuildInto(bools)
        return OpenTheoryAssignment.Rebuilt(assignment, bools, ints = null)
    }
    val ints = Array(numIntVars) { parseBigInt(assignment.intValue(it)) }
    rebuildInto(bools, ints)
    return OpenTheoryAssignment.Rebuilt(assignment, bools, ints)
}
