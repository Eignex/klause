package com.eignex.klause.solver.theory
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.util.numbers.BigFraction

// Installs a witness only when its value lies strictly below the standing incumbent's. Scored exactly: open
// columns are unbounded, and a rounded value would order two incumbents by one neither attains.
//
// The producer is trusted: a round decides the model plus the row demanding the objective beat the incumbent, so
// a `Sat` verdict already certifies the witness against that bound. The exchange weighs each witness against the
// best so far and versions it, so the bound the next round refutes is a value some assignment attains.
internal fun minimizingWitnessExchange(): IncumbentExchange<OpenTheoryAssignment, BigFraction> =
    IncumbentExchange(improves = { candidate, standing -> candidate < standing })
