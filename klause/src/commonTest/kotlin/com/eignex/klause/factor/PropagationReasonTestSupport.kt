package com.eignex.klause.factor

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.reasonOf

// The integer variable, kind and threshold of every atom that the reason recorded as [antecedents] cites, in its order.
internal fun PropagationState.citedAtoms(antecedents: IntArray?): List<Triple<Int, AtomKind, Long>> =
    requireNotNull(reasonOf(antecedents)).map { lit ->
        val atom = Lit.variable(lit) - problem.numBoolVars
        Triple(atoms.intVar[atom], atoms.kind[atom], atoms.threshold[atom])
    }
