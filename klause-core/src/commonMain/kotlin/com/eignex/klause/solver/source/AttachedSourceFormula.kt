package com.eignex.klause.solver.source

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.TranscendentalProblem

@InternalKlauseApi
sealed interface AttachedSourceFormula {
    val source: SourceSemanticsOwner

    @InternalKlauseApi
    class Linear(val problem: LinearSourceProblem, val quadratic: QuadraticSourceProblem? = null) :
        AttachedSourceFormula {
        override val source: SourceSemanticsOwner get() = quadratic ?: problem
    }

    @InternalKlauseApi
    class Polynomial(val problem: PolynomialRealProblem) : AttachedSourceFormula {
        override val source: SourceSemanticsOwner get() = problem
    }

    @InternalKlauseApi
    class IntegerPolynomial(val problem: NonlinearIntegerProblem) : AttachedSourceFormula {
        override val source: SourceSemanticsOwner get() = problem
    }

    @InternalKlauseApi
    class Functions(val problem: TranscendentalProblem) : AttachedSourceFormula {
        override val source: SourceSemanticsOwner get() = problem
    }

    @InternalKlauseApi
    class Session(val session: SourceNativeSession) : AttachedSourceFormula {
        override val source: SourceSemanticsOwner get() = session
    }
}
