package com.eignex.klause.cli.output

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.SemanticRational
import com.eignex.util.numbers.BIG_ONE

@InternalKlauseApi
fun OutputProtocol.sourceQualified(
    semantics: EffectiveSourceSemantics?,
    comment: String,
    emit: (String) -> Unit = ::println,
): OutputProtocol {
    if (semantics == null || !semantics.hasOverrides) return this
    return object : OutputProtocol by this@sourceQualified {
        override fun begin(optimize: Boolean, maximize: Boolean) {
            emit("$comment klause-source-semantics: ${sourcePolicyText(sourcePolicyFields(semantics))}")
            this@sourceQualified.begin(optimize, maximize)
        }

        override fun unwrap(): OutputProtocol = this@sourceQualified.unwrap()
    }
}

@InternalKlauseApi
fun sourcePolicyText(fields: List<Pair<String, String>>): String =
    fields.joinToString(" ") { (key, value) -> "$key=$value" }

@InternalKlauseApi
fun sourcePolicyFields(semantics: EffectiveSourceSemantics): List<Pair<String, String>> = buildList {
    val source = semantics.effective
    add("format" to source.format.name)
    add("numeric" to source.numericAuthority.name)
    add("overrides" to "true")
    when (val floats = source.floats) {
        null -> Unit
        FloatSemantics.Continuous -> add("floats" to "continuous")
    }
    source.undeclaredIntegers?.let {
        add("unbounded-int-lo" to (it.lower?.toString() ?: "open"))
        add("unbounded-int-hi" to (it.upper?.toString() ?: "open"))
    }
    source.undeclaredReals?.let {
        add("unbounded-real-lo" to it.lower.policyText())
        add("unbounded-real-hi" to it.upper.policyText())
    }
    source.feasibilityTolerance?.let {
        add("absolute-tolerance" to it.absolute.policyText())
        add("relative-tolerance" to it.relative.policyText())
    }
    source.optimalityTolerance?.let {
        add("absolute-optimality-tolerance" to it.absolute.policyText())
        add("relative-optimality-tolerance" to it.relative.policyText())
    }
    source.pinAbsentOptionalValues?.let { add("pin-absent-optional-values" to it.toString()) }
    source.magnitudes?.let {
        add("infinite-bound" to it.infiniteBound.policyText())
        add("small-coefficient" to it.smallCoefficient.policyText())
        add("large-coefficient" to (it.largeCoefficient?.policyText() ?: "none"))
    }
}

private fun SemanticRational?.policyText(): String = when {
    this == null -> "open"
    denominator == BIG_ONE -> numerator.toString()
    else -> "$numerator/$denominator"
}
