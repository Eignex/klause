package com.eignex.klause.formats.smtlib

import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal enum class SmtTypedDatatypeKind { CONSTRUCTOR, SELECTOR, TESTER }

internal data class SmtTypedDatatypeOperator(val name: String, val kind: SmtTypedDatatypeKind)

internal data class SmtTypedTerm(val operator: String, val arguments: List<Int>, val sort: SmtSort,
    val datatype: SmtTypedDatatypeOperator? = null)

internal data class SmtTypedDefinition(val parameters: List<Int>, val body: Int)

internal data class SmtTypedSymbol(
    val identity: Int,
    val declaration: SmtSourceDeclaration,
    val definition: SmtTypedDefinition? = null,
)

internal class SmtTypedSource(
    val commands: List<SExpr>,
    val declarations: List<SmtSourceDeclaration>,
    val terms: List<SmtTypedTerm>,
    val assertions: List<Int>,
    val sortParameters: Set<String> = emptySet(),
    val symbols: List<SmtTypedSymbol> = emptyList(),
    val obligations: List<Pair<String, Int>> = emptyList(),
    val datatypes: SmtDatatypes? = null,
    val hasPartialLog: Boolean = false,
    val hasRealFunction: Boolean = false,
    val hasBitVector: Boolean = false,
)

internal data class SmtReduction(
    val commands: List<SExpr>,
    val declarations: List<SmtSourceDeclaration>,
    val bindings: List<SmtSourceBinding>,
    val privateBindings: Map<String, SmtReconstruction> = emptyMap(),
    val original: SmtTypedSource? = null,
    val checks: List<SmtSourceCheck> = emptyList(),
    val polymorphicModel: SmtPolymorphicModel? = null,
) {
    val sourceBindings: List<SmtSourceBinding> get() = polymorphicModel?.bindings(bindings) ?: bindings
    val originalSource: SmtSourceSnapshot? get() = original?.let { SmtSourceSnapshot(it, polymorphicModel) }
}

// The reduction with its words read back from the Boolean columns [bitNames] lists for each constant, the least
// significant bit first.
internal fun SmtReduction.withWordRecipes(bitNames: Map<String, List<String>>): SmtReduction =
    withRecipes(bitNames.entries.associate { (name, bits) -> smtSymbol(name) to SmtReconstruction.Bits(bits) })

// The reduction with other recipes for the symbols that [recipes] names.
internal fun SmtReduction.withRecipes(recipes: Map<String, SmtReconstruction>): SmtReduction = copy(
    bindings = bindings.map { binding ->
        val recipe = recipes[smtSymbol(binding.key)]
        if (recipe == null) binding else binding.copy(reconstruction = recipe)
    },
    privateBindings = privateBindings + recipes,
)

internal fun captureSmtSource(commands: List<SExpr>, cancellation: ExecutionControl): SmtReduction {
    val retainTerms = commands.any { it.headText == "declare-sort-parameter" }
    val scope = SmtLibScope(cancellation, retainTerms = retainTerms, retainDeclarations = true)
    val normalized = normalizeSmtSourceCommands(commands, scope, cancellation)
    val declarations = scope.declarations
    val original = SmtTypedSource(
        commands.toList(),
        declarations,
        scope.terms,
        scope.assertions,
        scope.sortParameters,
        scope.symbols,
        scope.obligations,
        scope.datatypes.takeIf { it.names.isNotEmpty() }?.snapshot(ExecutionControl.Never),
        hasPartialLog = scope.hasPartialLog,
        hasRealFunction = scope.hasRealFunction,
        hasBitVector = scope.hasBitVector,
    )
    val bindings = declarations.map {
        cancellation.polynomialSourceCheckpoint(1)
        SmtSourceBinding(it, SmtReconstruction.Scalar(it.name, it.result))
    }
    return SmtReduction(normalized.map { canonicalSmtCore(it, cancellation) },
        declarations, bindings, original = original)
}
