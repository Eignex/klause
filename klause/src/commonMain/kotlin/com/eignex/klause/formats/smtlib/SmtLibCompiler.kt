package com.eignex.klause.formats.smtlib

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lowering.CnfLowering
import com.eignex.klause.lowering.IntComb
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl

internal fun smtUnsupported(msg: String): Nothing = throw UnsupportedSmtException(msg)

internal object Compiler {
    // Compilation steps are `Compiler.Builder` extensions in the sibling `SmtLib*.kt` files.
    internal class Builder(
        val unboundedIntLo: Long,
        val unboundedIntHi: Long,
        internal val settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        internal val conditionalEqualities: SmtLibConditionalEquality = SmtLibConditionalEquality(),
        internal val sourceCancellation: ExecutionControl = ExecutionControl.Never,
        internal val boundCancellation: ExecutionControl = sourceCancellation,
        internal val semantics: EffectiveSourceSemantics = resolveSmtLibSemantics(unboundedIntLo, unboundedIntHi),
        internal val semanticDeclarations: Set<String>? = null,
    ) :
        CnfLowering {
        internal val boolNames = HashMap<String, Int>()
        internal val intNames = HashMap<String, Int>()
        internal val realNames = HashMap<String, Int>()
        internal var nextBool = 0
        internal var nextInt = 0
        internal var nextReal = 0
        internal var inferringBounds = false
        internal var declaredLogic: String? = null

        internal val isPureRealLogic: Boolean
            get() = declaredLogic?.let {
                it.endsWith("LRA") || it.endsWith("RDL") || it.endsWith("NRA")
            } == true

        internal val intDomains = ArrayList<PresolveDomain>()
        internal val divModTerms = HashMap<SmtDivModKey, Pair<IntComb, IntComb>>()
        internal val differenceEqualities = HashMap<DifferenceEqualityKey, Int>()
        internal val realPredicates = SmtRealPredicates(sourceCancellation)

        internal val iteChains = IteChainTable()

        override val factors = ArrayList<Factor>()
        internal val asserts = ArrayList<SExpr>()
        internal var objectiveSpec: Pair<SExpr, Boolean>? = null // (term, negate)
        override var trueLitCache: Int = -1
        internal var trueAssertionEmitted = false

        // A call is inlined by binding the parameters to the arguments like a `let`.
        internal val macros = HashMap<String, Macro>()
        internal val nullaryMacroCache = HashMap<String, Res>()

        internal class Binding(val isBool: Boolean, val isReal: Boolean = false) {
            var lin: IntComb? = null
            var lit: Int? = null
            var real: RealComb? = null

            // Delay reification so asserted bindings can retain hard source relations
            // without an auxiliary Boolean definition.
            var srcBool: SExpr? = null
            var sourceScope: BindingSnapshot? = null
        }

        // Heap-allocated `let` scoping, so a deeply nested formula never recurses through the call stack.
        internal class ScopedBinding(val depth: Int, val binding: Binding)

        // Deferred Boolean values exclude their simultaneous peers and later caller-local shadows.
        internal class BindingSnapshot(val scope: BindingScope, val depth: Int)
        internal class BindingScope(val parent: BindingSnapshot? = null) {
            val bindingStacks = HashMap<String, ArrayDeque<ScopedBinding>>()
            val scopeNames = ArrayDeque<List<String>>()

            fun snapshot(): BindingSnapshot = BindingSnapshot(this, scopeNames.size)

            fun lookup(name: String): Binding? {
                var current: BindingScope? = this
                var depth = scopeNames.size
                while (current != null) {
                    val stack = current.bindingStacks[name]
                    if (stack != null) {
                        if (stack.last().depth <= depth) return stack.last().binding
                        var lower = 0
                        var upper = stack.lastIndex
                        while (lower <= upper) {
                            val middle = lower + (upper - lower) / 2
                            if (stack[middle].depth <= depth) lower = middle + 1 else upper = middle - 1
                        }
                        if (upper >= 0) return stack[upper].binding
                    }
                    val inherited = current.parent
                    current = inherited?.scope
                    depth = inherited?.depth ?: 0
                }
                return null
            }
        }
        internal var bindingScope = BindingScope()
        internal fun lookup(name: String): Binding? = bindingScope.lookup(name)

        internal fun boolLit(b: Binding): Int {
            b.lit?.let { return it }
            val src = b.srcBool ?: throw UnsupportedSmtException("Bool binding has no value")
            val caller = bindingScope
            bindingScope = BindingScope(checkNotNull(b.sourceScope))
            return try {
                compileBool(src).also {
                    b.lit = it
                    b.srcBool = null
                    b.sourceScope = null
                }
            } finally {
                bindingScope = caller
            }
        }

        // `let` bindings are parallel: their values do not see each other.
        internal fun pushLetScope(bindingList: SExpr) {
            val list = bindingList as? SExpr.SList ?: throw UnsupportedSmtException("malformed let bindings")
            val sourceScope = bindingScope.snapshot()
            pushScopeBindings(
                list.items.map { pair ->
                    val p = pair as? SExpr.SList ?: throw UnsupportedSmtException("malformed let binding")
                    val name = p.atomAt(0, "let binding name")
                    val expr = p.argAt(1, "let binding value")
                    val isBool = isBoolExpr(expr)
                    val b = Binding(isBool = isBool, isReal = !isBool && isRealExpr(expr))
                    when {
                        b.isBool -> {
                            b.srcBool = expr
                            b.sourceScope = sourceScope
                        }
                        b.isReal -> b.real = realTerm(expr)
                        else -> b.lin = linearTerm(expr)
                    }
                    name to b
                },
            )
        }

        internal fun pushScopeBindings(bound: List<Pair<String, Binding>>) {
            val names = ArrayList<String>(bound.size)
            val depth = bindingScope.scopeNames.size + 1
            for ((name, b) in bound) {
                // A named value can be referenced any number of times, so an `ite` chain it holds is finished.
                (b.lin as? IntComb.Narrow)?.lin?.asSimpleVar()?.let { closeIteChain(it) }
                bindingScope.bindingStacks.getOrPut(name) { ArrayDeque() }.addLast(ScopedBinding(depth, b))
                names.add(name)
            }
            bindingScope.scopeNames.addLast(names)
        }

        internal fun popLetScope() {
            for (name in bindingScope.scopeNames.removeLast()) {
                val stack = bindingScope.bindingStacks.getValue(name)
                stack.removeLast()
                if (stack.isEmpty()) bindingScope.bindingStacks.remove(name)
            }
        }

        internal inline fun <T> withScopedBindings(block: () -> T): T {
            val savedScope = bindingScope
            val savedDepth = savedScope.scopeNames.size
            return try {
                block()
            } finally {
                bindingScope = savedScope
                while (bindingScope.scopeNames.size > savedDepth) popLetScope()
            }
        }

        override fun newBool(): Int {
            if (inferringBounds) smtUnsupported("speculative bound inference cannot allocate Boolean variables")
            return nextBool++
        }

        internal fun newInt(): Int {
            val bounds = requireNotNull(semantics.effective.undeclaredIntegers)
            return newInt(bounds.lower, bounds.upper)
        }

        internal fun newInt(lo: Long?, hi: Long?): Int {
            if (inferringBounds) smtUnsupported("speculative bound inference cannot allocate integer variables")
            intDomains.add(openOrFinite(lo, hi))
            return nextInt++
        }

        internal fun SExpr.SList.atomAt(i: Int, what: String): String =
            (items.getOrNull(i) as? SExpr.Atom)?.text ?: throw UnsupportedSmtException("malformed $what")

        internal fun SExpr.SList.argAt(i: Int, what: String): SExpr =
            items.getOrNull(i) ?: throw UnsupportedSmtException("malformed $what")

        fun command(e: SExpr) = accept(scalarCommand(e))

        fun accept(command: SmtScalarCommand) {
            when (command) {
                is SmtScalarCommand.Declaration -> {
                    val name = factorSourceSymbol(command.spelling)
                    requireFreshName(name)
                    when (command.sort) {
                        Sort.INT -> intNames[name] = if (hasDeclarationSemantics(name)) newInt() else newInt(null, null)
                        Sort.BOOL -> boolNames[name] = newBool()
                        Sort.REAL -> realNames[name] = nextReal++
                    }
                }
                is SmtScalarCommand.Definition -> {
                    val name = factorSourceSymbol(command.spelling)
                    requireFreshName(name)
                    macros[name] = Macro(
                        command.parameters.map(::factorSourceSymbol), command.sorts,
                        command.body.factorSourceSymbols(sourceCancellation),
                        isBool = command.result == Sort.BOOL, isReal = command.result == Sort.REAL,
                    )
                }
                is SmtScalarCommand.Assertion -> asserts.add(command.term.factorSourceSymbols(sourceCancellation))
                is SmtScalarCommand.Objective ->
                    objectiveSpec = command.term.factorSourceSymbols(sourceCancellation) to command.maximize
                is SmtScalarCommand.Control -> when (command.head) {
                    "check-sat-assuming" -> smtUnsupported("check-sat-assuming requires formula admission")
                    "set-logic" -> declaredLogic = (command.syntax.items.getOrNull(1) as? SExpr.Atom)?.text
                }
            }
        }

        internal fun hasDeclarationSemantics(name: String): Boolean =
            semanticDeclarations == null || polynomialSymbol(name) in semanticDeclarations

        private fun requireFreshName(name: String) {
            if (name in boolNames || name in intNames || name in realNames || name in macros) {
                throw UnsupportedSmtException("duplicate declaration of '$name'")
            }
        }

        fun build(): SmtLibProblem = build(includeObjective = true)

        internal fun buildSource(): SmtLibProblem = build(includeObjective = false)

        private fun build(includeObjective: Boolean): SmtLibProblem {
            inferBounds()
            retainDeclarationBounds()
            for (a in asserts) {
                sourceCancellation.polynomialSourceCheckpoint(1)
                assert(a)
            }
            lowerOpenIteChains()
            val compiledObjective = if (includeObjective) objectiveSpec?.let { (t, _) ->
                if (isRealExpr(t)) realObjective(t, false) else linearObjective(t, false)
            } else null
            lowerOpenIteChains() // an objective term can open chains of its own
            conditionalEqualities.expandPending(this)
            val removed = conditionalEqualities.retainNeededDefinitions(
                factors, intNames.values, boolNames.values, compiledObjective, sourceCancellation,
            )
            val objective = compactConditionalColumns(removed, compiledObjective)
            val model = Problem(
                settings = settings,
                semantics = semantics,
                numBoolVars = nextBool,
                intBounds = modelIntBounds(),
                factors = factors.toTypedArray(),
                numRealVars = nextReal,
                realLower = DoubleArray(nextReal) { Double.NEGATIVE_INFINITY },
                realUpper = DoubleArray(nextReal) { Double.POSITIVE_INFINITY },
            )
            return SmtLibProblem(
                model,
                objective = objective,
                intVarNames = LinkedHashMap(intNames),
                boolVarNames = LinkedHashMap(boolNames),
                realVarNames = LinkedHashMap(realNames),
                sense = if (objectiveSpec?.second == true) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE,
            )
        }

        private fun compactConditionalColumns(
            removed: SmtLibConditionalEquality.UnusedColumns,
            objective: LinearObjectiveSpec?,
        ): LinearObjectiveSpec? {
            if (removed.ints.isEmpty() && removed.bools.isEmpty()) return objective
            val mapping = IntArray(nextInt) { -1 }
            val retained = ArrayList<PresolveDomain>()
            for (variable in mapping.indices) {
                sourceCancellation.polynomialSourceCheckpoint(1)
                if (variable !in removed.ints) {
                    mapping[variable] = retained.size
                    retained.add(intDomains[variable])
                }
            }
            var retainedBooleans = 0
            val boolMapping = IntArray(nextBool) { variable ->
                sourceCancellation.polynomialSourceCheckpoint(1)
                if (variable in removed.bools) -1 else retainedBooleans++
            }
            val remap = VarRemap(boolMapping, mapping)
            for (index in factors.indices) {
                sourceCancellation.polynomialSourceCheckpoint(1)
                val factor = factors[index]
                if (factor.variables.ints.isNotEmpty() || factor.variables.boolVars.isNotEmpty()) {
                    check(factor.variables.ints.all { mapping[it] >= 0 })
                    check(factor.variables.boolVars.all { boolMapping[it] >= 0 })
                    factors[index] = factor.remap(remap)
                }
            }
            for (entry in intNames.entries) entry.setValue(mapping[entry.value])
            for (entry in boolNames.entries) entry.setValue(boolMapping[entry.value])
            intDomains.clear()
            intDomains.addAll(retained)
            nextInt = retained.size
            nextBool = retainedBooleans
            return objective?.copy(
                intCoefficients = compactCoefficients(objective.intCoefficientValues, mapping, nextInt),
                boolWeights = compactCoefficients(objective.boolWeightValues, boolMapping, nextBool),
            )
        }

        private fun compactCoefficients(coefficients: LongArray, mapping: IntArray, size: Int): LongArray {
            if (coefficients.isEmpty()) return coefficients
            val compacted = LongArray(size)
            for (variable in coefficients.indices) {
                val target = mapping[variable]
                if (target >= 0) compacted[target] = coefficients[variable]
            }
            return compacted
        }
    }

    // `isReal` lets the syntactic real classifier see through a macro reference, so a relation using a
    // `Real`-returning macro inlines its body in a real context.
    internal class Macro(
        val params: List<String>,
        val parameterSorts: List<Sort>,
        val body: SExpr,
        val isBool: Boolean,
        val isReal: Boolean,
    )
}
