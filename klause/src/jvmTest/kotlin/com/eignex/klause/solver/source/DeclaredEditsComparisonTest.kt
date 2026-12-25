@file:Suppress("MaxLineLength", "MaximumLineLength", "MultilineLoop")

package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.RegressionVariableSelector
import com.eignex.klause.backtrack.selector.VariableSelector
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.Kind
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

// Throwaway: the hand-written function, verbatim, against the declared edits.
class DeclaredEditsComparisonTest {
    private val options = ExecutionOption.entries.filter { ExecutionOptionScope.BACKTRACK in it.scopes }
    private val selectors = ExecutionOptionScope.BACKTRACK_SELECTORS.keys
    private val plain = BacktrackParams(randomSeed = 17L)
    private val bases = listOf(plain) + Kind.entries.flatMap { kind ->
        BacktrackCatalog.factories(kind).map { it().build(23L, null) }
    }

    // Numbers differ between options, so an option that reaches another's field cannot compare equal.
    private fun values(option: ExecutionOption<*>): List<String> = when (option.valueType) {
        "true|false" -> listOf("true", "false")
        "integer", "positive integer" -> listOf("${1000 + options.indexOf(option)}")
        else -> option.valueType.split("|")
    }

    private fun parsed(vararg pairs: String) = ExecutionOptions.parse(pairs.toList())

    @Suppress("UNCHECKED_CAST")
    private fun typed(option: ExecutionOption<*>, raw: String): ExecutionSetting<Any?> =
        (option as ExecutionOption<Any?>)(option.decode(EngineParams(option.id, raw)))

    private fun linUcbSeed(selector: VariableSelector): Any? {
        if (selector !is RegressionVariableSelector) return null
        val factory = RegressionVariableSelector::class.java.getDeclaredField("newBandit")
            .apply { isAccessible = true }.get(selector)
        val captured = factory.javaClass.declaredFields.filter { it.type == Long::class.javaPrimitiveType }
        return captured.map { it.apply { isAccessible = true }.get(factory) }.also { assertEquals(1, it.size) }
    }

    private fun assertSameParams(base: BacktrackParams, old: BacktrackParams, new: BacktrackParams, label: String) {
        assertEquals(old.copy(variableSelector = base.variableSelector, valueSelector = base.valueSelector),
            new.copy(variableSelector = base.variableSelector, valueSelector = base.valueSelector), label)
        assertEquals(old.variableSelector::class, new.variableSelector::class, label)
        assertEquals(old.valueSelector::class, new.valueSelector::class, label)
        assertEquals(old.variableSelector === base.variableSelector, new.variableSelector === base.variableSelector)
        assertEquals(old.valueSelector === base.valueSelector, new.valueSelector === base.valueSelector)
        assertEquals(linUcbSeed(old.variableSelector), linUcbSeed(new.variableSelector), label)
    }

    private fun assertAgree(settings: ExecutionOptions, label: String, on: List<BacktrackParams> = bases): Boolean {
        val old = assertNotNull(legacyBacktrackOverride(settings.reader(), true), label)
        val new = assertNotNull(backtrackOverride(settings.reader(), true), label)
        var changed = false
        for (base in on) {
            val expected = old(base)
            assertSameParams(base, expected, new(base), label)
            changed = changed || expected != base
        }
        return changed
    }

    @Test
    fun `each option alone`() {
        assertEquals(53, options.size)
        for (option in options) {
            val changed = values(option).map { raw ->
                val label = "${option.id}=$raw"
                val typedChange = assertAgree(ExecutionOptions(typed(option, raw)), label)
                assertAgree(parsed(label), label) or typedChange
            }
            assertTrue(changed.any { it }, option.id)
        }
    }

    @Test
    fun `every pair and all together`() {
        val chosen = options.map { option ->
            "${option.id}=" + values(option).first { raw ->
                legacyBacktrackOverride(parsed("${option.id}=$raw").reader(), true)!!(plain) != plain
            }
        }
        for (i in chosen.indices) for (j in 0 until i) {
            assertAgree(parsed(chosen[i], chosen[j]), "${chosen[i]} ${chosen[j]}", listOf(plain))
        }
        assertAgree(parsed(*chosen.toTypedArray()), "all")
        assertAgree(parsed(*chosen.reversed().toTypedArray()), "all reversed")
    }

    @Test
    fun `selectors keep the edited seed and are fresh`() {
        val edit = assertNotNull(backtrackOverride(parsed("var-selector=linucb").reader(), true))
        assertEquals(listOf(17L), linUcbSeed(edit(plain).variableSelector))
        assertEquals(listOf(23L), linUcbSeed(edit(bases.last()).variableSelector))
        assertTrue(edit(plain).variableSelector !== edit(plain).variableSelector)
    }

    @Test
    fun `nothing set stays null`() {
        for (pairs in listOf(emptyList(), listOf("seed=3"), listOf("lambda=2.0", "arms=3", "unknown=1"))) {
            assertNull(legacyBacktrackOverride(ExecutionOptions.parse(pairs).reader(), true))
            assertNull(backtrackOverride(ExecutionOptions.parse(pairs).reader(), true))
        }
        for (id in selectors) {
            val pair = "$id=" + if (id.startsWith("var")) "chb" else "max"
            assertNull(legacyBacktrackOverride(parsed(pair).reader(), false))
            assertNull(backtrackOverride(parsed(pair).reader(), false))
        }
    }

    private fun outcome(
        settings: ExecutionOptions,
        allowSelectors: Boolean,
        override: (ExecutionOptionReader, Boolean) -> ((BacktrackParams) -> BacktrackParams)?,
    ): String = try {
        val reader = settings.reader()
        val edited = override(reader, allowSelectors)?.invoke(plain)
        val accepted = BACKTRACK_OVERRIDE_KEYS - if (allowSelectors) emptySet() else selectors
        reader.finish("fixed", accepted.joinToString())
        "ok ${edited?.copy(variableSelector = plain.variableSelector, valueSelector = plain.valueSelector)}"
    } catch (failure: Exception) {
        "${failure::class.simpleName}: ${failure.message}"
    }

    private fun differs(settings: ExecutionOptions, allow: Boolean) =
        outcome(settings, allow, ::legacyBacktrackOverride) != outcome(settings, allow, ::backtrackOverride)

    @Test
    fun `bad values report the same failure apart from the root probe work order`() {
        val single = options.flatMap { option -> listOf("bad", "-1", "0").map { "${option.id}=$it" } }
        for (pair in single + "unknown=1") for (allow in listOf(true, false)) {
            assertEquals(outcome(parsed(pair), allow, ::legacyBacktrackOverride),
                outcome(parsed(pair), allow, ::backtrackOverride), pair)
        }
        for (option in options.filter { it.valueType.endsWith("integer") }) for (raw in listOf(-1, 0)) {
            @Suppress("UNCHECKED_CAST")
            val setting = if (option.decodesInt()) (option as ExecutionOption<Int>)(raw)
            else (option as ExecutionOption<Long>)(raw.toLong())
            assertEquals(false, differs(ExecutionOptions(setting), true), option.id)
        }
        val reordered = linkedSetOf<Set<String>>()
        for (i in single.indices) for (j in 0 until i) for (allow in listOf(true, false)) {
            if (differs(parsed(single[i], single[j]), allow)) {
                reordered += setOf(single[i].substringBefore('='), single[j].substringBefore('='))
            }
        }
        assertEquals(setOf("implications", "binary-gate", "general-gate")
            .mapTo(mutableSetOf()) { setOf("root-probe-work", "root-probe-$it") }, reordered.toSet())
    }

    private fun ExecutionOption<*>.decodesInt() = decode(EngineParams(id, "1")) is Int

    @Test
    fun `selectors are refused unread when an annotation selects the heuristic`() {
        for (pairs in listOf(listOf("var-selector=bad"), listOf("val-selector=max", "luby=5"),
            listOf("var-selector=vsids", "val-selector=bad", "lp-branching=false"))) {
            val settings = ExecutionOptions.parse(pairs)
            assertEquals(outcome(settings, false, ::legacyBacktrackOverride),
                outcome(settings, false, ::backtrackOverride))
            assertTrue("valid keys" in outcome(settings, false, ::backtrackOverride))
        }
        assertSame(plain.variableSelector, assertNotNull(
            backtrackOverride(parsed("luby=5").reader(), false))(plain).variableSelector)
    }
}

// Reads the overrides once into an edit applied to each arm of a pool; arms keep their own seed and diversity.
// Selectors are rebuilt per worker, so parallel arms never share mutable heuristic state. `allowSelectors` is false
// only while a source annotation selects the heuristic. Null when no override key is present.
private fun legacyBacktrackOverride(p: ExecutionOptionReader, allowSelectors: Boolean): ((BacktrackParams) -> BacktrackParams)? {
    val maxDecisions = p[ExecutionOption.maxDecisions]
    val luby = p[ExecutionOption.luby]
    val adaptiveRestart = p[ExecutionOption.adaptiveRestart]
    val emaRestart = p[ExecutionOption.emaRestart]
    val phaseSaving = p[ExecutionOption.phaseSaving]
    val targetPhasing = p[ExecutionOption.targetPhasing]
    val solutionPhasing = p[ExecutionOption.solutionPhasing]
    val rephaseInterval = p[ExecutionOption.rephaseInterval]
    val maxLearned = p[ExecutionOption.maxLearned]
    val learnedMemoryWork = p[ExecutionOption.learnedMemoryWork]
    val learnedMemoryScratchBytes = p[ExecutionOption.learnedMemoryScratchBytes]
    val lbdGlue = p[ExecutionOption.lbdGlue]
    val tieredDb = p[ExecutionOption.tieredDb]
    val midLbd = p[ExecutionOption.midLbd]
    val vivification = p[ExecutionOption.vivification]
    val vivifyBatch = p[ExecutionOption.vivifyBatch]
    val subsumption = p[ExecutionOption.subsumption]
    val subsumeBatch = p[ExecutionOption.subsumeBatch]
    val inprocessingCadence = p[ExecutionOption.inprocessingCadence]
    val rootSimplification = p[ExecutionOption.rootSimplification]
    val rootSimplifyBatch = p[ExecutionOption.rootSimplifyBatch]
    val rootProbeBatch = p[ExecutionOption.rootProbeBatch]
    val rootProbeWork = p[ExecutionOption.rootProbeWork]
    val rootProbeImplications = p[ExecutionOption.rootProbeImplications]
    val rootProbeBinaryGate = p[ExecutionOption.rootProbeBinaryGate]
    val rootProbeGeneralGate = p[ExecutionOption.rootProbeGeneralGate]
    val inprocessingWork = p[ExecutionOption.inprocessingWork]
    val inprocessingRootWork = p[ExecutionOption.inprocessingRootWork]
    val inprocessingProbeWork = p[ExecutionOption.inprocessingProbeWork]
    val inprocessingProbeInterval = p[ExecutionOption.inprocessingProbeInterval]
    val inprocessingSubsumeWork = p[ExecutionOption.inprocessingSubsumeWork]
    val inprocessingVivifyWork = p[ExecutionOption.inprocessingVivifyWork]
    val inprocessingInterval = p[ExecutionOption.inprocessingInterval]
    val inprocessingGrowth = p[ExecutionOption.inprocessingGrowth]
    val inprocessingCooldown = p[ExecutionOption.inprocessingCooldown]
    val inprocessingWarmupWork = p[ExecutionOption.inprocessingWarmupWork]
    val lpAutoOff = p[ExecutionOption.lpAutoOffReprobe]
    val lpComponentSplit = p[ExecutionOption.lpComponentSplit]
    val lpComponentReuse = p[ExecutionOption.lpComponentReuse]
    val lpAdaptiveWork = p[ExecutionOption.lpAdaptiveWork]
    val lpBranching = p[ExecutionOption.lpBranching]
    val lpDirectionalAdvice = p[ExecutionOption.lpDirectionalAdvice]
    val lpRootCuts = p[ExecutionOption.lpRootCuts]
    val pbLearning = p[ExecutionOption.pbLearning]
    val integerRowLearning = p[ExecutionOption.integerRowLearning]
    val integerRowAdmission = p[ExecutionOption.integerRowAdmission]
    val integerRowReuse = p[ExecutionOption.integerRowReuse]
    val arithmeticLearningWork = p[ExecutionOption.arithmeticLearningWork]?.also {
        if (it < 0) pipelineConfigError("arithmetic learning allowances must be non-negative")
    }
    val arithmeticLearningAllocationBytes = p[ExecutionOption.arithmeticLearningAllocationBytes]?.also {
        if (it < 0) pipelineConfigError("arithmetic learning allowances must be non-negative")
    }
    val costAwarePropagation = p[ExecutionOption.costAwarePropagation]
    val objectiveGuidedValues = p[ExecutionOption.objectiveGuidedValues]
    val varKind = if (allowSelectors) p[ExecutionOption.variableSelector] else null
    val valKind = if (allowSelectors) p[ExecutionOption.valueSelector] else null
    val scalars = listOf(
        maxDecisions, luby, adaptiveRestart, emaRestart, phaseSaving, targetPhasing,
        solutionPhasing, rephaseInterval, maxLearned, lbdGlue, tieredDb, midLbd, vivification, vivifyBatch,
        learnedMemoryWork, learnedMemoryScratchBytes,
        subsumption, subsumeBatch, inprocessingCadence, rootSimplification, rootSimplifyBatch, rootProbeBatch, rootProbeWork,
        rootProbeImplications, rootProbeBinaryGate, rootProbeGeneralGate,
        inprocessingWork, inprocessingRootWork, inprocessingProbeWork, inprocessingSubsumeWork,
        inprocessingVivifyWork, inprocessingInterval, inprocessingGrowth, inprocessingCooldown,
        inprocessingWarmupWork, inprocessingProbeInterval,
        lpAutoOff, lpComponentSplit, lpComponentReuse,
        lpAdaptiveWork,
        lpBranching, lpRootCuts, pbLearning,
        integerRowLearning, integerRowAdmission, integerRowReuse,
        arithmeticLearningWork, arithmeticLearningAllocationBytes,
        costAwarePropagation,
        objectiveGuidedValues, lpDirectionalAdvice,
    )
    if (scalars.all { it == null } && varKind == null && valKind == null) return null
    return { base ->
        var out = base
        maxDecisions?.let { out = out.copy(maxDecisions = it) }
        luby?.let { out = out.copy(lubyRestartBase = it) }
        adaptiveRestart?.let { out = out.copy(adaptiveRestart = it) }
        emaRestart?.let { out = out.copy(emaRestart = it) }
        phaseSaving?.let { out = out.copy(phaseSaving = it) }
        targetPhasing?.let { out = out.copy(targetPhasing = it) }
        solutionPhasing?.let { out = out.copy(solutionPhasing = it) }
        rephaseInterval?.let { out = out.copy(rephaseInterval = it) }
        maxLearned?.let { out = out.copy(maxLearnedClauses = it) }
        learnedMemoryWork?.let { out = out.copy(learnedMemoryWork = it) }
        learnedMemoryScratchBytes?.let { out = out.copy(learnedMemoryScratchBytes = it) }
        lbdGlue?.let { out = out.copy(lbdGlueThreshold = it) }
        tieredDb?.let { out = out.copy(tieredLearnedDb = it) }
        midLbd?.let { out = out.copy(midLbdThreshold = it) }
        vivification?.let { out = out.copy(vivification = it) }
        vivifyBatch?.let { out = out.copy(vivifyBatch = it) }
        subsumption?.let { out = out.copy(subsumption = it) }
        subsumeBatch?.let { out = out.copy(subsumeBatch = it) }
        inprocessingCadence?.let { out = out.copy(inprocessingCadence = it) }
        rootSimplification?.let { out = out.copy(rootSimplification = it) }
        rootSimplifyBatch?.let { out = out.copy(rootSimplifyBatch = it) }
        rootProbeBatch?.let { out = out.copy(rootProbeBatch = it) }
        rootProbeWork?.let { out = out.copy(rootProbeWork = it) }
        rootProbeImplications?.let { out = out.copy(rootProbeImplications = it) }
        rootProbeBinaryGate?.let { out = out.copy(rootProbeBinaryGate = it) }
        rootProbeGeneralGate?.let { out = out.copy(rootProbeGeneralGate = it) }
        inprocessingWork?.let { out = out.copy(inprocessingWork = it) }
        inprocessingRootWork?.let { out = out.copy(inprocessingRootWork = it) }
        inprocessingProbeWork?.let { out = out.copy(inprocessingProbeWork = it) }
        inprocessingProbeInterval?.let { out = out.copy(inprocessingProbeInterval = it) }
        inprocessingSubsumeWork?.let { out = out.copy(inprocessingSubsumeWork = it) }
        inprocessingVivifyWork?.let { out = out.copy(inprocessingVivifyWork = it) }
        inprocessingInterval?.let { out = out.copy(inprocessingInterval = it) }
        inprocessingGrowth?.let { out = out.copy(inprocessingGrowth = it) }
        inprocessingCooldown?.let { out = out.copy(inprocessingCooldown = it) }
        inprocessingWarmupWork?.let { out = out.copy(inprocessingWarmupWork = it) }
        lpAutoOff?.let { out = out.copy(lpPlan = out.lpPlan.copy(autoOffReprobe = it)) }
        lpComponentSplit?.let { out = out.copy(lpPlan = out.lpPlan.copy(componentSplit = it)) }
        lpComponentReuse?.let { out = out.copy(lpPlan = out.lpPlan.copy(componentReuse = it)) }
        lpAdaptiveWork?.let { out = out.copy(lpPlan = out.lpPlan.copy(boundAdaptiveWork = it)) }
        lpBranching?.let { out = out.copy(lpPlan = out.lpPlan.copy(branching = it)) }
        lpDirectionalAdvice?.let { out = out.copy(lpDirectionalAdvice = it) }
        lpRootCuts?.let { out = out.copy(lpPlan = out.lpPlan.copy(rootCutHarvest = it)) }
        pbLearning?.let { out = out.copy(pbLearning = it) }
        integerRowLearning?.let { out = out.copy(integerRowLearning = it) }
        integerRowAdmission?.let { out = out.copy(integerRowAdmission = it) }
        integerRowReuse?.let { out = out.copy(integerRowReuse = it) }
        arithmeticLearningWork?.let { out = out.copy(arithmeticLearningWork = it) }
        arithmeticLearningAllocationBytes?.let { out = out.copy(arithmeticLearningAllocationBytes = it) }
        costAwarePropagation?.let { out = out.copy(costAwarePropagation = it) }
        objectiveGuidedValues?.let { out = out.copy(objectiveGuidedValues = it) }
        varKind?.let { out = out.copy(variableSelector = it.selector(out.randomSeed)) }
        valKind?.let { out = out.copy(valueSelector = it.selector()) }
        out
    }
}
