@file:Suppress(
    "MaxLineLength",
    "UndocumentedPublicClass",
    "UndocumentedPublicFunction",
    "UndocumentedPublicProperty",
)

package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioTuning
import com.eignex.klause.solver.resources.NodeBudget

// Decodes the text of one `--param key=value`. Malformed text is a usage error, so typos never fall back to defaults.
internal class EngineParams(private val key: String, val value: String) {
    fun long(): Long = value.toLongOrNull() ?: expected("an integer")

    fun int(): Int = value.toIntOrNull() ?: expected("an integer")

    fun bool(): Boolean = when (value.lowercase()) {
        "true", "1", "on", "yes" -> true
        "false", "0", "off", "no" -> false
        else -> expected("a boolean")
    }

    private fun expected(type: String): Nothing =
        pipelineConfigError("engine param `$key` expects $type, got `$value`")
}

// Reads the overrides once into an edit applied to each arm of a pool; arms keep their own seed and diversity. Null
// when no override is present.
internal fun backtrackOverride(p: ExecutionOptionReader): ((BacktrackParams) -> BacktrackParams)? {
    val maxDecisions = p[ExecutionOption.maxDecisions]
    val pbLearning = p[ExecutionOption.pbLearning]
    val integerRowLearning = p[ExecutionOption.integerRowLearning]
    if (maxDecisions == null && pbLearning == null && integerRowLearning == null) return null
    return { base ->
        base.copy(
            maxDecisions = maxDecisions ?: base.maxDecisions,
            pbLearning = pbLearning ?: base.pbLearning,
            integerRowLearning = integerRowLearning ?: base.integerRowLearning,
        )
    }
}

internal fun applyFixedBacktrackParams(
    base: BacktrackParams,
    p: ExecutionOptionReader,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
): BacktrackParams {
    var out = tuning.applyParamEdits(base)
    p[ExecutionOption.seed]?.let { out = out.copy(randomSeed = it) }
    backtrackOverride(p)?.let { out = it(out) }
    p.finish("fixed", (listOf(ExecutionOption.seed.id) + ExecutionOptionScope.BACKTRACK.keys).joinToString())
    return out
}

// Resolved local-search arm pool for the `ls` engine: a fresh recipe per slot. A null `pool` means the
// default curated pool. `dryRunSolver` prints the resolved arms instead of solving.
internal class LsResolution(val pool: List<() -> LocalSearchRecipe>?, val dryRunSolver: Boolean)

// Resolves the `ls` engine's `--param` settings: `arm=` pins one catalog arm, and otherwise the pool is null.
internal fun resolveLocalSearchRecipes(p: ExecutionOptionReader): LsResolution {
    val dryRunSolver = p[ExecutionOption.dryRunSolver] ?: false
    val armLabel = p[ExecutionOption.localSearchArm] ?: return LsResolution(null, dryRunSolver)
    if (armLabel !in LocalSearchCatalog.labels()) {
        pipelineConfigError(
            "ls: arm=`$armLabel` is not a catalog arm (have ${LocalSearchCatalog.labels().joinToString()})",
        )
    }
    return LsResolution(listOf(LocalSearchCatalog.factory(armLabel)), dryRunSolver)
}

// `arms=N` sets the pool size with the `defaultEngine` mix, clamped up to `cores`; `ls=N`/`bt=N` set both the count
// and the mix and exclude `arms`; with neither, `defaultArms` arms of `defaultEngine` run.
internal fun buildPortfolioScenario(
    p: ExecutionOptionReader,
    fallbackSeed: Long?,
    cores: Int,
    kind: Kind,
    defaultEngine: EngineMix,
    defaultArms: Int,
    lpCeiling: LpConfig = LpConfig.AGGRESSIVE,
    lsPool: List<() -> LocalSearchRecipe>? = null,
    btPool: List<() -> BacktrackRecipe>? = null,
    annotationArm: BacktrackParams? = null,
    nodeBudget: NodeBudget? = null,
    btEdit: ((BacktrackParams) -> BacktrackParams)? = null,
    portfolioTuning: PortfolioTuning = PortfolioTuning.DEFAULT,
): PortfolioScenario {
    val seed = p[ExecutionOption.seed] ?: fallbackSeed ?: 1L
    val armsParam = p[ExecutionOption.arms]
    val ls = p[ExecutionOption.localSearchArms]
    val bt = p[ExecutionOption.backtrackArms]
    val diagnosticWorkLimit = p[ExecutionOption.portfolioWork]
    val reproducible = p[ExecutionOption.reproducible] ?: false
    val portfolioProgress = p[ExecutionOption.portfolioProgress] ?: false
    if (diagnosticWorkLimit != null && (diagnosticWorkLimit <= 0L || cores != 1)) {
        pipelineConfigError("portfolio-work requires one core and a positive work limit")
    }
    if (reproducible && cores != 1) {
        pipelineConfigError("reproducible mode requires one core")
    }
    val reportLsResiduals = p[ExecutionOption.lsResiduals] ?: false
    val reportLsPhaseTimes = p[ExecutionOption.lsPhaseTimes] ?: false
    p.finish("portfolio", ExecutionOptionScope.PORTFOLIO.keys.joinToString())
    if (armsParam != null && (ls != null || bt != null)) {
        pipelineConfigError("portfolio: set either `arms=N` or `ls=/bt=`, not both")
    }
    val (engine, arms) = if (ls != null || bt != null) {
        val l = ls ?: 0
        val b = bt ?: 0
        require(l >= 0 && b >= 0 && l + b >= 1) { "portfolio needs ls + bt ≥ 1 (got ls=$l, bt=$b)" }
        val e = when {
            l == 0 -> EngineMix.BACKTRACK
            b == 0 -> EngineMix.LOCAL_SEARCH
            else -> EngineMix.MIXED
        }
        e to (l + b)
    } else {
        defaultEngine to (armsParam ?: defaultArms)
    }
    require(arms >= 1) { "portfolio needs arms ≥ 1 (got $arms)" }
    return PortfolioScenario(
        cores = cores,
        arms = maxOf(arms, cores),
        kind = kind,
        engine = engine,
        seed = seed,
        lpCeiling = lpCeiling,
        lsPool = lsPool,
        btPool = btPool,
        btEdit = btEdit,
        annotationArm = annotationArm,
        nodeBudget = nodeBudget,
        reportLsResiduals = reportLsResiduals,
        reportLsPhaseTimes = reportLsPhaseTimes,
        sliceWork = portfolioTuning.sliceWork,
        maxSliceWork = portfolioTuning.maxSliceWork,
        sliceGrowth = portfolioTuning.sliceGrowth,
        phaseRetention = portfolioTuning.phaseRetention,
        reseedStaleThreshold = portfolioTuning.reseedStaleThreshold,
        diagnosticWorkLimit = diagnosticWorkLimit,
        companionActiveMillis = portfolioTuning.companionActiveMillis,
        reportPortfolioProgress = portfolioProgress,
        explicitArms = armsParam != null || ls != null || bt != null,
        reproducible = reproducible,
    )
}

// The backtrack arms `--param` asks for: `pool` pins named catalog arms, null for the curated pool, and `edit` is
// applied to every arm built, whichever pool supplies it; null for none.
internal class BtResolution(
    val pool: List<() -> BacktrackRecipe>?,
    val edit: ((BacktrackParams) -> BacktrackParams)?,
)

// Resolves the `cp`/`mixed` engine's backtrack arms from `--param`. `bt-arm=label,label` pins named catalog arms,
// each validated for `kind`; the backtrack override keys edit every arm. A pinned pool is the set of arms; the
// worker count still comes from `arms=`/`bt=` or the default.
internal fun resolveBtRecipes(
    p: ExecutionOptionReader,
    kind: Kind,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
): BtResolution {
    val btArm = p[ExecutionOption.backtrackArmsByLabel]
    val paramEdit = backtrackOverride(p)
    val edit: ((BacktrackParams) -> BacktrackParams)? = when {
        tuning.paramEdits.isEmpty() -> paramEdit
        paramEdit == null -> tuning::applyParamEdits
        else -> { params -> paramEdit(tuning.applyParamEdits(params)) }
    }
    if (btArm == null) return BtResolution(null, edit)
    val labels = btArm
    if (labels.isEmpty()) pipelineConfigError("bt-arm: expected a comma-separated list of backtrack arm labels")
    val known = BacktrackCatalog.labels(kind).toSet()
    for (label in labels) {
        if (label !in known) {
            pipelineConfigError(
                "bt-arm: `$label` is not a backtrack arm for this problem (have ${known.joinToString()})",
            )
        }
    }
    return BtResolution(labels.map(BacktrackCatalog::factory), edit)
}

/**
 * Default arm-pool size: [EXTRA_ARMS] more than the core count so every core has a pool to draw on
 * (keeping the neighbourhood arm and deferred core worker eligible without doubling memory on wide hosts),
 * floored at [PortfolioScenario.DEFAULT_ARMS].
 */
internal fun autoArms(cores: Int): Int = maxOf(PortfolioScenario.DEFAULT_ARMS, cores + EXTRA_ARMS)

// Two extra slots over the core count leave room for a deferred core worker and bandit diversity at every core count.
private const val EXTRA_ARMS = 2
