package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.relaxation.LpRelaxation

/** A globally justified source inequality exchanged by workers of the same source model. */
class SharedCut @InternalKlauseApi constructor(
    @InternalKlauseApi
    val source: SourceCut,
) {
    init {
        require(source.provenance.global)
    }

    @InternalKlauseApi
    val key = source.intervalKey

    @InternalKlauseApi
    fun toCut(relaxation: LpRelaxation): Cut? {
        val map = relaxation.sourceMap ?: return null
        return source.toCut(map).orNull()?.takeIf { it.global }
    }

    @InternalKlauseApi
    companion object {
        fun fromCut(cut: Cut, relaxation: LpRelaxation): SharedCut? {
            val source = SourceCut.fromCut(cut, relaxation).orNull() ?: return null
            return if (source.provenance.global) SharedCut(source) else null
        }
    }
}

/**
 * A worker's cut-sharing surface for a [CutExchange]. The exchange sees only portable [SharedCut]s, never
 * the worker's pool or relaxation.
 */
interface CutSharing {
    /** This worker's globally-valid cuts, in portable form. */
    fun exportGlobalCuts(): List<SharedCut>

    /** Globally-valid cuts added since the previous export of new cuts. */
    fun exportNewGlobalCuts(): List<SharedCut> = exportGlobalCuts()

    /** Fold [cuts] published by other workers into this worker's local pool (skipping any whose
     *  variables it has no column for). [origins], parallel to [cuts], names the worker each came from, a
     *  negative entry naming none. */
    fun importCuts(cuts: List<SharedCut>, origins: IntArray = IntArray(cuts.size) { -1 })

    /** Hand [action] how often imported cuts from each origin were selected into this worker's relaxation since
     *  the last drain, and reset the counts. */
    fun drainImportUses(action: (origin: Int, uses: Long) -> Unit) {}
}

/**
 * Exchanges globally valid cuts between a worker and a cross-worker store through the worker's [CutSharing].
 * Imported cuts are global, so importing is sound at any search node.
 */
interface CutExchange {
    /** Import the peers' cuts into [sharing] and publish [sharing]'s exported cuts to the store. */
    fun exchange(sharing: CutSharing)
}
