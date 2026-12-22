package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

// Lineage capture keeps these kinds when it drops a conflict window that admitted no row: they concern rows
// admitted in earlier windows.
private val LINEAGE_KEPT_KINDS = setOf("consumer.later", "store.remap", "traversal.finished",
    "traversal.retirement-checked")
internal class ArithmeticLearningTrace(
    private val maxEvents: Int = 128,
    private val maxWords: Int = 8192,
) {
    class Event(val kind: String, val data: LongArray)

    val events = ArrayList<Event>()
    var truncated = false
        private set
    var truncationCause: String? = null
        private set
    var words = 0
        private set
    var omittedPayloads = 0
        private set
    var captureFirstInteger = false
    var captureFirstPb = false
    var captureFirstIntegerAttachment = false

    // Keeps every conflict window that admits an integer row, with the admitted row and each row's first later use,
    // up to [TRACE_STORED_IDENTITY_LIMIT] rows. A window that overflows the allowance is dropped whole at its end.
    var captureIntegerLineage = false
    private var windowStart = 0
    private var wordsAtWindowStart = 0
    private val windowIdentities = HashSet<Int>()
    private var windowOverflow = false
    private val laterUses = HashSet<Int>()
    private var capturedIntegerAttachment = false
    val payloadTermLimit: Int get() = if (captureFirstPb) minOf(1024, maxWords / 6) else 64
    var collectDeclines = false
    private val declineNames = ArrayList<String>()
    private val declineIndices = HashMap<String, Int>()
    private val declineTotals = LongArray(DECLINE_CENSUS_KINDS)
    val declineCensusKindLimit: Int get() = DECLINE_CENSUS_KINDS
    val declineCensusNameLength: Int get() = DECLINE_CENSUS_NAME_LENGTH
    var declineCensusTruncated = false
        private set
    var declineCensusSaturated = false
        private set
    val declineCensus: Map<String, Long> get() = buildMap {
        for (index in declineNames.indices) put(declineNames[index], declineTotals[index])
        if (declineTotals.last() != 0L) put("other", declineTotals.last())
    }
    var focusedIntegerId: Int? = null
        private set
    var focusedPbId: Int? = null
        private set
    private val focusedArithmeticId: Int? get() = focusedIntegerId ?: focusedPbId
    var discardedWindows = 0L
        private set
    var discardedEvents = 0L
        private set
    var discardedWords = 0L
        private set
    var omittedObservations = 0L
        private set
    var overflowedWindows = 0L
        private set
    private var pendingPick = false
    private val storedIds = mutableMapOf<Int, Int>()
    internal val reclamationEntries: Int get() = storedIds.size
    private var nextId = 0
    val accepting: Boolean get() = !truncated && !windowOverflow
    private val lineageClosed: Boolean get() = captureIntegerLineage && storedIds.size >= TRACE_STORED_IDENTITY_LIMIT

    init {
        require(maxEvents in 1..262_144 && maxWords in 1..4_194_304)
    }

    private fun closeLineageWindow() {
        if (windowIdentities.isNotEmpty() && !windowOverflow) {
            windowStart = events.size
            wordsAtWindowStart = words
            windowIdentities.clear()
            return
        }
        // The dropped window takes its admitted rows along, so no later event or premise can name them.
        storedIds.values.removeAll(windowIdentities)
        var kept = windowStart
        var keptWords = wordsAtWindowStart
        for (index in windowStart until events.size) {
            val event = events[index]
            if (event.kind !in LINEAGE_KEPT_KINDS) continue
            events[kept++] = event
            keptWords += event.data.size
        }
        if (events.size > kept) {
            discardedWindows++
            discardedEvents += events.size - kept
            discardedWords += words - keptWords
            events.subList(kept, events.size).clear()
        }
        words = keptWords
        windowStart = events.size
        wordsAtWindowStart = words
        windowIdentities.clear()
        windowOverflow = false
    }

    fun beginConflict(factorId: Int, level: Int, trail: Int) {
        if (captureIntegerLineage) {
            closeLineageWindow()
        } else if ((captureFirstInteger || captureFirstPb || captureFirstIntegerAttachment) &&
            !capturedIntegerAttachment && focusedArithmeticId == null && events.isNotEmpty()
        ) {
            discardedWindows++
            discardedEvents += events.size
            discardedWords += words
            events.clear()
            words = 0
            truncated = false
            truncationCause = null
            storedIds.clear()
            nextId = 0
        }
        record("analysis.begin", factorId.toLong(), level.toLong(), trail.toLong())
    }

    private fun omitFocusedDetails(): Boolean {
        if (focusedArithmeticId == null && !capturedIntegerAttachment) return false
        omittedObservations++
        return true
    }

    private fun countDecline(kind: String) {
        if (!collectDeclines) return
        if (!kind.startsWith("integer.decline.") && !kind.startsWith("integer.source-decline.") &&
            !kind.startsWith("integer.endpoint-decline.")) return
        val existing = if (kind.length <= DECLINE_CENSUS_NAME_LENGTH) declineIndices[kind] else null
        val index = existing ?: if (kind.length <= DECLINE_CENSUS_NAME_LENGTH &&
            declineNames.size < DECLINE_CENSUS_KINDS - 1) {
            declineNames.size.also {
                declineIndices[kind] = it
                declineNames.add(kind)
            }
        } else {
            declineCensusTruncated = true
            declineTotals.lastIndex
        }
        if (declineTotals[index] == Long.MAX_VALUE) declineCensusSaturated = true
        else declineTotals[index]++
    }

    fun record(kind: String, vararg data: Long) {
        countDecline(kind)
        if (!accepting) return
        if (lineageClosed && kind !in LINEAGE_KEPT_KINDS) {
            omittedObservations++
            return
        }
        if (focusedArithmeticId != null || capturedIntegerAttachment) {
            if ((kind == "traversal.pick" || kind == "traversal.attempt") && pendingPick) pendingPick = false
            else if (!kind.startsWith("consumer.") && !kind.startsWith("attachment.") &&
                !(kind == "integer.stored" && capturedIntegerAttachment && focusedArithmeticId == null) &&
                kind != "store.remap" &&
                kind != "traversal.finished" && kind != "traversal.retirement-checked"
            ) {
                omittedObservations++
                return
            }
        }
        if (events.size == maxEvents || data.size > maxWords - words) {
            stop(if (events.size == maxEvents) "events" else "words")
            return
        }
        events.add(Event(kind, data.copyOf()))
        words += data.size
    }

    // A record that cannot be kept ends the capture, or in lineage capture only the current conflict window.
    private fun stop(cause: String) {
        truncationCause = cause
        if (captureIntegerLineage) {
            windowOverflow = true
            overflowedWindows++
        } else {
            truncated = true
        }
    }

    fun beginIntegerAttachment(state: PropagationState, level: Int): Boolean {
        if (!captureFirstIntegerAttachment || capturedIntegerAttachment) return false
        capturedIntegerAttachment = true
        record("attachment.begin", level.toLong(), state.undoTop.toLong(), state.totalFactorCount.toLong())
        val ints = state.problem.numIntVars
        val bools = state.problem.numBoolVars
        if (ints.toLong() + bools > TRACE_ATTACHMENT_COORDINATE_LIMIT ||
            state.intDomains.any { it.holeCount != 0L }
        ) {
            omitAttachment("attachment.frontier", ints)
            return true
        }
        record("attachment.frontier", *LongArray(2 + ints * 2 + bools) { index ->
            when {
                index == 0 -> ints.toLong()
                index == 1 -> bools.toLong()
                index < 2 + ints * 2 -> state.intDomains[(index - 2) / 2].let {
                    if (index % 2 == 0) it.min else it.max
                }
                else -> when (state.boolValues[index - 2 - ints * 2]) {
                    true -> 1L
                    false -> 0L
                    null -> -1L
                }
            }
        })
        return true
    }

    fun attachmentStage(state: PropagationState, base: Int, factor: Int, conflict: Boolean, stage: String) {
        val top = state.undoTop
        val status = if (conflict) 1L else if (state.runCancelled) 2L else 0L
        record("attachment.$stage", base.toLong(), top.toLong(), factor.toLong(), status)
        if (!accepting) return
        if (top - base > TRACE_ATTACHMENT_JOURNAL_LIMIT) {
            omitAttachment("attachment.$stage.bounds", top - base)
            return
        }
        val seen = HashSet<Int>()
        for (index in base until top) {
            if (state.undoIsBoolAt(index)) continue
            val prior = state.undo.domain[index] ?: continue
            val v = state.undoVarAt(index)
            if (!seen.add(v)) continue
            val after = state.intDomains[v]
            if (prior.min != after.min) {
                record("attachment.$stage.lower", v.toLong(), prior.min, after.min, state.intMinReason[v].toLong())
            }
            if (prior.max != after.max) {
                record("attachment.$stage.upper", v.toLong(), prior.max, after.max, state.intMaxReason[v].toLong())
            }
            if (!accepting) return
        }
    }

    private fun omitAttachment(kind: String, size: Int) {
        omittedPayloads++
        record("$kind.omitted", size.toLong())
    }

    fun clause(kind: String, literals: IntArray, state: PropagationState) {
        if (!accepting || omitFocusedDetails()) return
        if (literals.size > payloadTermLimit) {
            omitPayload(kind, literals.size)
            return
        }
        record(kind, *LongArray(literals.size * 5) { index ->
            val literal = literals[index / 5]
            val variable = Lit.variable(literal)
            val atom = variable - state.problem.numBoolVars
            val knownAtom = atom in 0 until state.atoms.intVar.size
            when (index % 5) {
                0 -> literal.toLong()
                1 -> when {
                    atom < 0 -> state.booleanReasons.levelAt(variable).toLong()
                    knownAtom -> state.atoms.lvl[atom].toLong()
                    else -> -1L
                }
                2 -> if (knownAtom) state.atoms.intVar[atom].toLong() else -1L
                3 -> if (knownAtom) state.atoms.kind[atom].ordinal.toLong() else -1L
                else -> when {
                    atom < 0 -> state.booleanReasons.factorAt(variable).toLong()
                    knownAtom -> state.atoms.threshold[atom]
                    else -> -1L
                }
            }
        })
    }

    fun omitPayload(kind: String, size: Int) {
        if (!accepting || omitFocusedDetails()) return
        omittedPayloads++
        record("$kind.omitted", size.toLong())
    }

    fun row(kind: String, row: IntegerConflictRow, state: PropagationState, trail: Int? = null) {
        if (!accepting || omitFocusedDetails()) return
        if (!row.bound.fitsLong() || row.coefficients.any { !it.fitsLong() }) {
            stop("wide-integer")
            return
        }
        record(kind, row.bound.toLongExact(), (trail ?: -1).toLong())
        if (!accepting) return
        record("$kind.guard", row.guard.toLong())
        if (row.guard != Lit.NONE) clause("$kind.guard-literal", intArrayOf(row.guard), state)
        for (index in row.variables.indices) {
            if (!accepting) return
            val variable = row.variables[index]
            val domain = state.rowDomain(variable, trail)
            if (domain.holeCount > 64) {
                stop("holes")
                return
            }
            val holes = ArrayList<Long>()
            domain.forEachHole {
                if (trail == null || !state.rowValueInDomainAt(variable, it, trail, domain)) {
                    holes.add(it)
                }
            }
            val minReason = if (variable >= 0) state.intMinReason[variable]
            else state.booleanReasons.factorAt(rowBoolVar(variable))
            val maxReason = if (variable >= 0) state.intMaxReason[variable]
            else state.booleanReasons.factorAt(rowBoolVar(variable))
            record("$kind.endpoint", variable.toLong(), row.coefficients[index].toLongExact(), domain.min, domain.max,
                holes.size.toLong(), minReason.toLong(), maxReason.toLong())
            for (hole in holes) record("$kind.hole", variable.toLong(), hole)
        }
    }

    fun marker(variable: Int, lower: Boolean, marker: IntArray?) {
        if (!accepting || omitFocusedDetails()) return
        record("integer.endpoint", variable.toLong(), if (lower) 1 else 0)
        if (marker == null) return
        if (marker.size > 32) {
            omittedPayloads++
            record("integer.marker.omitted", marker.size.toLong())
            return
        }
        record("integer.marker", *LongArray(marker.size) { marker[it].toLong() })
    }

    fun seedEndpoints(variables: IntArray, state: PropagationState) {
        if (!accepting || omitFocusedDetails()) return
        if (variables.size > 16) {
            record("analysis.seed-endpoints-declined", variables.size.toLong())
            return
        }
        for (variable in variables) {
            if (!accepting) return
            val domain = state.intDomains[variable]
            record("analysis.seed-endpoint", variable.toLong(), domain.min, domain.max,
                state.intMinReason[variable].toLong(), state.intMaxReason[variable].toLong())
        }
    }

    fun stored(factorId: Int, kind: String) {
        if (captureIntegerLineage) return
        val attachmentRow = capturedIntegerAttachment && captureFirstInteger &&
            focusedArithmeticId == null && kind == "integer"
        if (!accepting || (!attachmentRow && omitFocusedDetails())) return
        if (storedIds.size == 64) {
            truncationCause = "stored-identities"
            truncated = true
            return
        }
        val id = nextId++
        storedIds[factorId] = id
        record("$kind.stored", id.toLong(), factorId.toLong())
        if (!truncated && kind == "integer" && captureFirstInteger) {
            focusedIntegerId = id
            pendingPick = true
        } else if (!truncated && kind == "pb" && captureFirstPb) {
            focusedPbId = id
            pendingPick = true
        }
    }

    // Lineage capture names the admitted row itself, so a replay can compare it with its derivation.
    fun storedRow(factorId: Int, row: IntegerConflictRow, state: PropagationState) {
        if (!captureIntegerLineage) {
            stored(factorId, "integer")
            return
        }
        if (!accepting || lineageClosed) return
        val id = nextId++
        record("integer.stored", id.toLong(), factorId.toLong())
        row("integer.stored-row", row, state)
        // An overflowing window is dropped whole, so its row gets no identity that later events could name.
        if (!accepting) return
        storedIds[factorId] = id
        windowIdentities += id
    }

    // The first firing of an admitted row after its initial one that changed a bound or raised a conflict.
    fun laterUse(factorId: Int, level: Int) {
        if (!captureIntegerLineage || !accepting) return
        val id = storedIds[factorId] ?: return
        if (id in laterUses) return
        record("consumer.later", id.toLong(), factorId.toLong(), level.toLong())
        // A firing the allowance could not hold leaves the row open for its next useful firing.
        if (accepting) laterUses += id
    }

    fun pin(factorId: Int, variable: Int, bound: Long, kind: String, level: Int) {
        if (!accepting || captureIntegerLineage) return
        val id = storedIds[factorId] ?: return
        record("consumer.$kind", id.toLong(), factorId.toLong(), variable.toLong(), bound, level.toLong())
        pendingPick = true
    }

    fun remap(base: Int, remap: IntArray) {
        if (truncated || (!captureIntegerLineage && !accepting)) return
        val retained = mutableMapOf<Int, Int>()
        // Lineage capture packs one remap into a single event of (identity, factor, next factor) triples.
        val packed = if (captureIntegerLineage) LongArray(storedIds.size * 3) else null
        var slot = 0
        for ((factor, id) in storedIds) {
            val next = remap.getOrNull(factor - base) ?: -1
            val moved = if (next < 0) -1 else (base + next).toLong()
            if (packed == null) {
                record("store.remap", id.toLong(), factor.toLong(), moved)
            } else {
                packed[slot++] = id.toLong()
                packed[slot++] = factor.toLong()
                packed[slot++] = moved
            }
            if (next >= 0) retained[base + next] = id
        }
        storedIds.clear()
        storedIds.putAll(retained)
        if (packed == null || packed.isEmpty()) return
        // Later premises name admitted rows by their remapped factor, so a remap must not drop with an overflowing
        // window; one that does not fit ends the capture.
        val overflow = windowOverflow
        windowOverflow = false
        val before = events.size
        record("store.remap", *packed)
        windowOverflow = overflow
        if (events.size == before) {
            truncationCause = "remap"
            truncated = true
        }
    }
}
