package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

private const val DECLINE_CENSUS_KINDS = 64
private const val DECLINE_CENSUS_NAME_LENGTH = 96
private const val ATTACHMENT_COORDINATE_LIMIT = 1024
private const val ATTACHMENT_JOURNAL_LIMIT = 4096

internal class ArithmeticLearningTrace(
    private val maxEvents: Int = 128,
    private val maxWords: Int = 8192,
    private val integerProofOnly: Boolean = false,
    private val packedProofRows: Boolean = false,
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
    private var pendingPick = false
    private val storedIds = mutableMapOf<Int, Int>()
    internal val reclamationEntries: Int get() = storedIds.size
    private var nextId = 0
    val accepting: Boolean get() = !truncated

    init {
        require(maxEvents in 1..1024 && maxWords in 1..65536)
    }

    fun beginConflict(factorId: Int, level: Int, trail: Int) {
        if ((captureFirstInteger || captureFirstPb || captureFirstIntegerAttachment) &&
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
        if (integerProofOnly && !keepProofEvent(kind)) return
        countDecline(kind)
        if (!accepting) return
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
            truncationCause = if (events.size == maxEvents) "events" else "words"
            truncated = true
            return
        }
        events.add(Event(kind, data.copyOf()))
        words += data.size
    }

    private fun keepProofEvent(kind: String): Boolean = kind.startsWith("integer.seed-row") ||
        kind.startsWith("integer.pivot-row") || kind.startsWith("integer.derived") ||
        kind.startsWith("attachment.") || kind.startsWith("consumer.") ||
        kind == "analysis.begin" || kind == "analysis.seed" ||
        kind == "analysis.mapped-target" || kind == "integer.eliminate" || kind == "integer.assertion" ||
        kind == "integer.fallback-target" || kind == "integer.native-target" || kind == "integer.stored"

    fun beginIntegerAttachment(state: PropagationState, level: Int): Boolean {
        if (!captureFirstIntegerAttachment || capturedIntegerAttachment) return false
        capturedIntegerAttachment = true
        record("attachment.begin", level.toLong(), state.undoTop.toLong(), state.totalFactorCount.toLong())
        val ints = state.problem.numIntVars
        val bools = state.problem.numBoolVars
        if (ints.toLong() + bools > ATTACHMENT_COORDINATE_LIMIT ||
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
        if (top - base > ATTACHMENT_JOURNAL_LIMIT) {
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
                    atom < 0 -> state.boolLevel[variable].toLong()
                    knownAtom -> state.atoms.lvl[atom].toLong()
                    else -> -1L
                }
                2 -> if (knownAtom) state.atoms.intVar[atom].toLong() else -1L
                3 -> if (knownAtom) state.atoms.kind[atom].ordinal.toLong() else -1L
                else -> when {
                    atom < 0 -> state.boolReason[variable].toLong()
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
        if (integerProofOnly && !keepProofEvent(kind)) return
        if (!accepting || omitFocusedDetails()) return
        if (!row.bound.fitsLong() || row.coefficients.any { !it.fitsLong() }) {
            truncationCause = "wide-integer"
            truncated = true
            return
        }
        record(kind, row.bound.toLongExact(), (trail ?: -1).toLong())
        if (!accepting) return
        record("$kind.guard", row.guard.toLong())
        if (row.guard != Lit.NONE) clause("$kind.guard-literal", intArrayOf(row.guard), state)
        if (packedProofRows && row.variables.all { state.intDomains[it].holeCount == 0L }) {
            val packed = LongArray(row.variables.size * 7)
            for (index in row.variables.indices) {
                val variable = row.variables[index]
                val domain = if (trail == null) state.intDomains[variable] else state.domainAt(variable, trail)
                val start = index * 7
                packed[start] = variable.toLong()
                packed[start + 1] = row.coefficients[index].toLongExact()
                packed[start + 2] = domain.min
                packed[start + 3] = domain.max
                packed[start + 4] = domain.holeCount
                packed[start + 5] = state.intMinReason[variable].toLong()
                packed[start + 6] = state.intMaxReason[variable].toLong()
            }
            record("$kind.packed-endpoints", *packed)
            return
        }
        for (index in row.variables.indices) {
            if (!accepting) return
            val variable = row.variables[index]
            val domain = if (trail == null) state.intDomains[variable] else state.domainAt(variable, trail)
            if (domain.holeCount > 64) {
                truncationCause = "holes"
                truncated = true
                return
            }
            val holes = ArrayList<Long>()
            domain.forEachHole {
                if (trail == null || !state.inDomainAt(variable, it, trail, domain)) {
                    holes.add(it)
                }
            }
            record("$kind.endpoint", variable.toLong(), row.coefficients[index].toLongExact(), domain.min, domain.max,
                holes.size.toLong(), state.intMinReason[variable].toLong(), state.intMaxReason[variable].toLong())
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

    fun pin(factorId: Int, variable: Int, bound: Long, kind: String, level: Int) {
        if (!accepting) return
        val id = storedIds[factorId] ?: return
        record("consumer.$kind", id.toLong(), factorId.toLong(), variable.toLong(), bound, level.toLong())
        pendingPick = true
    }

    fun remap(base: Int, remap: IntArray) {
        if (!accepting) return
        val retained = mutableMapOf<Int, Int>()
        for ((factor, id) in storedIds) {
            val next = remap.getOrNull(factor - base) ?: -1
            record("store.remap", id.toLong(), factor.toLong(), if (next < 0) -1 else (base + next).toLong())
            if (next >= 0) retained[base + next] = id
        }
        storedIds.clear()
        storedIds.putAll(retained)
    }
}
