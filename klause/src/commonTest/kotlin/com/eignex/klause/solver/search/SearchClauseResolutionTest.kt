package com.eignex.klause.solver.search

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SearchClauseResolutionTest {
    @Test
    fun `resolution should remove a complementary pivot and deduplicate remaining literals`() {
        assertContentEquals(intArrayOf(2, 4), resolveSearchClauses(intArrayOf(0, 2), intArrayOf(1, 2, 4), 0))
    }

    @Test
    fun `resolution should decline a tautological result or a missing complementary pivot`() {
        assertNull(resolveSearchClauses(intArrayOf(0, 2), intArrayOf(1, 3), 0))
        assertNull(resolveSearchClauses(intArrayOf(0, 2), intArrayOf(4), 0))
    }

    @Test
    fun `first UIP analysis should recursively drop redundant lower level literals and tighten backjump`() {
        // Level 1: decide b0=true -> implies b1=true via (~b0 v b1) -> implies b2=true via (~b1 v b2).
        // Level 2: decide b3=true (unrelated decision), then component implies b4=true from b2 alone via (~b2 v b4).
        // Level 3: decide b5=true -> implies b6=true via (~b5 v b6), conflict on (~b0 v ~b4 v ~b5 v ~b6).
        // 1UIP yields (~b0 v ~b4 v ~b5); recursive minimization proves ~b4 -> ~b2 -> ~b1 -> ~b0 is redundant,
        // leaving (~b0 v ~b5) and tightening backjump from level 2 to level 1.
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(5, false), Lit.make(6, true))),
            ),
        )
        val lateImplier = object : SearchComponent {
            override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult =
                if (decision == SearchDecision.Bool(Lit.make(3, true)) && context.boolValue(2) == true) {
                    context.imply(
                        Lit.make(4, true),
                        SearchExplanation(intArrayOf(Lit.make(2, false), Lit.make(4, true))),
                    )
                } else {
                    ComponentResult.Consistent
                }
        }
        val session = SearchSession(listOf(clauses, lateImplier))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(5, true))))
        assertEquals(2, session.levelOf(Lit.make(4, true)))

        val resolution = session.explainedConflict(
            SearchExplanation(
                intArrayOf(Lit.make(0, false), Lit.make(4, false), Lit.make(5, false), Lit.make(6, false)),
            ),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(setOf(Lit.make(0, false), Lit.make(5, false)), backjump.conflict.guardLiterals.toSet())
        assertEquals(1, backjump.conflict.decisionLevel)
        assertEquals(2, backjump.conflict.lbd)
    }

    @Test
    fun `first UIP analysis should drop root false literals and retain non redundant decisions`() {
        val clauses = ClauseSearchComponent(
            listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, true))),
            ),
        )
        val session = SearchSession(listOf(clauses))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertEquals(true, session.boolValue(0))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(1, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

        val resolution = session.explainedConflict(
            SearchExplanation(
                intArrayOf(Lit.make(0, false), Lit.make(1, false), Lit.make(2, false), Lit.make(3, false)),
            ),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        assertEquals(setOf(Lit.make(1, false), Lit.make(3, false)), backjump.conflict.guardLiterals.toSet())
        assertEquals(1, backjump.conflict.decisionLevel)
    }

    @Test
    fun `minimization should decline circular lazy component reasons and stay sound`() {
        val circular = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) == true && context.boolValue(1) == null) {
                    return context.publish(Lit.make(1, true))
                }
                if (context.boolValue(1) == true && context.boolValue(2) == null) {
                    return context.publish(Lit.make(2, true))
                }
                return ComponentResult.Consistent
            }

            override fun reasonFor(literal: Int): SearchExplanation? = when (literal) {
                // Intentionally cites later trail variable b2 as reason for earlier variable b1.
                Lit.make(1, true) -> SearchExplanation(intArrayOf(Lit.make(1, true), Lit.make(2, false)))
                Lit.make(2, true) -> SearchExplanation(intArrayOf(Lit.make(2, true), Lit.make(1, false)))
                else -> null
            }
        }
        val session = SearchSession(listOf(circular))
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(3, true))))

        val resolution = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(1, false), Lit.make(2, false), Lit.make(3, false))),
        )

        val backjump = assertIs<SearchConflictResolution.Backjump>(resolution)
        // Forward-in-trail reason for b1 is declined, so b1 must stay while b2 (implied by b1) may drop.
        assertTrue(Lit.make(1, false) in backjump.conflict.guardLiterals)
        assertTrue(Lit.make(3, false) in backjump.conflict.guardLiterals)
    }

    @Test
    fun `first UIP analysis should stop early on cancellation and charge resolution work without partial learning`() {
        val chainLength = 2_048
        var reasonsRead = 0
        var polls = 0
        var charged = 0L
        var cancelled = false
        val chain = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) != true) return ComponentResult.Consistent
                for (i in 1..chainLength) {
                    if (context.boolValue(i) == null) context.publish(Lit.make(i, true))
                }
                return ComponentResult.Consistent
            }

            override fun reasonFor(literal: Int): SearchExplanation? {
                val variable = literal ushr 1
                if (variable !in 1..chainLength || literal != Lit.make(variable, true)) return null
                reasonsRead++
                cancelled = true
                return SearchExplanation(intArrayOf(Lit.make(variable - 1, false), literal))
            }
        }
        val control = ExecutionControl({
            polls++
            cancelled
        }, WorkMeter { charged += it })
        val session = SearchSession(listOf(chain), cancellation = control)
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        val pollsBefore = polls
        val chargedBefore = charged

        val stopped = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
        )

        assertNull(stopped)
        assertTrue(polls > pollsBefore)
        assertTrue(charged > chargedBefore)
        assertTrue(reasonsRead in 1 until chainLength)
        assertEquals(0, session.learnedClauseCount)
    }

    @Test
    fun `first UIP analysis should stop on work exhaustion and succeed once resumed`() {
        val chainLength = 2_048
        var reasonsRead = 0
        var spent = 0L
        var limit = Long.MAX_VALUE
        val chain = object : SearchComponent {
            override fun propagate(context: SearchContext): ComponentResult {
                if (context.boolValue(0) != true) return ComponentResult.Consistent
                for (i in 1..chainLength) {
                    if (context.boolValue(i) == null) context.publish(Lit.make(i, true))
                }
                return ComponentResult.Consistent
            }

            override fun reasonFor(literal: Int): SearchExplanation? {
                val variable = literal ushr 1
                if (variable !in 1..chainLength || literal != Lit.make(variable, true)) return null
                reasonsRead++
                return SearchExplanation(intArrayOf(Lit.make(variable - 1, false), literal))
            }
        }
        val control = ExecutionControl({ spent >= limit }, WorkMeter { spent += it })
        val session = SearchSession(listOf(chain), cancellation = control)
        assertIs<ComponentResult.Consistent>(session.initialize())
        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
        limit = spent + 500L

        val stopped = session.explainedConflict(
            SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
        )

        assertNull(stopped)
        assertTrue(spent >= limit)
        assertTrue(reasonsRead in 1 until chainLength)
        assertEquals(0, session.learnedClauseCount)

        limit = Long.MAX_VALUE
        val resumed = assertIs<SearchConflictResolution.Backjump>(
            session.explainedConflict(
                SearchExplanation(intArrayOf(Lit.make(0, false), Lit.make(chainLength, false))),
            ),
        )
        assertEquals(setOf(Lit.make(0, false)), resumed.conflict.guardLiterals.toSet())
        assertEquals(0, resumed.conflict.decisionLevel)
    }

    @Test
    fun `clause level scratch should compute sorted levels LBD and asserting summary`() {
        val scratch = ClauseLevelScratch()
        val levels = intArrayOf(3, 1, 5, 3, 0)

        assertContentEquals(intArrayOf(0, 1, 3, 5), scratch.distinctSortedLevels(levels.size) { levels[it] })
        assertEquals(3, scratch.countDistinctLevels(levels.size, minLevel = 1) { levels[it] })
        assertEquals(4, scratch.countDistinctLevels(levels.size, minLevel = 1, extraLevel = 4) { levels[it] })

        var top = -1
        var atTop = -1
        var backjump = -1
        ClauseLevelScratch.summarizeLevels(levels.size, { levels[it] }) { t, c, bj ->
            top = t
            atTop = c
            backjump = bj
        }
        assertEquals(5, top)
        assertEquals(1, atTop)
        assertEquals(3, backjump)
    }

    @Test
    fun `recursive minimization scratch should follow binary antecedents and clear marks`() {
        val scratch = RecursiveMinimizationScratch()
        val m = scratch.ensureMarks(5)
        m[0] = RecursiveMinimizationScratch.MARK_IN_CLAUSE.toByte()
        m[1] = RecursiveMinimizationScratch.MARK_IN_CLAUSE.toByte()
        m[4] = RecursiveMinimizationScratch.MARK_IN_CLAUSE.toByte()
        scratch.touched.add(0)
        scratch.touched.add(1)
        scratch.touched.add(4)
        val levels = intArrayOf(1, 1, 1, 1, 2)
        val binAnt = intArrayOf(-1, Lit.make(2, false), Lit.make(0, false), -1, -1)
        val abstractLevels = ClauseLevelScratch.abstractLevelMask(3, bindingTop = 0) {
            when (it) {
                0 -> levels[0]
                1 -> levels[1]
                else -> levels[4]
            }
        }

        val redundant = scratch.isRedundant(
            rootVar = 1,
            rootLit = Lit.make(1, false),
            rootPos = 0,
            bindingTop = 0,
            abstractLevels = abstractLevels,
            denseLimit = 5,
            allowSparse = false,
            trackPositions = false,
            maxAllowedLevel = Int.MAX_VALUE,
            onFrame = {},
            onLiteral = { true },
            levelOf = { levels[it] },
            binaryAntecedentOf = { binAnt[it] },
            positionOf = { 0 },
            isClauseAnchor = { _, _, mask -> (mask and RecursiveMinimizationScratch.MARK_IN_CLAUSE) != 0 },
            isAlreadyRedundant = { _, mask -> (mask and RecursiveMinimizationScratch.MARK_REDUNDANT) != 0 },
            isExtraSubsumed = { _, _ -> false },
            markRedundant = { v, vm ->
                m[v] = ((vm and RecursiveMinimizationScratch.MARK_ON_PATH.inv()) or
                    RecursiveMinimizationScratch.MARK_REDUNDANT).toByte()
            },
            fillReason = { _, _, _, _ -> false },
            isStopped = { false },
        )

        assertTrue(redundant)
        scratch.clearMarks()
        for (v in 0 until 5) assertEquals(0, m[v].toInt())
    }

    @Test
    fun `recursive minimization scratch should reject cyclic antecedents and clear marks`() {
        val scratch = RecursiveMinimizationScratch()
        val m = scratch.ensureMarks(4)
        m[0] = RecursiveMinimizationScratch.MARK_IN_CLAUSE.toByte()
        m[3] = RecursiveMinimizationScratch.MARK_IN_CLAUSE.toByte()
        scratch.touched.add(0)
        scratch.touched.add(3)
        val levels = intArrayOf(1, 1, 1, 2)
        val abstractLevels = (1L shl 1) or (1L shl 2)
        var frames = 0

        val redundant = scratch.isRedundant(
            rootVar = 0,
            rootLit = Lit.make(0, false),
            rootPos = 0,
            bindingTop = 0,
            abstractLevels = abstractLevels,
            denseLimit = 4,
            allowSparse = false,
            trackPositions = false,
            maxAllowedLevel = Int.MAX_VALUE,
            onFrame = { assertTrue(++frames <= 16, "cyclic traversal exceeded logical step bound") },
            onLiteral = { true },
            levelOf = { levels[it] },
            binaryAntecedentOf = { -1 },
            positionOf = { 0 },
            isClauseAnchor = { u, _, mask -> u != 0 && (mask and RecursiveMinimizationScratch.MARK_IN_CLAUSE) != 0 },
            isAlreadyRedundant = { _, mask -> (mask and RecursiveMinimizationScratch.MARK_REDUNDANT) != 0 },
            isExtraSubsumed = { _, _ -> false },
            markRedundant = { v, vm ->
                m[v] = ((vm and RecursiveMinimizationScratch.MARK_ON_PATH.inv()) or
                    RecursiveMinimizationScratch.MARK_REDUNDANT).toByte()
            },
            fillReason = { u, _, _, out ->
                when (u) {
                    0 -> out.cover(intArrayOf(Lit.make(1, false)))
                    1 -> out.cover(intArrayOf(Lit.make(2, false)))
                    2 -> out.cover(intArrayOf(Lit.make(1, false)))
                    else -> false
                }
            },
            isStopped = { false },
        )

        assertFalse(redundant)
        assertTrue((m[0].toInt() and RecursiveMinimizationScratch.MARK_POISON) != 0)
        assertTrue((m[1].toInt() and RecursiveMinimizationScratch.MARK_POISON) != 0)
        assertTrue((m[2].toInt() and RecursiveMinimizationScratch.MARK_POISON) != 0)
        assertEquals(0, m[1].toInt() and RecursiveMinimizationScratch.MARK_ON_PATH)
        scratch.clearMarks()
        for (v in 0 until 4) assertEquals(0, m[v].toInt())
    }

    @Test
    fun `recursive minimization scratch should support sparse variable ids above dense limit`() {
        val scratch = RecursiveMinimizationScratch()
        val sparseAnchor = TRAIL_DENSE_BOOL_LIMIT + 10
        val sparseMid = TRAIL_DENSE_BOOL_LIMIT + 11
        val sparseRoot = TRAIL_DENSE_BOOL_LIMIT + 12
        val abstractLevels = 1L shl 1

        val redundant = scratch.isRedundant(
            rootVar = sparseRoot,
            rootLit = Lit.make(sparseRoot, false),
            rootPos = 3,
            bindingTop = 0,
            abstractLevels = abstractLevels,
            denseLimit = TRAIL_DENSE_BOOL_LIMIT,
            allowSparse = true,
            trackPositions = true,
            maxAllowedLevel = 2,
            onFrame = {},
            onLiteral = { true },
            levelOf = { 1 },
            binaryAntecedentOf = { -1 },
            positionOf = {
                when (it) {
                    sparseAnchor -> 1
                    sparseMid -> 2
                    sparseRoot -> 3
                    else -> -1
                }
            },
            isClauseAnchor = { u, _, _ -> u == sparseAnchor },
            isAlreadyRedundant = { _, mask -> (mask and RecursiveMinimizationScratch.MARK_REDUNDANT) != 0 },
            isExtraSubsumed = { _, _ -> false },
            markRedundant = { v, vm ->
                scratch.setMark(
                    v,
                    TRAIL_DENSE_BOOL_LIMIT,
                    (vm and RecursiveMinimizationScratch.MARK_ON_PATH.inv()) or
                        RecursiveMinimizationScratch.MARK_REDUNDANT,
                )
            },
            fillReason = { u, _, _, out ->
                when (u) {
                    sparseRoot -> out.cover(intArrayOf(Lit.make(sparseMid, false)))
                    sparseMid -> out.cover(intArrayOf(Lit.make(sparseAnchor, false)))
                    else -> false
                }
            },
            isStopped = { false },
        )

        assertTrue(redundant)
        scratch.clearMarks()
        assertFalse(
            (scratch.getMark(sparseRoot, TRAIL_DENSE_BOOL_LIMIT) and RecursiveMinimizationScratch.MARK_REDUNDANT) != 0,
        )
    }
}
