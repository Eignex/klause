package com.eignex.klause.solver.search

import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.solution.snapshotValues
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class SearchModelKeyTest {
    @Test
    fun `assembly should capture borrowed extension state once`() {
        data class ArrayValue(val entries: List<Long>)
        val key = SearchModelKey(ArrayValue::class) { ArrayValue(snapshotValues(it.entries)) }
        val entries = mutableListOf(3L)
        val session = SearchSession(listOf(contributing { it.contribute(key, ArrayValue(entries)) }))
        val model = session.model()

        entries[0] = 7

        assertEquals(listOf(3L), model.valueOf(key)?.entries)
    }

    @Test
    fun `a retained assembler should not add values to a published model`() {
        val key = SearchModelKey(String::class)
        var retained: SearchModel? = null
        val session = SearchSession(listOf(contributing { retained = it }))
        val published = session.model()

        checkNotNull(retained).contribute(key, "late")

        assertNull(published.valueOf(key))
    }

    @Test
    fun `typed integer values should preserve coordinates outside Long`() {
        val key = SearchExactIntValue(SourceIntId(0))
        val wide = parseBigInt("9223372036854775808")
        val session = SearchSession(listOf(contributing { it.contribute(key, wide) }))

        assertEquals(wide, session.model().valueOf(key))
    }

    private fun contributing(contribute: (SearchModel) -> Unit) = object : SearchComponent {
        override fun contributeModel(model: SearchModel, context: SearchContext) = contribute(model)
    }
}
