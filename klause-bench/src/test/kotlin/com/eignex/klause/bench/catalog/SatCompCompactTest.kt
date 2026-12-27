package com.eignex.klause.bench.catalog

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SatCompCompactTest {

    private val instances = SatCompCompact.instances

    @Test
    fun `instances should be distinct content hashes`() {
        for (collection in listOf(instances, SatCompMedium.instances, SatCompXor.instances)) {
            assertTrue(collection.all { it.hash.matches(Regex("[0-9a-f]{32}")) })
            assertEquals(collection.size, collection.map { it.hash }.distinct().size)
        }
        val compactAndXor = (instances + SatCompXor.instances).map { it.hash }.toSet()
        assertTrue(SatCompMedium.instances.none { it.hash in compactAndXor })
    }

    @Test
    fun `instances should split evenly between SAT and UNSAT`() {
        for (collection in listOf(instances, SatCompMedium.instances)) {
            assertEquals(collection.size / 2, collection.count { it.expected == Expected.Sat })
            assertEquals(collection.size / 2, collection.count { it.expected == Expected.Unsat })
        }
    }

    @Test
    fun `instance paths should be distinct names a set file can hold`() {
        for (collection in listOf(instances, SatCompMedium.instances, SatCompXor.instances)) {
            assertTrue(collection.all { it.relPath.matches(Regex("[A-Za-z0-9._-]+/[A-Za-z0-9._-]+\\.cnf")) })
            assertEquals(collection.size, collection.map { it.relPath }.distinct().size)
        }
    }
}
