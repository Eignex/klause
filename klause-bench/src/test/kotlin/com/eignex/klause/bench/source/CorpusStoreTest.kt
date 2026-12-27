package com.eignex.klause.bench.source

import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource
import java.io.File
import java.io.IOException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CorpusStoreTest {
    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `selected members retain collection paths and reuse only the requested cached bytes`(
        shared: Boolean,
        @TempDir root: File,
    ) {
        val cache = File(root, "cache")
        val workspace = if (shared) File(root, "workspace") else cache
        val store = CorpusStore(cache, workspace)
        var fetches = 0
        for (name in listOf("one", "two", "one")) {
            val file = store.member("fixture", "nested/$name.mps.zst") { staging ->
                fetches++
                File(staging, "packed").apply { writeText(name) }
            }
            assertEquals(File(workspace, "fixture/nested/$name.mps.zst"), file)
            assertEquals(name, file.readText())
        }
        assertEquals(2, fetches)
        assertTrue(File(cache, "fixture/${CorpusStore.SELECTIVE}").isFile)
        assertTrue(File(workspace, "fixture/${CorpusStore.SELECTIVE}").isFile)
        assertEquals(listOf("one.mps.zst", "two.mps.zst"), File(workspace, "fixture/nested").list()!!.sorted())
    }

    @Test
    fun `a failed member fetch leaves accepted members unchanged and can be retried`(@TempDir root: File) {
        val store = CorpusStore(root)
        val accepted = store.member("fixture", "accepted.mps.zst") { staging ->
            File(staging, "packed").apply { writeText("accepted") }
        }
        assertFailsWith<IOException> {
            store.member("fixture", "next.mps.zst") { staging ->
                File(staging, "partial").writeText("incomplete")
                throw IOException("interrupted")
            }
        }
        assertFalse(File(root, "fixture/next.mps.zst").exists())
        assertEquals("accepted", accepted.readText())
        val next = store.member("fixture", "next.mps.zst") { staging ->
            File(staging, "complete").apply { writeText("complete") }
        }
        assertEquals("complete", next.readText())
    }

    @Test
    fun `fresh workspaces reuse an already fetched collection without fetching again`(@TempDir root: File) {
        val cache = File(root, "cache")
        var fetches = 0
        for (name in listOf("first", "second")) {
            val workspace = File(root, name)
            val collection = CorpusStore(cache, workspace).ensure("fixture") { staging ->
                fetches++
                staging.mkdirs()
                File(staging, "model.opb").writeText("original instance")
            }
            assertEquals(File(workspace, "fixture"), collection)
            assertEquals("original instance", File(collection, "model.opb").readText())
        }
        assertEquals(1, fetches)
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `failed fetches leave no published collection and a later attempt can complete`(
        shared: Boolean,
        @TempDir root: File,
    ) {
        val cache = File(root, "cache")
        val workspace = if (shared) File(root, "workspace") else cache
        val store = CorpusStore(cache, workspace)
        assertFailsWith<IOException> {
            store.ensure("fixture") { staging ->
                staging.mkdirs()
                File(staging, "partial.opb").writeText("incomplete")
                throw IOException("transfer interrupted")
            }
        }
        assertFalse(File(cache, "fixture").exists())
        assertFalse(File(workspace, "fixture").exists())

        val collection = store.ensure("fixture") { staging ->
            staging.mkdirs()
            File(staging, "model.opb").writeText("complete")
        }

        assertEquals(listOf("model.opb"), collection.list()!!.toList())
        assertEquals("complete", File(collection, "model.opb").readText())
    }

    @Test
    fun `an interrupted unpublished collection is discarded before another fetch`(@TempDir root: File) {
        val staging = File(root, ".fetch/fixture/collection")
        staging.mkdirs()
        File(staging, "partial.opb").writeText("interrupted")

        val collection = CorpusStore(root).ensure("fixture") { fresh ->
            fresh.mkdirs()
            File(fresh, "model.opb").writeText("complete")
        }

        assertEquals(listOf("model.opb"), collection.list()!!.toList())
        assertFalse(File(root, ".fetch/fixture").exists())
    }

    @Test
    fun `a workspace includes only the requested collection from an existing cache`(@TempDir root: File) {
        val cache = File(root, "cache")
        for (name in listOf("requested", "unrelated")) {
            File(cache, name).mkdirs()
            File(cache, "$name/model.opb").writeText(name)
        }
        val workspace = File(root, "workspace")

        val collection = CorpusStore(cache, workspace).ensure("requested") {
            error("cached collection must work offline")
        }

        assertEquals("requested", File(collection, "model.opb").readText())
        assertEquals(listOf("requested"), workspace.list()!!.toList())
    }

    @ParameterizedTest
    @ValueSource(booleans = [false, true])
    fun `refresh replaces an existing cached collection`(shared: Boolean, @TempDir root: File) {
        val cache = File(root, "cache")
        val workspace = if (shared) File(root, "workspace") else cache
        val store = CorpusStore(cache, workspace)
        store.ensure("fixture") { staging ->
            staging.mkdirs()
            File(staging, "model.lp").writeText("stale content")
        }

        val refreshed = store.refresh("fixture") { staging ->
            staging.mkdirs()
            File(staging, "model.lp").writeText("fresh content")
        }

        assertEquals(File(workspace, "fixture"), refreshed)
        assertEquals("fresh content", File(refreshed, "model.lp").readText())
        assertEquals("fresh content", File(cache, "fixture/model.lp").readText())
    }

    @Test
    fun `a failed refresh keeps the existing cached collection intact`(@TempDir root: File) {
        val store = CorpusStore(root)
        store.ensure("fixture") { staging ->
            staging.mkdirs()
            File(staging, "model.lp").writeText("existing content")
        }

        assertFailsWith<IOException> {
            store.refresh("fixture") { staging ->
                staging.mkdirs()
                File(staging, "model.lp").writeText("partial")
                throw IOException("upstream failure")
            }
        }

        assertEquals("existing content", File(root, "fixture/model.lp").readText())
    }
}
