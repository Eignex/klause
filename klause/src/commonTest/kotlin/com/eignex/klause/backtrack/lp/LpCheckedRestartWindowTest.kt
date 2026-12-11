package com.eignex.klause.backtrack.lp

import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpCheckedRestartWindowTest {
    @Test
    fun `a dense restart window drops sparse retention`() {
        val window = LpCheckedRestartWindow()
        repeat(260) { window.beginNode() }
        window.checkedPoint()
        window.restart()
        assertTrue(window.collectsSeeds)
        repeat(5) {
            window.beginNode()
            window.checkedPoint()
        }
        repeat(260) { window.beginNode() }

        assertFalse(window.restart())
        assertFalse(window.collectsSeeds)
    }

    @Test
    fun `unchecked nodes do not spend the checked point allowance`() {
        val window = LpCheckedRestartWindow()
        window.beginNode()
        window.checkedPoint()
        window.restart()
        repeat(600) { window.beginNode() }
        window.checkedPoint()

        assertTrue(window.fresh(1L, recent = false))
    }

    @Test
    fun `new checked points expire a carried seed`() {
        val window = LpCheckedRestartWindow()
        window.beginNode()
        window.checkedPoint()
        window.restart()
        repeat(4) {
            window.beginNode()
            window.checkedPoint()
        }

        assertFalse(window.fresh(1L, recent = true))
    }

    @Test
    fun `a second restart expires a carried seed`() {
        val window = LpCheckedRestartWindow()
        window.beginNode()
        window.checkedPoint()
        window.restart()
        window.beginNode()
        window.restart()

        assertFalse(window.fresh(1L, recent = true))
    }

    @Test
    fun `a long unchecked traversal still expires a carried seed`() {
        val window = LpCheckedRestartWindow()
        window.beginNode()
        window.checkedPoint()
        window.restart()
        repeat(2049) { window.beginNode() }

        assertFalse(window.fresh(1L, recent = false))
    }
}
