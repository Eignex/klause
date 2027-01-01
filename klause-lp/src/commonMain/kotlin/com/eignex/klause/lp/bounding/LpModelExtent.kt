package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.LpModel
import com.eignex.util.numbers.saturatedAdd

@InternalKlauseApi
fun LpModel.nonzeros(): Long = (doubleView?.colVal?.size ?: csc.rowIdx.size).toLong()

// The size that `LpNodeOverhead` weights price: columns, rows and nonzeros.
@InternalKlauseApi
fun LpModel.extent(): Long = saturatedAdd(saturatedAdd(n.toLong(), m.toLong()), nonzeros())
