package com.eignex.klause.bench.source

import com.eignex.klause.ir.ObjectiveSense
import java.io.File
import javax.xml.stream.XMLInputFactory
import javax.xml.stream.XMLStreamConstants
import javax.xml.stream.XMLStreamException
import javax.xml.stream.XMLStreamReader

internal object Xcsp3Objective {
    fun read(file: File): ObjectiveSense? = try {
        CorpusFiles.open(file).use { source ->
            val factory = XMLInputFactory.newDefaultFactory()
            factory.setProperty(XMLInputFactory.SUPPORT_DTD, false)
            factory.setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false)
            val xml = factory.createXMLStreamReader(source)
            try {
                read(xml)
            } finally {
                xml.close()
            }
        }
    } catch (_: XMLStreamException) {
        null
    }

    private fun read(xml: XMLStreamReader): ObjectiveSense? {
        var depth = 0
        var objectives = false
        while (xml.hasNext()) {
            when (xml.next()) {
                XMLStreamConstants.START_ELEMENT -> {
                    depth++
                    if (depth == 2 && xml.localName == "objectives") objectives = true
                    if (objectives && depth == 3) {
                        return when (xml.localName) {
                            "maximize" -> ObjectiveSense.MAXIMIZE
                            "minimize" -> ObjectiveSense.MINIMIZE
                            else -> null
                        }
                    }
                }

                XMLStreamConstants.END_ELEMENT -> {
                    if (objectives && depth == 2) return null
                    depth--
                }
            }
        }
        return null
    }
}
