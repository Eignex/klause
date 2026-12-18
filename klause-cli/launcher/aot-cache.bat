@rem The AOT cache maps only under the JDK that recorded it, and a JVM that rejects a cache also drops its
@rem default class data archive. The cache is therefore passed only when that JDK's release file matches.
if not defined JAVA_HOME goto skipAotCache
fc /b "%JAVA_HOME%\release" "%APP_HOME%\lib\klause-cli.aot.release" >NUL 2>&1 || goto skipAotCache
set DEFAULT_JVM_OPTS=%DEFAULT_JVM_OPTS% "-XX:AOTCache=%APP_HOME%\lib\klause-cli.aot" "-Xlog:aot*=off,cds*=off"
:skipAotCache

