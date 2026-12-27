@rem The AOT cache maps only under the JDK that recorded it and over jars with the modification times it recorded;
@rem see aot-cache.sh. The Windows launcher checks JAVA_HOME only.
if not defined JAVA_HOME goto skipAotCache
if not exist "%APP_HOME%\lib\klause-cli.aot" goto skipAotCache
set AOT_RELEASE=%APP_HOME%\lib\klause-cli.aot.release
fc /b "%JAVA_HOME%\release" "%AOT_RELEASE%" >NUL 2>&1 || goto skipAotCache
for %%F in ("%AOT_RELEASE%") do set AOT_STAMP=%%~tF
for %%F in ("%APP_HOME%\lib\*.jar") do if not "%%~tF"=="%AOT_STAMP%" goto skipAotCache
set DEFAULT_JVM_OPTS=%DEFAULT_JVM_OPTS% "--add-modules=jdk.jfr" "-XX:AOTCache=%APP_HOME%\lib\klause-cli.aot" "-Xlog:aot*=off,cds*=off"
:skipAotCache

