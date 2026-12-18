@rem The JVM keeps the CLI's own class data in a dynamic archive beside the jars; see class-data.sh.
if "%~1"=="" goto skipClassData
if "%~1"=="--version" goto skipClassData
if "%~1"=="--help" goto skipClassData
if "%~1"=="-h" goto skipClassData
set CLASS_DATA=%APP_HOME%\lib\klause-cli.jsa
set CLASS_DATA_OPTS="-XX:SharedArchiveFile=%CLASS_DATA%" "-Xlog:aot*=off,cds*=off"
copy /y NUL "%APP_HOME%\lib\.klause-cli-write-probe" >NUL 2>&1 || goto readOnlyClassData
del "%APP_HOME%\lib\.klause-cli-write-probe" >NUL 2>&1
set DEFAULT_JVM_OPTS=%DEFAULT_JVM_OPTS% %CLASS_DATA_OPTS% "-XX:+AutoCreateSharedArchive"
goto skipClassData
:readOnlyClassData
if exist "%CLASS_DATA%" set DEFAULT_JVM_OPTS=%DEFAULT_JVM_OPTS% %CLASS_DATA_OPTS%
:skipClassData

