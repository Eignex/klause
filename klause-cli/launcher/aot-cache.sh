
# The AOT cache maps only under the JDK that recorded it and over jars with the sizes and modification times it
# recorded, and a JVM that rejects a cache also drops its default class data archive. The build gives every
# jar and the recorded JDK's release file the fixed epoch time 946684800 (2000-01-01T00:00:00Z), so the cache
# is passed only when the cache exists, the running JDK's release file matches, and every jar still carries
# that recorded time. Training adds `jdk.jfr` so Flight Recorder startup keeps the same module graph.
aot_cache=$APP_HOME/lib/klause-cli.aot
aot_release=$aot_cache.release
if [ -n "$JAVA_HOME" ] ; then
    aot_java_home=$JAVA_HOME
else
    aot_java=$( command -v java ) || aot_java=
    while [ -h "$aot_java" ] ; do
        aot_link=$( ls -ld "$aot_java" )
        aot_link=${aot_link#*' -> '}
        case $aot_link in
          /*)   aot_java=$aot_link ;;
          *)    aot_java=${aot_java%/*}/$aot_link ;;
        esac
    done
    aot_java_home=${aot_java%/bin/java}
fi
aot_mtime=$( stat -c %Y "$aot_release" 2> /dev/null || stat -f %m "$aot_release" 2> /dev/null )
if [ -f "$aot_cache" ] && [ "$aot_mtime" = 946684800 ] && cmp -s "$aot_java_home/release" "$aot_release" 2> /dev/null ; then
    aot_usable=true
    for aot_jar in "$APP_HOME"/lib/*.jar ; do
        if [ "$aot_jar" -nt "$aot_release" ] || [ "$aot_jar" -ot "$aot_release" ] ; then
            aot_usable=false
            break
        fi
    done
    if [ "$aot_usable" = true ] ; then
        DEFAULT_JVM_OPTS="$DEFAULT_JVM_OPTS \"--add-modules=jdk.jfr\" \"-XX:AOTCache=$aot_cache\" \"-Xlog:aot*=off,cds*=off\""
    fi
fi
