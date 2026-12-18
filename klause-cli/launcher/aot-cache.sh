
# The AOT cache maps only under the JDK that recorded it and over jars with the sizes and modification times it
# recorded, and a JVM that rejects a cache also drops its default class data archive. The build gives every
# jar and the recorded JDK's release file one fixed modification time, so the cache is passed only when the
# running JDK's release file matches and every jar still carries that time.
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
if cmp -s "$aot_java_home/release" "$aot_release" 2> /dev/null ; then
    aot_usable=true
    for aot_jar in "$APP_HOME"/lib/*.jar ; do
        if [ "$aot_jar" -nt "$aot_release" ] || [ "$aot_jar" -ot "$aot_release" ] ; then
            aot_usable=false
            break
        fi
    done
    if [ "$aot_usable" = true ] ; then
        DEFAULT_JVM_OPTS="$DEFAULT_JVM_OPTS \"-XX:AOTCache=$aot_cache\" \"-Xlog:aot*=off,cds*=off\""
    fi
fi
