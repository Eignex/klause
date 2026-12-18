
# The JVM keeps the CLI's own class data in a dynamic archive beside the jars and maps it on top of the
# JDK's default archive. It checks the archive against the running JDK and jars, keeps the default archive
# when the check fails, and records a fresh archive at exit, so the first solving run after an install or a
# JDK change records it. Help, version and argument-less runs load too few classes to record. A read-only
# lib/ can only map an existing archive. Archive diagnostics would go to stdout, where solver output goes.
class_data=$APP_HOME/lib/klause-cli.jsa
class_data_opts="\"-XX:SharedArchiveFile=$class_data\" \"-Xlog:aot*=off,cds*=off\""
case " $* " in
  "  "|*" --version "*|*" --help "*|*" -h "*) ;;
  *)
    if [ -w "$APP_HOME/lib" ] ; then
        DEFAULT_JVM_OPTS="$DEFAULT_JVM_OPTS $class_data_opts \"-XX:+AutoCreateSharedArchive\""
    elif [ -f "$class_data" ] ; then
        DEFAULT_JVM_OPTS="$DEFAULT_JVM_OPTS $class_data_opts"
    fi
    ;;
esac
