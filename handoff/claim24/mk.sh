#!/bin/bash
# mk.sh Module ...   compile modules in order (only if source or an earlier dep is newer) into build/
cd /home/claude/leanwork; . ./env.sh
for m in "$@"; do f=${m//./\/}; mkdir -p build/$(dirname $f)
 ok=1; [ build/$f.olean -nt $f.lean ] || ok=
 for d in $(grep -E '^import ' $f.lean | awk '{print $2}'); do g=build/${d//./\/}.olean; if [ -e "$g" ] && [ "$g" -nt build/$f.olean ]; then ok=; fi; done
 if [ -n "$ok" ] && [ -z "$FORCE" ]; then continue; fi
 s=$(date +%s); nice lean -j1 $f.lean -o build/$f.olean.tmp -i build/$f.ilean > build/$f.log 2>&1; r=$?
 echo "$m exit $r $(( $(date +%s)-s ))s"; [ $r = 0 ] && grep -E "sorry|depends on axioms" build/$f.log; [ $r = 0 ] || ./err.sh $m ${NE:-8}
 [ $r = 0 ] || exit 1; mv build/$f.olean.tmp build/$f.olean
done
