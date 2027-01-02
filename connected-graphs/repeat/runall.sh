# restartable: bash runall.sh ; level 11, then the climbs for n=12,13,14 from OUR lists. One core.
cd /home/claude/review15; exec 9>lock; flock -n 9 || exit; PIN="taskset -c 0"; set -o pipefail
$PIN ./lev11 0 2000 2000 l14 14 1e9 2>>l14/err.txt || exit 1
[ $(ls l14 | grep -c '^r[0-9]*.txt$') = 2000 ] || exit 1
for n in 11 12 13 14; do [ -f M11_$n.g6 ] || { cat l14/r*.txt | awk -v n=$n '$1==n{print $2}' > tmpa && mv tmpa M11_$n.g6; }; done
[ -f V12.txt ] || { $PIN ./c11 12 < M11_12.g6 2>>climb.log > tmpa && mv tmpa V12.txt; }
step(){ # K n in out : in 100 parts
 [ -f $4 ] && return; mkdir -p w$1_$2; [ -f w$1_$2/ok ] || { split -n l/100 -d -a 3 $3 w$1_$2/p && touch w$1_$2/ok; }
 for f in w$1_$2/p???; do o=w$1_$2/o${f: -3}; [ -f $o ] && continue; $PIN ./c$1 $2 < $f 2>>climb.log > tmpr || exit 1; $PIN nauty-labelg -q < tmpr | sort -u > tmpo || exit 1
  # canonical labelling must return as many lines as it got
  [ $(nauty-labelg -q < tmpr | wc -l) = $(wc -l < tmpr) ] || { echo "labelg loss $f" >> climb.log; exit 1; }; mv tmpo $o; done
 sort -u w$1_$2/o??? > tmpa && mv tmpa $4; }
step 11 13 M11_13.g6 M12_13.g6; step 12 13 M12_13.g6 V13.txt
step 11 14 M11_14.g6 M12_14.g6; step 12 14 M12_14.g6 M13_14.g6; step 13 14 M13_14.g6 V14.txt
echo "$(date) runall finished" >> LOG.md
