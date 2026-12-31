cd /home/claude/review15; exec 8>lock2; flock -n 8 || exit; P="taskset -c 0"; S=../s3; set -o pipefail
canon(){ nauty-labelg -q | sort -u; }
[ -s X12_13.g6 ] || { $P ./c11 13 < $S/L11_13.g6 2>>fin.log | canon > t1 && mv t1 X12_13.g6; }
[ -s X13.txt ] || { $P ./c12 13 < X12_13.g6 2>>fin.log | canon > t1 && mv t1 X13.txt; }
[ -s X14.txt ] || { $P ./c13 14 < $S/L13_14.g6 2>>fin.log | canon > t1 && mv t1 X14.txt; }
[ -s Y12.g6 ] || { $P ./c11 14 < s11 2>>fin.log | canon > t1 && mv t1 Y12.g6; }
[ -s Y13.g6 ] || { $P ./c12 14 < s12 2>>fin.log | canon > t1 && mv t1 Y13.g6; }
echo "$(date) fin.sh done" >> LOG.md
