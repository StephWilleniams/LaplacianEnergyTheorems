# end-to-end: climb from all 6-vertex graphs vs brute force
n=$1; DEL=$2; k=6; nauty-geng 6 -q > t_cur
while [ $k -lt $n ]; do ./c$k $n $DEL < t_cur 2>>e2e.log | nauty-labelg -q | sort -u > t_nx; mv t_nx t_cur; k=$((k+1)); done
D=$(python3 -c "print($DEL+1e-5)"); nauty-geng $n -q | ./brute $D | cut -d' ' -f1 | nauty-labelg -q | sort -u > t_b
echo "n=$n DEL=$DEL climb $(wc -l < t_cur) brute $(wc -l < t_b) $(cmp t_cur t_b && echo IDENTICAL)" | tee -a LOG.md
