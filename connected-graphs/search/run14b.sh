cd /home/claude/s3; S=$SECONDS
for f in q14_[0-9][0-9]; do [ -f o_$f ] && continue; [ $((SECONDS-S)) -gt ${1:-520} ] && break
 ./climb12 14 < $f 2>>climb14b.log | nauty-labelg -q 2>/dev/null | sort -u > tmp_o && mv tmp_o o_$f; done; ls o_q14_* | wc -l
