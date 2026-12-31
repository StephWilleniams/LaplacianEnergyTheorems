# resumable: climb each part of L11_14, about 9 min per call
cd /home/claude/s3; S=$SECONDS
for f in p14_[0-9][0-9]; do [ -f o_$f ] && continue; [ $((SECONDS-S)) -gt ${1:-470} ] && break
 ./climb11 14 < $f 2>>climb14.log | nauty-labelg -q 2>/dev/null | sort -u > tmp_o && mv tmp_o o_$f; done; ls o_p14_* | wc -l
