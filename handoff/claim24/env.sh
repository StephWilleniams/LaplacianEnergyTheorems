export PATH=/home/claude/lean/lean-4.36.0-linux/bin:$PATH
P=/home/claude/lean/le/.lake/packages
export LEAN_PATH=/home/claude/leanwork/build:$(ls -d $P/*/.lake/build/lib/lean | tr '\n' ':')
