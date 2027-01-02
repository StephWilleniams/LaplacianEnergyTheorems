#!/bin/sh
# Compiles the paper and the supplement, which refer to each other's labels.
set -e
cd "$(dirname "$0")"
labels() { grep -E '^.newlabel' "$1.aux" | grep -v '@cref' > "$1-labels.aux" || true; }
touch main-labels.aux supplement-labels.aux
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode main >/dev/null || true; labels main
  pdflatex -interaction=nonstopmode supplement >/dev/null || true; labels supplement
done
grep -hE '^!|undefined|multiply' main.log supplement.log || echo "no errors, no undefined references"
rm -f main.aux supplement.aux *.log *.out *.toc *.cb *.cb2
