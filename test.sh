#!/usr/bin/env bash
# 編譯每一套體系，並確認沒有 sorry / admit / 自訂 axiom
cd "$(dirname "$0")"
fail=0
for f in logic/*.lean algebra/*.lean calculus/*.lean geometry/*.lean; do
  if out=$(lean "$f" 2>&1) && [ -z "$out" ]; then
    if grep -nE '\bsorry\b|\badmit\b|^axiom ' "$f"; then
      echo "FAIL $f (contains sorry/admit/axiom)"; fail=1
    else
      echo "ok   $f"
    fi
  else
    echo "FAIL $f"; echo "$out" | head -20; fail=1
  fi
done
exit $fail
