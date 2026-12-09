#!/usr/bin/env bash
# 編譯每一套體系（lake），並確認沒有 sorry / admit / 自訂 axiom
cd "$(dirname "$0")"
fail=0
for f in logic/*.lean algebra/*.lean calculus/*.lean geometry/*.lean measure/*.lean; do
  mod="${f%.lean}"; mod="${mod//\//.}"
  if out=$(lake build "$mod" 2>&1); then
    if grep -nE '\bsorry\b|\badmit\b|^axiom ' "$f"; then
      echo "FAIL $f (contains sorry/admit/axiom)"; fail=1
    else
      echo "ok   $f"
    fi
  else
    echo "FAIL $f"; echo "$out" | grep -E '^error' -A4 | head -20; fail=1
  fi
done
exit $fail
