#!/usr/bin/env bash
set -Eeuo pipefail

# Im Repository ausfuehren. Erzeugt exakt vier Ausgabedateien in audit_export/.
OUT=audit_export
mkdir -p "$OUT"
rm -f "$OUT/axiomlisten.txt" "$OUT/ergebnisse.tsv" "$OUT/commit.txt" "$OUT/zusammenfassung.txt"

git rev-parse HEAD > "$OUT/commit.txt"
printf 'Modul\tStatus\n' > "$OUT/ergebnisse.tsv"
: > "$OUT/axiomlisten.txt"

failed=0
if lake build >/dev/null 2>&1; then
  printf 'lake build\tOK\n' >> "$OUT/ergebnisse.tsv"
else
  printf 'lake build\tFEHLER\n' >> "$OUT/ergebnisse.tsv"
  failed=1
fi

count=0
while IFS= read -r -d '' file; do
  name=${file#./}
  count=$((count + 1))
  if output=$(lake env lean "$name" 2>&1); then
    printf '%s\tOK\n' "$name" >> "$OUT/ergebnisse.tsv"
  else
    printf '%s\tFEHLER\n' "$name" >> "$OUT/ergebnisse.tsv"
    failed=1
  fi
  # Lean-Ausgabe enthaelt Deklarationsnamen und transitive Axiomlisten.
  printf '%s\n' "$output" | grep -E 'depends on axioms:|does not depend on any axioms' >> "$OUT/axiomlisten.txt" || true
done < <(find . -maxdepth 1 -type f \( -name 'Pruefung*.lean' -o -name 'Audit*.lean' -o -name 'ProjektPruefung*.lean' -o -name 'P0_*.lean' -o -name 'P1_*.lean' \) -print0 | sort -z)

if (( count == 0 )); then failed=1; fi
if [[ ! -s "$OUT/axiomlisten.txt" ]]; then failed=1; fi
if grep -q 'sorryAx' "$OUT/axiomlisten.txt"; then failed=1; fi

{
  printf 'Commit: %s\n' "$(cat "$OUT/commit.txt")"
  printf 'Pruefmodule: %s\n' "$count"
  printf 'Build- und Pruefstatus: %s\n' "$([[ $failed == 0 ]] && echo OK || echo FEHLER)"
  printf 'Axiomlisten: %s\n' "$([[ -s "$OUT/axiomlisten.txt" ]] && echo vorhanden || echo fehlen)"
  printf 'Hinweis: Andere als sorryAx-Axiome muessen fachlich ausgewertet werden.\n'
} > "$OUT/zusammenfassung.txt"

# Genau die vier gewuenschten Dateien im Actions-Log sichtbar machen.
for file in commit.txt ergebnisse.tsv axiomlisten.txt zusammenfassung.txt; do
  printf '\n===== %s =====\n' "$file"
  cat "$OUT/$file"
done
exit "$failed"
