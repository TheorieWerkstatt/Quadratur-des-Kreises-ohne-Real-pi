#!/usr/bin/env bash
set -Eeuo pipefail
# Lean 4 / Lake: reproduzierbares Verifikationspaket, ohne Projektdateien zu veraendern.
# Aufruf im Repository: bash gesamtverifikation.sh

ROOT=$(pwd)
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
OUT="audit_logs/verifikation_${STAMP}"
mkdir -p "$OUT"
FAIL=0
printf 'Datei\tStatus\n' > "$OUT/ergebnisse.tsv"

record() { printf '%s\t%s\n' "$1" "$2" >> "$OUT/ergebnisse.tsv"; }
run_logged() {
  local label=$1; shift
  if "$@" > "$OUT/${label}.log" 2>&1; then
    record "$label" OK
  else
    record "$label" FEHLER
    FAIL=1
  fi
}

if ! git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  echo 'FEHLER: Im Git-Repository starten.' >&2
  exit 1
fi

git rev-parse HEAD > "$OUT/commit.txt"
git status --porcelain=v1 > "$OUT/git-status.txt"
git ls-files '*.lean' '*.py' '*.sh' '*.toml' '*.json' 'lean-toolchain' > "$OUT/quellinventar.txt"
git log -1 --format='%H%n%aI%n%s' > "$OUT/commit-details.txt"
for f in lean-toolchain lakefile.toml lake-manifest.json; do
  if [[ -f "$f" ]]; then
    cp "$f" "$OUT/"
  else
    record "$f" FEHLT
    FAIL=1
  fi
done
find . -maxdepth 1 -type f \( -name '*.lean' -o -name '*.py' -o -name '*.sh' -o -name '*.toml' -o -name '*.json' -o -name 'lean-toolchain' \) -print0 \
  | sort -z | xargs -0 -r sha256sum > "$OUT/quellhashes.sha256"

if command -v lake >/dev/null 2>&1; then
  run_logged lake-version lake --version
  run_logged lake-build lake build
else
  record lake FEHLT
  FAIL=1
fi

# Alle vorhandenen Audits, auch solche ohne Eintrag in defaultTargets.
mapfile -d '' FILES < <(find . -maxdepth 1 -type f \( \
  -name 'Pruefung*.lean' -o -name 'Audit*.lean' -o \
  -name 'ProjektPruefung*.lean' -o -name 'P0_*.lean' -o -name 'P1_*.lean' \
  \) -print0 | sort -z)
if (( ${#FILES[@]} == 0 )); then
  record auditmodule KEINE_GEFUNDEN
  FAIL=1
fi
for path in "${FILES[@]}"; do
  name=${path#./}
  name=${name%.lean}
  run_logged "$name" lake env lean "${path#./}"
done

# Abschlusskette muss tatsaechlich im Repository vorliegen.
for f in Zertifikat.lean ZertifikatVergleich.lean QuadraturVollbeweis.lean; do
  if [[ -f "$f" ]]; then record "$f" VORHANDEN; else record "$f" FEHLT; FAIL=1; fi
done

# Originalgenerator: nur Herkunft dokumentieren, nicht ohne Parameter ausfuehren.
if [[ -f generate_cert.py ]]; then
  record generate_cert.py VORHANDEN
else
  record generate_cert.py FEHLT
  FAIL=1
fi

# Axiom-Ausgaben einschliesslich Deklarationsnamen sammeln.
: > "$OUT/axiomlisten.txt"
for log in "$OUT"/*.log; do
  [[ -f "$log" ]] || continue
  grep -E 'depends on axioms:|does not depend on any axioms' "$log" >> "$OUT/axiomlisten.txt" || true
done
if [[ ! -s "$OUT/axiomlisten.txt" ]]; then
  record axiomlisten LEER
  FAIL=1
fi
if grep -q 'sorryAx' "$OUT/axiomlisten.txt"; then
  record sorryAx GEFUNDEN
  FAIL=1
else
  record sorryAx NICHT_IN_AUSGABEN
fi

# Fehlende oder eigene Axiome koennen nur anhand der Liste abschliessend bewertet werden.
{
  echo "Commit: $(cat "$OUT/commit.txt")"
  echo "Zeitpunkt UTC: $STAMP"
  echo "Pruefmodule gefunden: ${#FILES[@]}"
  echo "Arbeitsbaum sauber: $([[ ! -s "$OUT/git-status.txt" ]] && echo ja || echo nein)"
  echo "Technische Fehler: $FAIL"
  echo 'Axiomlisten und Zertifikatswerte separat fachlich bewerten.'
} > "$OUT/zusammenfassung.txt"

# Ein einziges transportierbares Paket, ohne Quelltexte oder Geheimnisse.
ARCHIVE="audit_logs/verifikation_${STAMP}.tar.gz"
tar -czf "$ARCHIVE" -C audit_logs "verifikation_${STAMP}"
echo "Bericht: $OUT"
echo "Archiv: $ARCHIVE"
cat "$OUT/zusammenfassung.txt"
exit "$FAIL"
