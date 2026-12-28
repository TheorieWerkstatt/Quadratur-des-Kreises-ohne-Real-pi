#!/usr/bin/env bash
set -euo pipefail

printf 'Git commit: '
git rev-parse HEAD
printf 'Lean toolchain: '
cat lean-toolchain

lake build
lake env lean Pruefung02_AxiomAudit.lean 2>&1 | tee pruefung02_axiome.log
if grep -E 'sorryAx|\b(?:axiom|Axiom)\b' pruefung02_axiome.log | grep -v 'depends on axioms' ; then
  echo 'Axiom-Ausgabe manuell pruefen.'
fi

if [[ -f Zertifikat.lean && -f ZertifikatVergleich.lean && -f QuadraturVollbeweis.lean ]]; then
  lake env lean Pruefung03_AbschlussAudit.lean 2>&1 | tee pruefung03_axiome.log
else
  echo 'Abschluss-Audit nicht moeglich: Zertifikat-/Abschlussmodule fehlen.'
  exit 2
fi

if grep -q 'sorryAx' pruefung02_axiome.log pruefung03_axiome.log; then
  echo 'FEHLER: sorryAx gefunden'
  exit 1
fi
printf 'Axiom-Logs erzeugt. Projektspezifische Axiome gesondert kontrollieren.\n'
