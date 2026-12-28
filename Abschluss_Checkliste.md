# Abschluss-Checkliste QOK

## P0: Konkretes Zertifikat
- [ ] Originale Werte `pi_lo_num_val`, `pi_hi_num_val`, `z_761_val`, `z_10k_val` sichern.
- [ ] Skala `10^10020` blockweise abgleichen.
- [ ] Positivitaet und vier Intervall-Ungleichungen mit Lean beweisen.
- [ ] Konkretes `meinZertifikat` ohne `sorry` oder neue Axiome konstruieren.
- [ ] `ZertifikatVergleich.lean` mit der konkreten Instanz verbinden.

## P1: Transitive Beweiskette
- [ ] Originalfassungen von MachinExakt, FestkommaRundung, ZertifikatBasis bewahren.
- [ ] `#print axioms` fuer `meinZertifikat` und alle Abschlussbeweise auswerten.
- [ ] `sorryAx` und projektspezifische Axiome ausschliessen.
- [ ] Teile C, D, E auf die konkrete Instanz zurueckfuehren.

## P2: Reproduzierbarkeit
- [ ] `lake build` aller Module und Audits erfolgreich.
- [ ] Lean-Toolchain und Manifest festschreiben.
- [ ] GitHub-Actions-Log und Commit-Hash archivieren.
- [ ] Quellcode-Versionen per Git-Diff mit erfolgreich gebautem Stand vergleichen.

**Status:** Die Grundstruktur allein beweist kein konkretes numerisches Zertifikat.
