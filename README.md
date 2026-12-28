[![.github/workflows/lean_action_ci.yml](https://github.com/TheorieWerkstatt/Quadratur-des-Kreises-ohne-Real-pi/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/TheorieWerkstatt/Quadratur-des-Kreises-ohne-Real-pi/actions/workflows/lean_action_ci.yml)

# Quadratur des Kreises – Konstruktive Verifikation (10.000 Stellen, ohne `Real.pi`)

Vollständig maschinengeprüfte, konstruktive formale Verifikation zur **Quadratur des Kreises** in **Lean 4** (`v4.14.0` / Mathlib) – komplett ohne `sorryAx` und ausschließlich auf Basis der drei Standard-Axiome `[propext, Classical.choice, Quot.sound]`.

## Überblick & Architektur

Im Zentrum steht das Modul `QuadraturOhnePi.lean`, das alle fünf geometrischen und numerischen Teilsätze (Teile A–E) rein konstruktiv über eine rationale Intervall-Schnittstelle (`QuadraturZertifikat` und `KonstruktivesPi`) beweist, ohne axiomatisch auf `Real.pi` zurückzugreifen. Über das Brückenmodul `MachinExakt.lean` und `QuadraturVollbeweis.lean` wird anschließend die zirkelschlussfreie Instanziierung durch `Real.pi` auf 10.000 Dezimalstellen verifiziert.

### Enthaltene Module

| Datei | Inhalt & Formalisierte Resultate |
| :--- | :--- |
| **`QuadraturOhnePi.lean`** | Konstruktiver Hauptkern (Teile A–E) ohne `Real.pi`:<br>• **Teil A:** Symbolische Kreisfläche und Quadratseite $a = d\sqrt{p/100}$<br>• **Teil B:** Kettenbruch-Sprunggarantie von `22/7` auf `355/113` ($1/791$ bzw. $25/791$)<br>• **Teil C:** Sicherheitskorridor auf **761 Dezimalstellen** ($< \frac{d^2}{100 \cdot 10^{761}}$)<br>• **Teil D:** Ultrapräzisions-Korridor auf **10.000 Dezimalstellen** ($< \frac{d^2}{100 \cdot 10^{10000}}$)<br>• **Teil E:** Exakte Spiralkonstruktion & Höhensatz des Euklid ($a = r\sqrt{\pi}$) |
| **`MachinExakt.lean`** | Zirkelschlussfreie analytische Schranken für `Real.pi` über Machins Identität $4\arctan(1/5) - \arctan(1/239) = \pi/4$ und die exakte Integral-Restglieddarstellung. |
| **`generate_cert.py`** | Deterministischer Python-Generator für `Zertifikat.lean` mit 10.020-stelligem Pi-Intervall sowie `by norm_num`-geprüften 761- und 10.000-Stellen-Zertifikaten. |
| **`QuadraturVollbeweis.lean`** | End-to-End-Verknüpfung der analytischen Machin-Schranken mit dem 10.000-Stellen-Zertifikat und den Teilen C–E für `Real.pi` inklusive `#print axioms`-Audit. |

## Lokale Reproduktion & Verifikation

Voraussetzungen: **Python 3.12+** und **Lean 4 (`v4.14.0`)** via `elan`.

```bash
# 1. Deterministisches 10.020-Stellen-Zertifikat erzeugen
python3 generate_cert.py

# 2. Vorkompilierten Mathlib-Cache abrufen und alle Beweise prüfen
lake exe cache get
lake build
```

Alle Beweisziele und Axiom-Audits werden zusätzlich bei jedem Push automatisch über den GitHub-Actions-Workflow (`.github/workflows/lean_action_ci.yml`) verifiziert.

## Autor & Lizenz

* **Autor:** Arton Duraku (ORCID: `0009-0005-8245-2848`)
* **Lizenz:** Creative Commons Attribution-NonCommercial 4.0 International (`CC BY-NC 4.0`) – siehe `LICENSE.txt`.
* **Zitieren:** Metadaten sind in `CITATION.cff` hinterlegt (auf GitHub rechts über **Cite this repository** abrufbar).
