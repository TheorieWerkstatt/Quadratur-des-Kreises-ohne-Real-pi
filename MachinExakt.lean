import MachinExakt

namespace ProjektPruefung01

open MachinExakt

-- Prüfung 1: Geometrische Reihenidentität

#check geom_alt_identity

-- Prüfung 2: Exakte Integral-Restgliedformel

#check arctan_sub_partial_sum_integral

-- Prüfung 3: Positivität des Restintegrals

#check integral_remainder_pos

-- Prüfung 4: Rationale und reelle Partialsumme

#check partialSum_cast_eq

-- Prüfung 5: Arkustangens-Intervallschranken

#check arctanInv_bounds

-- Prüfung 6: Machin-Identität

#check machin_pi_four

-- Prüfung 7: Exakte Pi-Darstellung

#check machin_pi_exact

-- Prüfung 8: Pi-Intervallschranken

#check pi_exact_interval_soundness

-- Axiom-Audit

#print axioms geom_alt_identity
#print axioms arctan_sub_partial_sum_integral
#print axioms integral_remainder_pos
#print axioms partialSum_cast_eq
#print axioms arctanInv_bounds
#print axioms machin_pi_four
#print axioms machin_pi_exact
#print axioms pi_exact_interval_soundness

end ProjektPruefung01
