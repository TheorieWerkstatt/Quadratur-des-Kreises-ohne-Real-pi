import ZertifikatVergleich

namespace ProjektPruefung06

open ZertifikatVergleich

-- Skalierung

#check S_val_pos
#check scale_split
#check scaled_cert_div_eq

-- Blockaggregation

#check sumLoZ_eq_multiBlockLoZ
#check sumHiZ_eq_multiBlockHiZ

-- Gleichheit der schnellen Summen

#check piLowerScaledZ_eq_fast
#check piUpperScaledZ_eq_fast

-- Konkrete Ganzzahlvergleiche

#check cert_lo_lt_machin_fast
#check machin_fast_lt_cert_hi

-- Skalierte Zertifikatsvergleiche

#check cert_lo_lt_machin_scaled
#check machin_scaled_lt_cert_hi

-- Rationale Pi-Intervallvergleiche

#check cert_lo_lt_piLowerMachin
#check piUpperMachin_lt_cert_hi

-- Abschließende Pi-Einschließung

#check real_pi_in_zertifikat_intervall

-- Axiom-Audit

#print axioms cert_lo_lt_machin_fast
#print axioms machin_fast_lt_cert_hi
#print axioms cert_lo_lt_piLowerMachin
#print axioms piUpperMachin_lt_cert_hi
#print axioms real_pi_in_zertifikat_intervall

end ProjektPruefung06
