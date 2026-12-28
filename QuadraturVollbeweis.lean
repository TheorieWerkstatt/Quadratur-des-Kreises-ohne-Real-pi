import QuadraturVollbeweis

namespace ProjektPruefung07

open QuadraturVollbeweis

-- Gleichheit der Partialsumme

#check arctanInvSumTail_eq
#check arctanInvPartialSum_eq_tail

-- Schnelle Machin-Schranken

#check piLowerMachin_eq_fast
#check piUpperMachin_eq_fast

-- Rationale Zertifikatsvergleiche

#check cert_lower_lt_machin_10k_rat
#check machin_lt_cert_upper_10k_rat

-- Reelle Zertifikatsvergleiche

#check cert_lower_lt_machin_10k
#check machin_lt_cert_upper_10k

-- Konkrete Pi-Instanz

#check real_pi_instanz

-- Abschlusstheoreme

#check real_pi_teil_C_sicherheitskorridor_761
#check real_pi_teil_D_sicherheitskorridor_10000
#check real_pi_teil_E_archimedische_spirale_hoehensatz

-- Axiom-Audit

#print axioms cert_lower_lt_machin_10k_rat
#print axioms machin_lt_cert_upper_10k_rat

#print axioms real_pi_teil_C_sicherheitskorridor_761
#print axioms real_pi_teil_D_sicherheitskorridor_10000
#print axioms real_pi_teil_E_archimedische_spirale_hoehensatz

end ProjektPruefung07
