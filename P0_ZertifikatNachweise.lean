import Zertifikat

namespace P0_ZertifikatNachweise
open ZertifikatDaten QuadraturOhnePi

-- Verbindet alle sechs Bedingungen mit der Originalstruktur.
theorem zertifikat_alle_felder (w : ZertifikatWerte)
    (h : ZertifikatNachweise w) :
    (baueZertifikat w h).scale_pi = scale_pi_val ∧
    (baueZertifikat w h).pi_lo_num = w.pi_lo_num_val ∧
    (baueZertifikat w h).pi_hi_num = w.pi_hi_num_val ∧
    (baueZertifikat w h).z_761 = w.z_761_val ∧
    (baueZertifikat w h).z_10k = w.z_10k_val := by
  simp [baueZertifikat]

#print axioms zertifikat_alle_felder
end P0_ZertifikatNachweise
