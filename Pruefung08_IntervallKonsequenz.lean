import ZertifikatVergleich

namespace Pruefung08
open QuadraturOhnePi ZertifikatDaten

-- Eigenstaendige Ableitung aus dem konkret nachgewiesenen Intervall.
theorem untere_schranke :
    (meinZertifikat.pi_lower : ℝ) < Real.pi :=
  ZertifikatVergleich.real_pi_in_zertifikat_intervall.1

theorem obere_schranke :
    Real.pi < (meinZertifikat.pi_upper : ℝ) :=
  ZertifikatVergleich.real_pi_in_zertifikat_intervall.2

theorem intervall_nichtleer :
    (meinZertifikat.pi_lower : ℝ) <
      (meinZertifikat.pi_upper : ℝ) :=
  lt_trans untere_schranke obere_schranke

#print axioms untere_schranke
#print axioms obere_schranke
#print axioms intervall_nichtleer
end Pruefung08
