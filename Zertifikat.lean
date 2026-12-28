import QuadraturOhnePi

set_option maxRecDepth 4096
set_option exponentiation.threshold 0

namespace ZertifikatDaten
open QuadraturOhnePi

-- Exakte blockweise Skala. Kein numerisches Zertifikat wird erfunden.
def scale_pi_val : ℕ := (10 ^ 100) ^ 100 * 10 ^ 20

lemma scale_pi_val_eq : scale_pi_val = 10 ^ 10020 := by
  unfold scale_pi_val
  rw [← pow_mul, ← pow_add]

lemma scale_pi_val_pos : 0 < scale_pi_val := by
  unfold scale_pi_val
  positivity

structure ZertifikatWerte where
  pi_lo_num_val : ℕ
  pi_hi_num_val : ℕ
  z_761_val : ℕ
  z_10k_val : ℕ

structure ZertifikatNachweise (w : ZertifikatWerte) where
  cert_pi_lo_pos : 0 < w.pi_lo_num_val
  cert_761_unten : w.z_761_val * 10 ^ (10020 - 761) ≤ 25 * w.pi_lo_num_val
  cert_761_oben : 25 * w.pi_hi_num_val ≤ (w.z_761_val + 1) * 10 ^ (10020 - 761)
  cert_10k_unten : w.z_10k_val * 10 ^ 20 ≤ 25 * w.pi_lo_num_val
  cert_10k_oben : 25 * w.pi_hi_num_val ≤ (w.z_10k_val + 1) * 10 ^ 20

-- Die sechste Bedingung (Skalengleichheit) ist per Definition erfuellt.
def baueZertifikat (w : ZertifikatWerte)
    (h : ZertifikatNachweise w) : QuadraturZertifikat where
  scale_pi := scale_pi_val
  pi_lo_num := w.pi_lo_num_val
  pi_hi_num := w.pi_hi_num_val
  z_761 := w.z_761_val
  z_10k := w.z_10k_val
  cert_pi_lo_pos := h.cert_pi_lo_pos
  cert_scale_eq := rfl
  cert_761_unten := h.cert_761_unten
  cert_761_oben := h.cert_761_oben
  cert_10k_unten := h.cert_10k_unten
  cert_10k_oben := h.cert_10k_oben

-- Ein konkretes `meinZertifikat` muss aus nachgewiesenen Zahlen
-- konstruiert werden. Bis dahin ist diese Datei eine Grundstruktur.
#print axioms scale_pi_val_eq
#print axioms baueZertifikat
end ZertifikatDaten
